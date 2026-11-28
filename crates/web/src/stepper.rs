//! A reduction that can be stepped forwards and backwards, and what it looks
//! like at each point.

use std::collections::VecDeque;
use std::sync::Arc;

use levy_core::net::{Kind, Net, NodeId};
use levy_core::term::Nodes;
use levy_core::{Definitions, Halt, Machine, Rule};
use serde::Serialize;

use crate::layout::{Diagram, layout};

/// Terms larger than this many nodes are summarized instead of printed.
const PRINT_LIMIT: usize = 600;
/// Work allowed for reading back the term of one frame. A net of a few
/// nodes can stand for a term of millions, which nobody would read.
const READ_FUEL: u64 = 10_000;
/// What the frame says in place of a term that takes more than that.
const TOO_LARGE: &str = "<a term too large to show>";
/// Work allowed for one interaction and the walk from it to the next, or to
/// the end of the term if there is none. Past the last interaction that is
/// the whole term, which is too much to walk if the term is too large.
const SEARCH_FUEL: u64 = 1_000_000;
/// The most nodes a term may have, its definitions expanded, for the page to
/// load it. Definitions are expanded, so a script of a few lines can stand
/// for a term too large to build, and building it comes before any fuel is
/// spent.
const LARGEST_TERM: usize = 1_000_000;
/// How many operations lie between two of the states kept for stepping back.
const OPERATIONS_PER_SNAPSHOT: usize = 32;
/// How many bytes the kept states may take between them, as
/// [`Machine::bytes`] counts them.
const SNAPSHOT_BYTES: usize = 100 << 20;
/// While the last state kept is more than twice this many interactions
/// before the state gone back to, going back keeps another between the two,
/// so that going further back stays cheap: halfway while that state fits in
/// [`SNAPSHOT_BYTES`] beside those kept already, and otherwise this many
/// interactions before the target.
const NEARBY: u64 = 64;
/// Identifiers of erasers start here, above the serial of any other node
/// and still within what JavaScript counts exactly.
const ERASER_IDS: u64 = 1 << 50;

/// One node of the picture.
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct NodeView {
    /// Stable across frames: the same node keeps the same identifier.
    pub id: u64,
    pub kind: &'static str,
    /// The name of an abstraction or of a free variable.
    pub label: String,
    /// The level of a fan or of a delimiter.
    pub level: Option<u32>,
    /// How many delimiters of that level the node stands for.
    pub height: Option<u32>,
    pub column: f32,
    pub row: u32,
}

/// One wire of the picture, between port `a_port` of node `a` and port
/// `b_port` of node `b`, the lower of the two ends first. Port 0 is the
/// principal port.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct WireView {
    pub a: u64,
    pub a_port: u8,
    pub b: u64,
    pub b_port: u8,
    /// Whether the wire belongs to the tree the layout follows.
    pub tree: bool,
}

/// The pair of nodes the next step rewrites.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct NextView {
    pub upper: u64,
    pub lower: u64,
    pub rule: &'static str,
}

/// The counters the page shows.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize)]
pub struct StatsView {
    pub beta: u64,
    /// The interactions of the other rules, as
    /// [`Stats::bookkeeping`](levy_core::Stats::bookkeeping) counts them.
    pub bookkeeping: u64,
    pub collected: u64,
}

/// Everything the page shows about one point of the reduction.
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct Frame {
    /// Interactions fired so far.
    pub step: u64,
    /// The term the net stands for, a note in angle brackets if it is too
    /// large to read back or to print, or empty if the net is malformed.
    pub term: String,
    pub stats: StatsView,
    /// How many nodes the net has, drawn or not.
    pub size: usize,
    /// The picture, in the order of the identifiers. Empty if the net has
    /// more nodes than were asked for.
    pub nodes: Vec<NodeView>,
    pub wires: Vec<WireView>,
    /// `None` if the net is in normal form, and also if its next
    /// interaction is out of reach: `normal` tells which.
    pub next: Option<NextView>,
    /// Whether the net is in normal form. With neither this nor `next`, the
    /// stepper stops: it has looked as far as it looks for an interaction,
    /// or for the end of the term, and has found neither.
    pub normal: bool,
    /// Whether stepping back is possible.
    pub can_go_back: bool,
    /// An error encountered while reading, reducing, or restoring this frame.
    pub error: Option<String>,
}

/// What a run of interactions does once it has fired a beta.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OnBeta {
    /// It fires on, as far as it is allowed.
    Continue,
    /// It fires nothing more.
    Stop,
}

struct Checkpoint {
    machine: Arc<Machine>,
    /// Operations from the previous checkpoint to this one. Empty at the oldest.
    operations: Vec<u64>,
    /// A checkpoint kept halfway through replay is evicted first.
    halfway: bool,
}

impl Checkpoint {
    fn initial(machine: &Arc<Machine>) -> Self {
        Self {
            machine: Arc::clone(machine),
            operations: Vec::new(),
            halfway: false,
        }
    }

    fn capture(machine: &Machine, operations: Vec<u64>, halfway: bool) -> Self {
        Self {
            machine: Arc::new(machine.clone()),
            operations,
            halfway,
        }
    }
}

/// A reduction with its past.
///
/// Going back does not need a copy of the machine per step. Reduction is
/// deterministic, so it is enough to keep a state now and then, and the
/// sizes of the operations done since: an earlier state is the one kept
/// before it with those operations done again.
pub struct Stepper {
    /// The machine before any step, for starting over.
    initial: Arc<Machine>,
    current: Machine,
    /// States the reduction went through, oldest first. Stepping back ends
    /// at the first.
    snapshots: VecDeque<Checkpoint>,
    /// The operations that lead from the last snapshot to the current state,
    /// each as the number of interactions it fired.
    since: Vec<u64>,
    /// How many bytes the snapshots may take between them, as
    /// [`Machine::bytes`] counts them.
    snapshot_bytes: usize,
    /// A reduction or replay error. A successful undo or reset clears it.
    failure: Option<Halt>,
}

/// The definitions every script starts with: those of the REPL's prelude,
/// built into the package because the page cannot read files beside it.
const PRELUDE: &str = include_str!("../../../examples/prelude.lam");

/// The definitions of [`PRELUDE`].
fn prelude() -> Definitions {
    let mut definitions = Definitions::new();
    // A test makes sure that the prelude loads, and that it only defines.
    let _ = definitions.load(PRELUDE);
    definitions
}

impl Stepper {
    /// Loads a script: definitions, then the term to reduce. If the script
    /// holds several terms, the last one is reduced. The definitions of the
    /// prelude come first, so the script can use them or define them anew.
    pub fn load(script: &str) -> Result<Stepper, String> {
        let terms = prelude().load(script).map_err(|error| error.to_string())?;
        let term = terms.last().ok_or("the script has no term to reduce")?;
        let size = term.size();
        if size > LARGEST_TERM {
            return Err(format!(
                "the term has {} with its definitions expanded, \
                 more than the {LARGEST_TERM} the page takes",
                Nodes(size)
            ));
        }
        let mut machine = Machine::new(term).map_err(|error| error.to_string())?;
        // Every state the stepper keeps stands in front of the pair it
        // rewrites next, and so must the first. If that pair is out of
        // reach, there is nothing to step through.
        match machine.advance(0, SEARCH_FUEL) {
            Ok(_) | Err(Halt::OutOfFuel) => {}
            Err(halt) => return Err(halt.to_string()),
        }
        let initial = Arc::new(machine.clone());
        Ok(Stepper {
            snapshots: VecDeque::from([Checkpoint::initial(&initial)]),
            initial,
            current: machine,
            since: Vec::new(),
            snapshot_bytes: SNAPSHOT_BYTES,
            failure: None,
        })
    }

    /// Interactions fired so far.
    pub fn steps(&self) -> u64 {
        self.current.stats().interactions()
    }

    /// Fires the next interaction and collects the garbage it leaves.
    /// Returns its rule, or `None` if none fired: see
    /// [`advance`](Stepper::advance).
    pub fn step(&mut self) -> Result<Option<Rule>, Halt> {
        self.advance(1, OnBeta::Continue)
    }

    /// Fires up to `interactions` interactions as one operation, none after
    /// the first beta among them if `on_beta` is [`OnBeta::Stop`], and
    /// collects the garbage they leave. Returns the rule fired last, or
    /// `None` if none fired: the net is in normal form, or its next
    /// interaction is out of reach. Once the net is found malformed, says so
    /// again on every call until the reduction goes back.
    pub fn advance(&mut self, interactions: u64, on_beta: OnBeta) -> Result<Option<Rule>, Halt> {
        if let Some(halt) = self.failure {
            return Err(halt);
        }
        let before = self.steps();
        let outcome = run(&mut self.current, interactions, on_beta);
        let fired = self.steps() - before;
        if fired > 0 {
            self.current.collect();
            self.since.push(fired);
            if self.since.len() >= OPERATIONS_PER_SNAPSHOT {
                let operations = std::mem::take(&mut self.since);
                self.keep(Checkpoint::capture(&self.current, operations, false));
            }
        }
        if let Err(halt) = outcome {
            self.failure = Some(halt);
        }
        outcome
    }

    /// Keeps the newest checkpoint, evicting halfway checkpoints first.
    fn keep(&mut self, checkpoint: Checkpoint) {
        self.snapshots.push_back(checkpoint);
        let mut bytes: usize = self
            .snapshots
            .iter()
            .map(|checkpoint| checkpoint.machine.bytes())
            .sum();
        while bytes > self.snapshot_bytes && self.snapshots.len() > 1 {
            // The state just kept, the last, stays.
            let index = self
                .snapshots
                .range(..self.snapshots.len() - 1)
                .position(|checkpoint| checkpoint.halfway)
                .unwrap_or(0);
            let forgotten = self.snapshots.remove(index).expect("the checkpoint exists");
            bytes -= forgotten.machine.bytes();
            let onward = &mut self.snapshots[index].operations;
            if index == 0 {
                onward.clear();
            } else {
                *onward = joined(forgotten.operations, std::mem::take(onward));
            }
        }
    }

    /// Whether there is an interaction to undo.
    pub fn can_go_back(&self) -> bool {
        !self.since.is_empty() || self.snapshots.len() > 1
    }

    /// Undoes the last interaction. Returns whether the previous step was
    /// restored. A replay failure is reported in [`Frame::error`].
    pub fn back(&mut self) -> bool {
        if !self.can_go_back() {
            return false;
        }
        if let Err(halt) = self.restore_previous() {
            self.failure = Some(halt);
            return false;
        }
        true
    }

    fn restore_previous(&mut self) -> Result<(), Halt> {
        let newest = self.snapshots.len() - 1;
        let (base, mut remaining) = if self.since.is_empty() {
            (newest - 1, self.snapshots[newest].operations.clone())
        } else {
            (newest, self.since.clone())
        };
        let last = remaining.pop().expect("there is an interaction to undo");
        if last > 1 {
            remaining.push(last - 1);
        }
        let mut machine = self.snapshots[base].machine.as_ref().clone();
        // Keep halfway checkpoints to shorten repeated steps back. When one
        // would displace older history, keep a checkpoint near the target.
        // Stage them until the whole replay has reached the requested step.
        let mut staged: Vec<Checkpoint> = Vec::new();
        let mut total: u64 = remaining.iter().sum();
        while total > 2 * NEARBY {
            let (far, near) = split(&remaining, total / 2);
            replay(&mut machine, &far)?;
            let kept: usize = self
                .snapshots
                .range(..=base)
                .chain(&staged)
                .map(|checkpoint| checkpoint.machine.bytes())
                .sum();
            if machine.bytes() <= self.snapshot_bytes.saturating_sub(kept) {
                staged.push(Checkpoint::capture(&machine, far, true));
                remaining = near;
                total -= total / 2;
            } else {
                let (on, rest) = split(&near, total - total / 2 - NEARBY);
                replay(&mut machine, &on)?;
                staged.push(Checkpoint::capture(&machine, joined(far, on), false));
                remaining = rest;
                break;
            }
        }
        replay(&mut machine, &remaining)?;
        if self.steps().checked_sub(1) != Some(machine.stats().interactions()) {
            return Err(Halt::Malformed(
                "replaying the history reached the wrong step",
            ));
        }
        self.snapshots.truncate(base + 1);
        for checkpoint in staged {
            self.keep(checkpoint);
        }
        self.since = remaining;
        self.current = machine;
        self.failure = None;
        Ok(())
    }

    /// Goes back to the term as it was loaded.
    pub fn reset(&mut self) {
        self.current = self.initial.as_ref().clone();
        self.snapshots = VecDeque::from([Checkpoint::initial(&self.initial)]);
        self.since.clear();
        self.failure = None;
    }

    /// The current point of the reduction, ready to be drawn. The picture is
    /// left out if the net has more than `max_nodes` nodes.
    pub fn frame(&self, max_nodes: usize) -> Frame {
        let net = self.current.net();
        let stats = self.current.stats();
        let (term, error) = match self.current.readback_within(READ_FUEL) {
            Ok(Some(term)) => (term.abbreviated(PRINT_LIMIT), None),
            Ok(None) => (TOO_LARGE.to_owned(), None),
            Err(halt) => (String::new(), Some(halt.to_string())),
        };
        let diagram = if net.len() <= max_nodes {
            layout(net)
        } else {
            Diagram::default()
        };
        // The places the net holds its nodes in depend on when garbage was
        // collected, and the picture should not. So the nodes are listed by
        // their identifiers, and each wire starts at its lower end.
        let mut nodes: Vec<NodeView> = diagram
            .placements
            .iter()
            .map(|placement| node_view(net, placement.node, placement.column, placement.row))
            .collect();
        nodes.sort_by_key(|node| node.id);
        let mut wires: Vec<WireView> = diagram
            .wires
            .iter()
            .map(|wire| {
                let mut ends = wire.ends.map(|port| (id(net, port.node), port.slot));
                ends.sort_unstable();
                let [(a, a_port), (b, b_port)] = ends;
                WireView {
                    a,
                    a_port,
                    b,
                    b_port,
                    tree: wire.in_tree,
                }
            })
            .collect();
        wires.sort_by_key(|wire| (wire.a, wire.a_port, wire.b, wire.b_port));
        Frame {
            step: stats.interactions(),
            term,
            stats: StatsView {
                beta: stats.beta,
                bookkeeping: stats.bookkeeping(),
                collected: stats.collected,
            },
            size: net.len(),
            nodes,
            wires,
            next: self.current.next().map(|redex| NextView {
                upper: id(net, redex.upper),
                lower: id(net, redex.lower),
                rule: redex.rule.name(),
            }),
            normal: self.current.is_normal(),
            can_go_back: self.can_go_back(),
            error: self.failure.map(|halt| halt.to_string()).or(error),
        }
    }
}

/// Fires up to `interactions` interactions of `machine`, none after the
/// first beta among them if `on_beta` is [`OnBeta::Stop`]. Returns the rule
/// fired last, if any fired.
///
/// Each interaction is a call of its own, with `SEARCH_FUEL` to fire and to
/// walk on to the pair after it. Where the machine stands after an
/// interaction then depends on that interaction alone, not on how many were
/// asked for at once, so going back can do them again in batches of any
/// size.
fn run(machine: &mut Machine, interactions: u64, on_beta: OnBeta) -> Result<Option<Rule>, Halt> {
    let mut last = None;
    for _ in 0..interactions {
        // With no pair in front there is nothing to fire: the net is in
        // normal form, or the pair that comes next is out of reach. Looking
        // further would move the machine without a step to go back over.
        if machine.next().is_none() {
            break;
        }
        let Some(rule) = machine.advance(1, SEARCH_FUEL)? else {
            break;
        };
        last = Some(rule);
        if rule == Rule::Beta && on_beta == OnBeta::Stop {
            break;
        }
    }
    Ok(last)
}

/// Does again the operations of `stretch`, each with the collection that
/// followed it.
fn replay(machine: &mut Machine, stretch: &[u64]) -> Result<(), Halt> {
    for &interactions in stretch {
        let before = machine.stats().interactions();
        run(machine, interactions, OnBeta::Continue)?;
        if machine.stats().interactions() - before != interactions {
            return Err(Halt::Malformed(
                "the history contains an interaction that cannot be replayed",
            ));
        }
        machine.collect();
    }
    Ok(())
}

/// Joins two stretches that a cut made of one, joining the operation the cut
/// fell in, so that a cut where no state is kept costs nothing when the
/// stretch is done again. The operations come out larger, which `run` lets
/// them be.
fn joined(mut first: Vec<u64>, second: Vec<u64>) -> Vec<u64> {
    let mut second = second.into_iter();
    match (first.last_mut(), second.next()) {
        (Some(last), Some(next)) => *last += next,
        (None, Some(next)) => first.push(next),
        (_, None) => {}
    }
    first.extend(second);
    first
}

/// Cuts a stretch in two after `interactions` interactions, splitting the
/// operation the cut falls in.
fn split(stretch: &[u64], interactions: u64) -> (Vec<u64>, Vec<u64>) {
    let (mut before, mut after) = (Vec::new(), Vec::new());
    let mut left = interactions;
    for &fired in stretch {
        let taken = fired.min(left);
        left -= taken;
        if taken > 0 {
            before.push(taken);
        }
        if fired > taken {
            after.push(fired - taken);
        }
    }
    (before, after)
}

/// The identifier of a node in the picture, the same in every frame the
/// node is in.
///
/// For most nodes that is their serial. An eraser is named after the port
/// it plugs instead: when exactly garbage is removed, and erasers are put
/// where it was, depends on how the reduction is driven, and the picture
/// should not.
fn id(net: &Net, node: NodeId) -> u64 {
    match (net.kind(node), net.try_peer(node.principal())) {
        (Kind::Eraser, Some(plugged)) => {
            ERASER_IDS + net.serial(plugged.node) * 4 + u64::from(plugged.slot)
        }
        _ => net.serial(node),
    }
}

fn node_view(net: &Net, node: NodeId, column: f32, row: u32) -> NodeView {
    let (kind, label, level, height) = match net.kind(node) {
        Kind::Root => ("root", "", None, None),
        Kind::Lam { name } => ("lam", net.name(name), None, None),
        Kind::App => ("app", "", None, None),
        Kind::Fan { level } => ("fan", "", Some(level), None),
        Kind::Delim { level, height } => ("delim", "", Some(level), Some(height)),
        Kind::Eraser => ("eraser", "", None, None),
        Kind::Free { name } => ("free", net.name(name), None, None),
    };
    NodeView {
        id: id(net, node),
        kind,
        label: label.to_owned(),
        level,
        height,
        column,
        row,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const SCRIPT: &str = "-- two applied to itself\ntwo = \\f x. f (f x)\ntwo two\n";
    /// Two to the fourth, applied to two identities: a few hundred steps.
    const EXPONENT: &str = "2 2 2 (\\x. x) (\\x. x)";
    /// More nodes than any net of these tests has.
    const ALL: usize = usize::MAX;

    fn run_to_end(stepper: &mut Stepper) -> u64 {
        let mut steps = 0;
        while stepper.step().unwrap().is_some() {
            steps += 1;
        }
        steps
    }

    #[test]
    fn the_prelude_is_built_in() {
        // It loads, and holds no term to evaluate.
        assert_eq!(Definitions::new().load(PRELUDE), Ok(Vec::new()));
        assert!(prelude().get("fact").is_some());
        // A script can use the prelude without defining anything...
        let mut stepper = Stepper::load("eq (fact 3) (plus 2 4) yes no").unwrap();
        run_to_end(&mut stepper);
        assert_eq!(stepper.frame(ALL).term, "yes");
        // ...and replace a definition of it.
        let mut stepper = Stepper::load("id = \\x. x x\nid y").unwrap();
        run_to_end(&mut stepper);
        assert_eq!(stepper.frame(ALL).term, "y y");
    }

    #[test]
    fn loads_definitions_and_the_last_term() {
        let stepper = Stepper::load(SCRIPT).unwrap();
        let frame = stepper.frame(ALL);
        assert_eq!(frame.term, "(λf x. f (f x)) (λf x. f (f x))");
        assert_eq!(frame.step, 0);
        assert!(!frame.can_go_back);
        assert_eq!(frame.next.map(|next| next.rule), Some("beta"));
        assert!(!frame.normal);
        assert_eq!(frame.error, None);
    }

    #[test]
    fn reports_script_errors_with_their_place() {
        assert_eq!(
            Stepper::load("id = \\x. x\nid (").err(),
            Some("line 2, column 5: expected a term, found end of input".to_owned())
        );
        assert_eq!(
            Stepper::load("id = \\x. x\ntwo = \\f x.\n  f (f x))\ntwo").err(),
            Some("line 3, column 10: unexpected `)`".to_owned())
        );
        assert_eq!(
            Stepper::load("id = \\x. x\n").err(),
            Some("the script has no term to reduce".to_owned())
        );
    }

    #[test]
    fn steps_to_the_normal_form() {
        let mut stepper = Stepper::load(SCRIPT).unwrap();
        let steps = run_to_end(&mut stepper);
        let frame = stepper.frame(ALL);
        assert_eq!(frame.term, "λx x1. x (x (x (x x1)))");
        assert_eq!(frame.step, steps);
        assert_eq!(frame.next, None);
        assert!(frame.normal);
        assert!(frame.can_go_back);
    }

    #[test]
    fn stepping_back_restores_the_frame() {
        let mut stepper = Stepper::load(SCRIPT).unwrap();
        let start = stepper.frame(ALL);
        stepper.step().unwrap();
        let after_one = stepper.frame(ALL);
        stepper.step().unwrap();
        assert!(stepper.back());
        assert_eq!(stepper.frame(ALL), after_one);
        assert!(stepper.back());
        assert_eq!(stepper.frame(ALL), start);
        assert!(!stepper.back());
    }

    #[test]
    fn a_failed_replay_preserves_the_current_step_and_history() {
        let mut stepper = Stepper::load("fact 2").unwrap();
        for _ in 1..OPERATIONS_PER_SNAPSHOT {
            stepper.step().unwrap().unwrap();
        }
        stepper
            .advance(u64::MAX, OnBeta::Continue)
            .unwrap()
            .unwrap();
        assert_eq!(stepper.snapshots.len(), 2);
        assert!(stepper.since.is_empty());
        let mut before = stepper.frame(ALL);
        // The final operation claims two extra interactions. Replay will
        // reach normal form after staging several halfway checkpoints.
        let operations = &mut stepper.snapshots[1].operations;
        *operations.last_mut().unwrap() += 2;
        let recorded = operations.clone();
        assert!(!stepper.back());
        let after = stepper.frame(ALL);
        let error = after.error.as_deref().unwrap();
        assert!(error.contains("cannot be replayed"));
        before.error.clone_from(&after.error);
        assert_eq!(after, before);
        assert_eq!(stepper.snapshots.len(), 2);
        assert_eq!(stepper.snapshots[1].operations, recorded);
        assert!(stepper.since.is_empty());
    }

    #[test]
    fn stepping_back_restores_every_frame_of_a_long_run() {
        // Long enough to go through several snapshots.
        let mut stepper = Stepper::load(EXPONENT).unwrap();
        let mut frames = vec![stepper.frame(ALL)];
        while stepper.step().unwrap().is_some() {
            frames.push(stepper.frame(ALL));
        }
        assert!(stepper.snapshots.len() > 5, "{}", stepper.snapshots.len());
        while let Some(frame) = frames.pop() {
            assert_eq!(stepper.frame(ALL), frame, "step {}", frame.step);
            assert_eq!(stepper.back(), !frames.is_empty());
        }
        // Forwards again gives the same frames as the first time.
        stepper.step().unwrap();
        stepper.step().unwrap();
        assert!(stepper.back());
        assert_eq!(stepper.frame(ALL).step, 1);
    }

    #[test]
    fn a_batch_can_be_undone_one_interaction_at_a_time() {
        let script = EXPONENT;
        let mut stepper = Stepper::load(script).unwrap();
        assert_eq!(
            stepper.advance(10, OnBeta::Continue).unwrap(),
            stepper_rule_at(script, 10)
        );
        assert_eq!(stepper.steps(), 10);
        // To the end in batches that stop at each beta.
        let mut betas = stepper.frame(ALL).stats.beta;
        while let Some(rule) = stepper.advance(u64::MAX, OnBeta::Stop).unwrap() {
            betas += u64::from(rule == Rule::Beta);
        }
        let end = stepper.frame(ALL);
        assert_eq!(end.next, None);
        assert_eq!(end.stats.beta, betas);
        let mut stepped = Stepper::load(script).unwrap();
        let total = run_to_end(&mut stepped);
        assert_eq!(end.step, total);
        assert_eq!(end.term, stepped.frame(ALL).term);
        // Going back into a batch keeps the picture: the nodes that are in
        // both frames have the same identifiers in both.
        let ids = |frame: &Frame| -> Vec<u64> { frame.nodes.iter().map(|node| node.id).collect() };
        assert!(stepper.back());
        let before = stepper.frame(ALL);
        let common = ids(&before)
            .iter()
            .filter(|id| ids(&end).contains(id))
            .count();
        assert!(
            common * 2 > end.nodes.len(),
            "{common} of {}",
            end.nodes.len()
        );
        assert!(stepper.step().unwrap().is_some());
        assert_eq!(ids(&stepper.frame(ALL)), ids(&end));
        // Back through the batches, one interaction at a time.
        for step in (0..total).rev() {
            assert!(stepper.back(), "step {step}");
            assert_eq!(stepper.steps(), step);
            if step % 64 == 0 {
                assert_eq!(stepper.frame(ALL).error, None, "step {step}");
            }
        }
        assert!(!stepper.back());
        let start = Stepper::load(script).unwrap().frame(ALL);
        assert_eq!(stepper.frame(ALL).term, start.term);
    }

    /// The rule a single-stepped reduction of `script` fires as its
    /// `count`th interaction.
    fn stepper_rule_at(script: &str, count: u64) -> Option<Rule> {
        let mut stepper = Stepper::load(script).unwrap();
        let mut rule = None;
        for _ in 0..count {
            rule = stepper.step().unwrap();
        }
        rule
    }

    #[test]
    fn old_states_are_forgotten_before_they_take_too_much_room() {
        let mut stepper = Stepper::load(EXPONENT).unwrap();
        stepper.snapshot_bytes = 20_000;
        let total = run_to_end(&mut stepper);
        let bytes: usize = stepper
            .snapshots
            .iter()
            .map(|checkpoint| checkpoint.machine.bytes())
            .sum();
        assert!(bytes <= 20_000, "{bytes}");
        // What is left of the past can still be gone back through, down to
        // the oldest state kept.
        let mut undone = 0;
        while stepper.back() {
            undone += 1;
            assert_eq!(stepper.steps(), total - undone);
        }
        assert!(undone > 0 && undone < total, "{undone} of {total}");
        assert!(!stepper.frame(ALL).can_go_back);
        // Starting over is always possible.
        stepper.reset();
        assert_eq!(stepper.steps(), 0);
    }

    #[test]
    fn going_back_with_little_room_still_reaches_the_start() {
        // Operations that grow, as Finish makes them, so that the only state
        // kept on the way is the first one.
        let run = || {
            let mut stepper = Stepper::load("fact 3").unwrap();
            let mut largest = stepper.current.bytes();
            let mut batch = 3;
            while stepper.advance(batch, OnBeta::Continue).unwrap().is_some() {
                largest = largest.max(stepper.current.bytes());
                batch = 2 * batch + 1;
            }
            (stepper, largest)
        };
        // With room for only a few states, those kept halfway on the way
        // back must not push out the first.
        for room in [2, 3, 4] {
            let (mut stepper, largest) = run();
            stepper.snapshot_bytes = room * largest;
            let total = stepper.steps();
            let mut undone = 0;
            while stepper.back() {
                undone += 1;
            }
            assert_eq!(undone, total, "room for {room} states");
            assert_eq!(stepper.steps(), 0);
        }
    }

    #[test]
    fn stepping_back_with_little_room_does_not_pile_up_operations() {
        // Room for the first state and one more: every stretch going back
        // goes into keeps a state halfway, finds no room for the next, and
        // keeps one near the target instead, which pushes the halfway one
        // out. The cuts left behind must not each become an operation that
        // every later step back does again, with a collection of its own.
        let mut stepper = Stepper::load("fact 3").unwrap();
        let mut largest = stepper.current.bytes();
        let mut batch = 3;
        while stepper.advance(batch, OnBeta::Continue).unwrap().is_some() {
            largest = largest.max(stepper.current.bytes());
            batch = 2 * batch + 1;
        }
        stepper.snapshot_bytes = 2 * largest;
        let operations = |stepper: &Stepper| {
            stepper
                .snapshots
                .iter()
                .map(|checkpoint| checkpoint.operations.len())
                .sum::<usize>()
                + stepper.since.len()
        };
        let before = operations(&stepper);
        while stepper.back() {
            // One cut for each state kept, at most.
            let bound = before + stepper.snapshots.len();
            assert!(operations(&stepper) <= bound, "{}", stepper.steps());
        }
    }

    #[test]
    fn reset_returns_to_the_start() {
        let mut stepper = Stepper::load(SCRIPT).unwrap();
        let start = stepper.frame(ALL);
        run_to_end(&mut stepper);
        stepper.reset();
        assert_eq!(stepper.frame(ALL), start);
        assert!(!stepper.back());
    }

    #[test]
    fn frames_are_consistent_pictures() {
        for script in [
            SCRIPT.to_owned(),
            "fact 2".to_owned(),
            "2 2 2 (\\x. x) (\\x. x)".to_owned(),
            "\\x. (\\f. f f) (\\g. x (\\y. g y))".to_owned(),
        ] {
            let mut stepper = Stepper::load(&script).unwrap();
            loop {
                let frame = stepper.frame(ALL);
                let ids: Vec<u64> = frame.nodes.iter().map(|node| node.id).collect();
                assert_eq!(frame.size, ids.len());
                for wire in &frame.wires {
                    assert!(ids.contains(&wire.a) && ids.contains(&wire.b));
                }
                if let Some(next) = &frame.next {
                    assert!(ids.contains(&next.upper) && ids.contains(&next.lower));
                }
                // Garbage is collected after every step, so only the term is
                // left: one tree, hanging from the root.
                let top: Vec<&str> = frame
                    .nodes
                    .iter()
                    .filter(|node| node.row == 0 && node.kind != "eraser")
                    .map(|node| node.kind)
                    .collect();
                assert_eq!(top, ["root"], "step {}", frame.step);
                // No node is drawn over another: in a row, nodes of the tree
                // are a column apart, and erasers half a column from the rest.
                for (i, a) in frame.nodes.iter().enumerate() {
                    for b in &frame.nodes[i + 1..] {
                        let room = if a.kind == "eraser" || b.kind == "eraser" {
                            0.5
                        } else {
                            1.0
                        };
                        assert!(
                            a.row != b.row || (a.column - b.column).abs() >= room,
                            "step {}: {} at {} and {} at {} in row {}",
                            frame.step,
                            a.kind,
                            a.column,
                            b.kind,
                            b.column,
                            a.row
                        );
                    }
                }
                if stepper.step().unwrap().is_none() {
                    break;
                }
            }
        }
    }

    #[test]
    fn large_nets_and_large_terms_are_left_out_of_the_frame() {
        // Two to the sixteenth: the net stays small while the term it stands
        // for grows to a hundred thousand nodes.
        let mut stepper = Stepper::load("2 2 2 2").unwrap();
        let mut too_large = 0;
        while stepper.advance(200, OnBeta::Continue).unwrap().is_some() {
            too_large += usize::from(stepper.frame(ALL).term == TOO_LARGE);
        }
        assert!(too_large > 0);
        let frame = stepper.frame(10);
        assert!(frame.size > 10);
        assert!(frame.nodes.is_empty() && frame.wires.is_empty());
        // A result of 131,075 nodes is within reach: it was read to its end.
        assert_eq!(frame.next, None);
        assert!(frame.normal);
    }

    #[test]
    fn a_result_too_large_to_read_stops_the_stepper() {
        // Forty doublings: a net of a few hundred nodes for a term of 2^41.
        // After the last interaction only reading all of it would tell that
        // it was the last.
        let mut stepper = Stepper::load("40 (\\x. f x x) a").unwrap();
        while stepper
            .advance(1 << 20, OnBeta::Continue)
            .unwrap()
            .is_some()
        {}
        let end = stepper.frame(ALL);
        assert_eq!((end.next.as_ref(), end.normal), (None, false));
        assert_eq!(end.stats.beta, 42);
        assert_eq!(end.term, TOO_LARGE);
        assert_eq!(end.error, None);
        // Nothing more fires, and asking again changes nothing.
        assert_eq!(stepper.step(), Ok(None));
        assert_eq!(stepper.advance(u64::MAX, OnBeta::Stop), Ok(None));
        assert_eq!(stepper.frame(ALL), end);
        // The way back is open, and leads here again.
        assert!(stepper.back());
        let before = stepper.frame(ALL);
        assert_eq!(before.step, end.step - 1);
        assert!(before.next.is_some());
        assert!(stepper.step().unwrap().is_some());
        assert_eq!(stepper.frame(ALL), end);
    }

    #[test]
    fn a_malformed_net_stops_the_stepper_until_it_goes_back() {
        // No rule makes a malformed net, so the halt is put in by hand.
        let mut stepper = Stepper::load(SCRIPT).unwrap();
        stepper.step().unwrap();
        let before = stepper.frame(ALL);
        stepper.failure = Some(Halt::Malformed("a test"));
        let broken = Some("malformed net: a test".to_owned());
        assert_eq!(stepper.frame(ALL).error, broken);
        for _ in 0..2 {
            assert_eq!(stepper.step(), Err(Halt::Malformed("a test")));
            assert_eq!(stepper.frame(ALL).error, broken);
        }
        assert!(stepper.back());
        assert_eq!(stepper.frame(ALL).error, None);
        assert!(stepper.step().unwrap().is_some());
        assert_eq!(stepper.frame(ALL), before);
        stepper.failure = Some(Halt::Malformed("a test"));
        stepper.reset();
        assert_eq!(stepper.frame(ALL).error, None);
    }

    #[test]
    fn a_term_too_large_to_build_is_refused() {
        // Each definition uses the one before twice: 3 × 2^n - 1 nodes.
        let mut script = "d0 = \\x. x\n".to_owned();
        for n in 1..=40 {
            script += &format!("d{n} = d{} d{}\n", n - 1, n - 1);
        }
        assert!(Stepper::load(&format!("{script}d18")).is_ok());
        assert_eq!(
            Stepper::load(&format!("{script}d19")).err(),
            Some(
                "the term has 1572863 nodes with its definitions expanded, \
                 more than the 1000000 the page takes"
                    .to_owned()
            )
        );
        assert!(Stepper::load(&format!("{script}d40")).is_err());
    }

    #[test]
    fn the_counters_do_not_depend_on_how_a_step_was_reached() {
        // Many nodes are discarded on the way, so when garbage is collected
        // differs a lot between one step at a time and one run to the end.
        let script = "fact 3";
        let mut stepped = Stepper::load(script).unwrap();
        let mut stats = vec![stepped.frame(ALL).stats];
        while stepped.step().unwrap().is_some() {
            stats.push(stepped.frame(ALL).stats);
        }
        assert!(stats.last().unwrap().collected > 100);
        let mut batched = Stepper::load(script).unwrap();
        while batched
            .advance(1 << 20, OnBeta::Continue)
            .unwrap()
            .is_some()
        {}
        while let Some(expected) = stats.pop() {
            let frame = batched.frame(0);
            assert_eq!(frame.stats, expected, "step {}", frame.step);
            assert_eq!(batched.back(), !stats.is_empty());
        }
    }

    #[test]
    fn the_picture_does_not_depend_on_how_a_step_was_reached() {
        // Run as the page runs Next β and then Finish, in slices that
        // double. Going back does the same interactions again in other
        // stretches, so garbage is collected at other times and the net
        // holds its nodes in other places.
        let mut stepper = Stepper::load("fact 3").unwrap();
        stepper.advance(u64::MAX, OnBeta::Stop).unwrap();
        let mut slice = 64;
        while stepper.advance(slice, OnBeta::Continue).unwrap().is_some() {
            slice *= 2;
        }
        let end = stepper.frame(ALL);
        assert!(stepper.back());
        assert!(stepper.step().unwrap().is_some());
        assert_eq!(stepper.frame(ALL), end);
    }

    #[test]
    fn frames_serialize_to_json() {
        let stepper = Stepper::load("\\x. x").unwrap();
        let json = serde_json::to_string(&stepper.frame(ALL)).unwrap();
        assert!(json.contains(r#""kind":"lam""#), "{json}");
        assert!(json.contains(r#""next":null"#), "{json}");
        assert!(json.contains(r#""size":2"#), "{json}");
        // The page shows the bookkeeping as one count, which the frame holds.
        let mut stepper = Stepper::load("(\\x. x) y").unwrap();
        run_to_end(&mut stepper);
        let json = serde_json::to_string(&stepper.frame(ALL)).unwrap();
        assert!(json.contains(r#""beta":1,"bookkeeping":2,"#), "{json}");
    }
}
