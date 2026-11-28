# levy

levy is an interpreter for the untyped λ-calculus that reduces terms *optimally*, in the sense Jean-Jacques Lévy defined in 1978: when evaluation copies a function, the work inside it is not copied with it. levy contracts each family of redexes once, so it takes the fewest β-steps that any evaluator can. It comes with a REPL and a web page where you can watch a reduction one graph rewrite at a time.

![The web page in the middle of a reduction: a fan is about to copy the abstraction λx, while the redex (λy. y) x inside it is stored once](docs/screenshot.png)

## Optimal reduction

An ordinary evaluator shares an argument between its uses, but not the work inside a function body. Copy `\x. (\y. y) x` to two places, and the redex `(\y. y) x` in it is reduced once in each copy. Nest that a few times and the copies multiply:

| Term | Normal order | levy |
|---|---|---|
| `2 2 2 2 id id` | 258,294 β-steps | 27 β-steps |
| `fact 5` | 26,898 | 123 |
| `fib 20` | 255,319 | 283 |

Numbers are Church numerals, and `id`, `fact` and `fib` come from `examples/prelude.lam`. The REPL's `:compare` prints both counts for any term.

The catch is bookkeeping. Keeping all that sharing correct takes many small graph rewrites besides the β-steps (635,474 of them for `fib 20`), so on everyday programs levy is slower than an ordinary evaluator. It is a way to see and study optimal reduction, not to run programs fast; see [Limitations](#limitations).

## Interaction nets

levy does not rewrite the term as text. It turns it into an *interaction net*: a graph with a node for every λ and every application, where computing means applying a few local rules, each of which rewrites one pair of nodes wired to each other. Two more kinds of node do the bookkeeping. A *fan* lets one subterm be used in several places, and copies it one node at a time, only when the reduction gets there. A *delimiter* marks the border of a scope, so that the copies of a λ keep their variables apart. Since nothing is copied before it has to be, a redex inside a shared function is reduced once, for all of its copies at the same time. At any point the net can be read back as an ordinary term.

In the screenshot, the triangle is a fan and the half discs are delimiters. The fan is about to copy `λx`, the highlighted pair, while the redex `(λy. y) x` below it is stored once, even though the term read back from the net, under *Term*, has it twice.

## Try it

The web page needs the `wasm32-unknown-unknown` target and `wasm-pack`:

```
rustup target add wasm32-unknown-unknown
cargo install wasm-pack
scripts/build-web.sh
python3 -m http.server --directory web 8000
```

Then open <http://localhost:8000>, pick an example, and press Step or Play.

The REPL needs only Cargo:

```
cargo run --release -p levy -- examples/prelude.lam
```

Enter a term to reduce it, or `name = term` to define a name.

```
λ> fact 4
λ> :compare fib 12      -- optimal versus normal order
λ> :trace (\f. f (f a)) (\x. (\y. y) x)
λ> :help
```

## The web page

The page shows the net, the term it stands for, the pair of nodes about to interact, and counters. Arrow keys step forwards and backwards, space plays, `b` runs to the next β-step and `f` fits the net in view. Ctrl+Enter in the script loads it, and scripts can use every definition in `examples/prelude.lam`. Finish and Next β can be stopped by pressing them again. Scroll or pinch to zoom, drag to pan.

## The REPL

### Syntax

| Form | Meaning |
|---|---|
| `\x. body` or `λx. body` | abstraction; `\x y. body` binds several names |
| `f a b` | application, associating to the left |
| `3` | the Church numeral for 3, up to 10000 |
| `-- text` | comment |

Definitions are expanded when a term is parsed, so a definition cannot refer to itself: recursion goes through a fixed-point combinator, like `fix` in the prelude. A name used before it is defined stays a free variable, and the REPL points it out.

### Commands

| Command | What it does |
|---|---|
| `:compare TERM` | reduce `TERM` both optimally and in normal order |
| `:trace TERM` | show the term after each β-step, up to 100 of them |
| `:dot TERM` | print the net of `TERM` in Graphviz format |
| `:load FILE` | run the statements of a file |
| `:defs` | list the definitions |
| `:fuel [N]` | show or set the limit on the work of one evaluation |
| `:help`, `:quit` | list the commands, leave |

### Stopping

An evaluation stops when you press Ctrl-C or when it runs out of fuel, and either way the session goes on. Fuel bounds the work of one evaluation: every node of the net that the machine visits costs a unit of fuel, and an evaluation gets 100 million units unless `:fuel` sets another limit. For ordinary terms that is a few seconds, and it bounds the memory too.

### Files and scripts

In a file, a statement runs on over the indented lines that follow it, and commands are not allowed. A bad statement is reported with its line and column, and loading goes on with the next one.

With `-e STATEMENT`, or when standard input is not a terminal, nothing is asked: results go to standard output, errors to standard error, and the exit status is nonzero if a statement failed. Ctrl-C ends such a run as it ends any other command. Each `-e` and each line of standard input is one statement or command, as at the prompt, so an indented line there does not continue the one before. A script whose statements run on over indented lines needs `levy FILE` or `:load FILE`.

```
levy examples/prelude.lam -e 'fact 5' -e ':compare fib 10'
```

## How it works

levy follows Lambdascope (van Oostrom, van de Looij and Zwitserlood, 2004), the smallest known way to do optimal reduction with an interaction net. The idea is: turn the term into a graph that stores every shared piece once, rewrite that graph with a handful of local rules, and read a term back out of it whenever you want to look.

1. **Translation** (`translate.rs`). Every abstraction and every application becomes a node, and every variable becomes a wire back to the abstraction that binds it. Each time that wire leaves an abstraction on its way, it passes through a *delimiter*, a node that marks the edge of a scope. A variable used more than once gets *fans*, which split its wire so that all the uses share it.
2. **Rules** (`rules.rs`). Every node has one *principal* port, and two nodes interact only when their principal ports are wired to each other. There are four rules. *Beta* is the real computation: an application meets its abstraction, both disappear, and two delimiters are left around what used to be the body. Two fans, or two delimiters, of the same level *annihilate* each other. A delimiter that reaches the root or a free variable *dissolves*. Any other pair with a fan or a delimiter in it *commutes*: the two nodes pass through each other, each copied once for every auxiliary port of the other, with their levels adjusted much like de Bruijn indices. Delimiters of the same level that pile up are merged into one node, so a whole stack moves in a single interaction.
3. **Strategy** (`machine.rs`, `walk.rs`). The machine walks the net the way you would read the term, head first, and rewrites only the interacting pairs it runs into. That is leftmost-outermost order, so a redex nothing needs is never touched, and an argument that would loop forever costs nothing if it is thrown away. The walk remembers where it stopped, so stepping through a reduction costs no more than running it in one go. Every node it visits costs one unit of fuel, which is what stops a reduction that would never end.
4. **Readback** (`walk.rs`, `context.rs`). The same walk, with rewriting turned off, turns the net back into a term at any point. One node can stand for several places in the term, so the walk carries a *context* that remembers which fan branches it came through and which scopes it has left. It only ever goes back to an earlier context in the reverse of the order it reached them, so it keeps a single context, changes it in place, and logs how to undo each change, with one entry for a whole stack of delimiters. Most steps of the walk cost the same however deeply the scopes nest; closing or opening a scope also moves the scopes inside it.
5. **Garbage collection** (`gc.rs`). Anything a reading from the root can no longer reach is thrown away.

## How it is checked

levy is tested against a much simpler reducer that is easy to trust. `reference.rs` does plain normal-order reduction on terms that carry Lévy labels, which gives both the normal form and the number of redex families: exactly the number of β-steps an optimal reducer has to take.

`crates/core/tests/differential.rs` runs both of them on every closed term of up to 10 nodes, on 63,000 random terms of 10 to 200 nodes, with and without free variables, and on a set of classic examples written with the prelude. The normal forms have to match, and levy has to fire exactly one beta interaction per family. The tests also check that:

- reading back a freshly translated net gives the term back;
- no rule but beta changes the term a net stands for, with every kind of interaction watched at least twenty times;
- a reduction ends with the same result and the same counts whether it runs in one go, one interaction at a time, in batches, in slices of fuel, or with garbage collected after every interaction;
- a term with no normal form stops at the fuel limit.

```
cargo test --release
```

The random terms come from a fixed seed, so a failure can always be reproduced. To try other terms, set `LEVY_TEST_SEED`, as in `LEVY_TEST_SEED=7 cargo test --release`.

## Limitations

- **Optimal in β-steps, not in time.** Keeping the sharing correct takes a lot of bookkeeping, and the bookkeeping dominates: `fib 20` takes 283 β-steps but 635,474 bookkeeping interactions. Merging stacked delimiters cuts that work by up to a factor of three (2.4 on `fib 20`, much less where few delimiters pile up), but other known remedies, such as safe fans or collecting fans with a dead branch, are not implemented. On everyday programs a conventional lazy evaluator is much faster; levy wins when sharing under binders really matters.
- **Normal forms stay shared.** The net of a normal form can still hold fans and delimiters that will never move again. Reading it back gives the plain term, but the picture on the page can hold nodes that are not in the term.
- **Big results need fuel.** Reading a result costs at least one unit of fuel per node of the result, and more where the result stays shared: about 4.5 per node for a large Church numeral. The REPL allows 100 million units per evaluation, a few seconds of work, enough to read a numeral of up to roughly 20 million nodes. Bigger results need a higher `:fuel`, and about 80 bytes of memory per node.
- **Fuel counts nodes, not time.** A step of the walk goes through one node, and most steps take about the same time. Where scopes nest thousands deep they do not: a stack of delimiters closes or opens a scope for each delimiter in it, and closing or opening a scope moves the scopes inside it. A term that uses a variable bound thousands of binders out, thousands of times, can take seconds to read while spending little fuel.
- **One pair at a time.** Reducing interacting pairs in parallel would contract redexes that are not needed, and optimality would be lost.
- **Family counts are fingerprints.** The reference reducer hashes Lévy labels instead of storing them, so in principle a collision could throw its count off. The odds are negligible.
- **The page draws up to 700 nodes.** Bigger nets can still be stepped through, with the term and the counters as the only feedback.
- **The page looks a million nodes ahead.** After each interaction it walks on to the next one, or to the end of the term, and gives up after a million nodes. Stepping then stops for good, without knowing whether the net is in normal form. That happens when the result is larger than that, and also in the middle of a reduction whose next interaction lies further on, for example past an argument that is already a large normal form.
- **Definitions are expanded, not shared.** A name stands for a whole term wherever it is used, so a term that uses a definition twice is reduced with two copies of it. A chain of definitions that each use the one before twice is quick to write and doubles in size at every link. The REPL refuses a term with more nodes than it has units of fuel, and the page one of more than a million.

## References

- J.-J. Lévy, *Réductions correctes et optimales dans le lambda-calcul*, 1978.
- J. Lamping, *An algorithm for optimal lambda calculus reduction*, POPL 1990.
- A. Asperti and S. Guerrini, *The Optimal Implementation of Functional Programming Languages*, Cambridge University Press, 1998.
- V. van Oostrom, K.-J. van de Looij and M. Zwitserlood, *Lambdascope: another optimal implementation of the lambda-calculus*, 2004.
