# Classical Sendov proof

These modules provide the proof of `Sendov.Classical.sendov` used in the
first-derivative case. They come from the local Sendov project's port of
[Terence Tao's formalization](https://github.com/teorth/sendov/tree/1ddea92d89f951a0a7cbbffa6c267cf7e6640b1d).
The upstream credits Lech Mazur and ProofAtlas for the proof and its first
Lean formalization. The Apache 2.0 license is included in `LICENSE`.

The local port moved the declarations into the `Sendov.Classical` namespace.
This copy adapts the module headers, imports, and proofs to the Quokka
project's Lean 4.32.0 and pinned Mathlib revision.
