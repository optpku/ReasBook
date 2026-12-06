/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Units
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Logic.Function.Iterate

/-!
# The state of the space-efficient square-root time algorithm (foundation for Algorithm 11.5.1)

Source (Shoup, §11.2.5, *A space-efficient square-root time algorithm*): with `p` a prime, `q` a
prime dividing `p - 1`, `γ ∈ Z_p^*` generating a subgroup `G ≤ Z_p^*` of order `q`, `α ∈ G`, and
`F : G → {0, …, q - 1}`, the algorithm maintains a pair `(x, β) ∈ {0, …, q - 1} × G` and, on each
visit to the main loop, advances it by

`x ← (x + F(β)) mod q,   β ← H(β)`

where `H` is the step function `β ↦ β·α·γ^{F(β)}` of Definition 11.5.1, while a second pair
`(x', β')` is advanced by the same transition twice (`repeat 2 times`) and a counter `i` is
incremented (`i ← i + 1`).

This module owns the reusable primitive of that item: the concrete pair transition `stepAdvance`
(and the counter update `stepI`), and the bundled record `State` whose fields are the observable
data of one algorithm run, namely the main pair `main = (x, β)`, the two-step-ahead pair
`ahead = (x', β')`, and the counter `i`. There is no opaque function field: both pairs are moved
by `Function.iterate (stepAdvance H F)`, and `State.visit` is one full visit of the loop body
(one main update, two ahead updates, counter increment). All source data are concrete; the only
deferred obligations are the `Prop`-valued equation laws, recorded with `:= sorry`.
-/

@[expose] public section

namespace DiscreteLog

/-- The pair transition of the source's inner updates
`x ← (x + F β) mod q, β ← H β`, applied to `(x, β)` in the main loop and to `(x', β')` in the
`repeat 2 times` block. It is polymorphic in an ambient group, as the step function itself is;
the reduction `mod q` is the `Fin q` addition. -/
def stepAdvance {G : Type u} [Group G] (H : G → G) {q : ℕ} (F : G → Fin q) :
    Fin q × G → Fin q × G :=
  fun s ↦ (s.1 + F s.2, H s.2)

/-- The improvement `x ← (x + F β) mod q` of the source's update, read at the first projection. -/
theorem stepAdvance_fst {G : Type u} [Group G] (H : G → G) {q : ℕ} (F : G → Fin q)
    (x : Fin q) (β : G) : (stepAdvance H F (x, β)).1 = x + F β :=
  sorry

/-- The step `β ← H β` of the source's update, read at the second projection. -/
theorem stepAdvance_snd {G : Type u} [Group G] (H : G → G) {q : ℕ} (F : G → Fin q)
    (x : Fin q) (β : G) : (stepAdvance H F (x, β)).2 = H β :=
  sorry

/-- The counter update `i ← i + 1` of the source, executed at the end of each main-loop visit. -/
def stepI (i : ℕ) : ℕ :=
  i + 1

/-- The normal form of the counter update: `stepI i = i + 1`, the source's `i ← i + 1`. -/
theorem stepI_apply (i : ℕ) : stepI i = i + 1 :=
  sorry

/-- The observable data of one run of Algorithm 11.5.1 after some number of loop visits: the main
pair `main = (x, β)`, the two-step-ahead pair `ahead = (x', β')`, and the loop counter `i`. The
carrier `K` is the source's subgroup `G ≤ Z_p^*`, and `q` is the source's reduction modulus, so
`Fin q` reads the source's `{0, …, q - 1}`. -/
structure State {p : ℕ} (K : Subgroup (ZMod p)ˣ) (q : ℕ) where
  /-- The main pair `(x, β)` of the source's loop. -/
  main : Fin q × K
  /-- The two-step-ahead pair `(x', β')` of the source's loop. -/
  ahead : Fin q × K
  /-- The loop counter `i` of the source's loop. -/
  i : ℕ

/-- One full visit of the source's loop body: the main update `x ← (x + F β) mod q, β ← H β`, the
`repeat 2 times` updates `x' ← (x' + F β') mod q, β' ← H β'` of the ahead pair, and the counter
update `i ← i + 1`. -/
def State.visit {p : ℕ} {K : Subgroup (ZMod p)ˣ} {q : ℕ} (H : K → K) (F : K → Fin q)
    (s : State K q) : State K q :=
  ⟨stepAdvance H F s.main, (stepAdvance H F)^[2] s.ahead, stepI s.i⟩

/-- The canonical constructor of the source's algorithm state at loop entry: `x ← 0, β ← α`
(main pair `(0, α)`), `x' ← F(β), β' ← H(β)` at `β = α` (ahead pair `(F α, H α)`), and `i ← 1`.
The nonemptiness of `Fin q` is derived from the primality of `q` in the statement, not stored. -/
def State.init {p : ℕ} {K : Subgroup (ZMod p)ˣ} (q : ℕ) (hq : q.Prime) (H : K → K)
    (F : K → Fin q) (α : K) : State K q where
  main := (⟨0, hq.pos⟩, α)
  ahead := (F α, H α)
  i := 1

/-- The main pair of `State.init` is `(0, α)`, the source's `x ← 0, β ← α`. -/
theorem State.init_main {p : ℕ} {K : Subgroup (ZMod p)ˣ} (q : ℕ) (hq : q.Prime) (H : K → K)
    (F : K → Fin q) (α : K) : (State.init q hq H F α).main = (⟨0, hq.pos⟩, α) :=
  sorry

/-- The ahead pair of `State.init` is `(F α, H α)`, the source's `x' ← F(β), β' ← H(β)` at
`β = α`. -/
theorem State.init_ahead {p : ℕ} {K : Subgroup (ZMod p)ˣ} (q : ℕ) (hq : q.Prime) (H : K → K)
    (F : K → Fin q) (α : K) : (State.init q hq H F α).ahead = (F α, H α) :=
  sorry

/-- The counter of `State.init` is `1`, the source's `i ← 1`. -/
theorem State.init_i {p : ℕ} {K : Subgroup (ZMod p)ˣ} (q : ℕ) (hq : q.Prime) (H : K → K)
    (F : K → Fin q) (α : K) : (State.init q hq H F α).i = 1 :=
  sorry

/-- After `n` visits of the main loop, the main pair is the `n`-fold iterate of `stepAdvance` at
`(0, α)`: `(x, β)` has become the result of `n` updates `x ← (x + F β) mod q, β ← H β`. -/
theorem State.main_step {p : ℕ} {K : Subgroup (ZMod p)ˣ} (q : ℕ) (hq : q.Prime) (H : K → K)
    (F : K → Fin q) (α : K) (n : ℕ) :
    ((State.visit H F)^[n] (State.init q hq H F α)).main =
      (stepAdvance H F)^[n] (⟨0, hq.pos⟩, α) :=
  sorry

/-- After `n` visits of the main loop, the ahead pair is the `2n`-fold iterate of `stepAdvance` at
`(F α, H α)`: `(x', β')` has undergone `2` updates per visit, the source's `repeat 2 times`. -/
theorem State.ahead_step {p : ℕ} {K : Subgroup (ZMod p)ˣ} (q : ℕ) (hq : q.Prime) (H : K → K)
    (F : K → Fin q) (α : K) (n : ℕ) :
    ((State.visit H F)^[n] (State.init q hq H F α)).ahead =
      (stepAdvance H F)^[2 * n] (F α, H α) :=
  sorry

/-- After `n` visits of the main loop, the counter is `n + 1`: the source's `i ← 1` followed by
`n` executions of `i ← i + 1`. -/
theorem State.counter_step {p : ℕ} {K : Subgroup (ZMod p)ˣ} (q : ℕ) (hq : q.Prime) (H : K → K)
    (F : K → Fin q) (α : K) (n : ℕ) : ((State.visit H F)^[n] (State.init q hq H F α)).i = n + 1 :=
  sorry

end DiscreteLog
