/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Notation_10_5_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Definition_10_5_1_DiscreteLog
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Notation_10_5_1_Exponent
public import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Exercise 11.3.1 (source §11.2.1 *Brute-force search*): the discrete-log problem instance

Source (Shoup, §11.2.1): "Suppose that `γ ∈ Z_p^*` generates a subgroup `G` of `Z_p^*` of order
`q > 1` (not necessarily prime), and we are given `p, q, γ` and `α ∈ G`, and wish to compute
`log_γ α`."

This is the mathematical setting on which §11.2.1's brute-force search operates. The chapter's
concrete `Z_p^*` is the unit group `(ZMod p)ˣ`; the subgroup `G = ⟨γ⟩` reuses mathlib's
`Subgroup.zpowers γ` and may be a proper subgroup of `Z_p^*` (the source requires only that `γ`
generates `G`). Its order is recorded by `orderOf γ = q`. The whole "given `p, q, γ, α`" tuple with its side conditions `hp : p.Prime`, `1 < q`,
`orderOf γ = q`, and `α ∈ ⟨γ⟩` is bundled in the structure `DiscreteLog.discreteLogProblem` (data in
`Type`, mirroring the chapter's `DiscreteLog.DiffieHellmanParameters` precedent). The source's
`log_γ α`, the unique integer `x` with `0 ≤ x < q` and `α = γ ^ x`, is the chapter's canonical value
`Ch10.discreteLog P.γ P.q _ P.α P.hmem`, exposed as `DiscreteLog.discreteLogProblem.log`; its spec
`log_spec` and uniqueness `log_unique` are thin companions of `Ch10.discreteLog_spec` and
`Ch10.discreteLog_unique`, and the witness form `∃ x, γ ^ x = α ∧ x < q` is `log_witness`.

Statements only; every theorem-like proof body is exactly `:= sorry`.
-/

@[expose] public section

namespace DiscreteLog

/-- Exercise 11.3.1 (source §11.2.1 *Brute-force search*): the discrete-log problem instance. The
source says: "suppose that `γ ∈ Z_p^*` generates a subgroup `G` of `Z_p^*` of order `q > 1` (not
necessarily prime), and we are given `p, q, γ, and α ∈ G`, and wish to compute `log_γ α`". This
bundles that given tuple: the prime `p`, the subgroup order `q` with `1 < q`, the base `γ` with
`horder : orderOf γ = q` recording the order of `G = ⟨γ⟩` (no generation of all of `Z_p^*` is
required, so `G` may be a proper subgroup), and the target `α` with `hmem : α ∈ ⟨γ⟩`. The generator
and order are explicit noncanonical choices, so this is a bundled `structure` in `Type`, never a
class. -/
structure discreteLogProblem where
  /-- The source's prime `p`, so that the ambient group is `Z_p^* = (ZMod p)ˣ`. -/
  p : ℕ
  /-- The source's requirement that `p` be prime. -/
  hp : p.Prime
  /-- The source's subgroup order `q`. -/
  q : ℕ
  /-- The source's requirement `q > 1`. -/
  hq : 1 < q
  /-- The source's base `γ ∈ Z_p^*`. -/
  γ : (ZMod p)ˣ
  /-- The source's statement that the subgroup `⟨γ⟩` has order `q`. -/
  horder : orderOf γ = q
  /-- The source's target `α ∈ Z_p^*`. -/
  α : (ZMod p)ˣ
  /-- The source's side condition `α ∈ G = ⟨γ⟩`. -/
  hmem : α ∈ Subgroup.zpowers γ

/-- The canonical constructor for the source's discrete-log problem instance, filling every field
with concrete terms from the given inputs `p, q, γ, α` and the side conditions of Exercise 11.3.1.
This is the `def` companion required for the structure owner: it returns real data and is not an
instance declaration. -/
def discreteLogProblem.mkProblem (p : ℕ) (hp : p.Prime) (q : ℕ) (hq : 1 < q) (γ α : (ZMod p)ˣ)
    (horder : orderOf γ = q) (hmem : α ∈ Subgroup.zpowers γ) :
    discreteLogProblem where
  p := p
  hp := hp
  q := q
  hq := hq
  γ := γ
  horder := horder
  α := α
  hmem := hmem

/-- The order divisibility `orderOf γ ∣ q` required by the chapter's discrete-log API
`Ch10.discreteLog`, recovered from the problem instance's order condition `orderOf γ = q`. -/
theorem discreteLogProblem.orderOf_dvd_q (P : discreteLogProblem) :
    orderOf P.γ ∣ P.q :=
  P.horder ▸ dvd_refl (orderOf P.γ)

/-- The source's discrete logarithm `log_γ α` for the problem instance of Exercise 11.3.1, as the
chapter's canonical integer representative `Ch10.discreteLog P.γ P.q _ P.α P.hmem` in the source
range `0 ≤ x < q`. The order divisibility is `P.orderOf_dvd_q`, obtained from `horder : orderOf γ =
q`; no separate witness choice is introduced. -/
noncomputable def discreteLogProblem.log (P : discreteLogProblem) : ℕ :=
  Ch10.discreteLog P.γ P.q P.orderOf_dvd_q P.α P.hmem

/-- Defining property of the source's discrete logarithm `log_γ α` for Exercise 11.3.1: `P.log`
satisfies `γ ^ P.log = P.α` and lies in the source's range `P.log < P.q`, as supplied by
`Ch10.discreteLog_spec`. -/
theorem discreteLogProblem.log_spec (P : discreteLogProblem) :
    P.γ ^ P.log = P.α ∧ P.log < P.q :=
  Ch10.discreteLog_spec P.γ P.q P.orderOf_dvd_q P.α P.hmem P.hq.pos

/-- The source's answer in witness form: for the problem instance of Exercise 11.3.1 there is an
integer `x` with `γ ^ x = α` and `x < q`, namely `P.log`. -/
theorem discreteLogProblem.log_witness (P : discreteLogProblem) :
    ∃ x : ℕ, P.γ ^ x = P.α ∧ x < P.q :=
  ⟨P.log, P.log_spec⟩

/-- Well-definedness of the source's `log_γ α` as the *unique* integer with `0 ≤ x < q` and
`α = γ ^ x`: any natural `x` with `γ ^ x = α` and `x < q` equals the problem's `P.log`, as stated
by `Ch10.discreteLog_unique`. -/
theorem discreteLogProblem.log_unique (P : discreteLogProblem) {x : ℕ}
    (hx : P.γ ^ x = P.α) (hxq : x < P.q) :
    x = P.log :=
  Ch10.discreteLog_unique P.γ P.q P.orderOf_dvd_q P.α P.hmem P.horder hx hxq

/-- Bridge to the existing `ℤ_q` owner of the discrete log: the integer `log_γ α` of Exercise
11.3.1 reduces to the canonical `Ch10.logZMod P.γ P.q _ P.α P.hmem` on the cast to `ZMod P.q`, so
later items can reuse the `ZMod q`-valued API of `Ch10.logZMod`. -/
theorem discreteLogProblem.log_eq_logZMod_val (P : discreteLogProblem) :
    (P.log : ZMod P.q) = Ch10.logZMod P.γ P.q P.orderOf_dvd_q P.α P.hmem :=
  Ch10.discreteLog_eq_logZMod_val P.γ P.q P.orderOf_dvd_q P.α P.hmem P.hq.pos

end DiscreteLog

-- Canonical-reuse anchors for Exercise 11.3.1: the subgroup generated by `γ`, the order owner, the
-- canonical cyclicity of `Z_p^*`, and the existing chapter owners of the discrete log and of the
-- exponentiation `γ ^ x`.
#check @Subgroup.zpowers
#check @Subgroup.mem_zpowers_iff
#check @orderOf
#check @ZMod.isCyclic_units_prime
#check @Ch10.discreteLog
#check @Ch10.discreteLog_spec
#check @Ch10.discreteLog_unique
#check @Ch10.logZMod
#check @Ch10.powZMod

end
