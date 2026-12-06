/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Exercise_11_4_1_LocalResidues
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Proposition_11_4_1
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# The CRT-combined discrete logarithm of §11.2.4 (foundation for Definition 11.4.1)

Source (Shoup, §11.2.4): if the local exponents `xᵢ` of `p - 1 = ∏ᵢ qᵢ^{eᵢ}` are known
(Algorithm RDL), then the global exponent `x = log_γ α` is recovered by the Chinese remainder
theorem from `x ≡ xᵢ (mod qᵢ^{eᵢ})`.

This module owns the reusable primitive data of that step:

* `DiscreteLog.qMax p` — the source's `q := max{q₁,…,q_r}`, the largest prime divisor of
  `p - 1` (`0` on the empty support, i.e. `p = 2`);
* `DiscreteLog.crtModuli p` — the family of prime powers `q ^ (p - 1).factorization q`;
* `DiscreteLog.combinedLog` — the `ℕ`-valued exponent obtained from the local residues
  `DiscreteLog.cofactorLog` by `Nat.chineseRemainderOfFinset`;

with companions `qMax_eq`, `qMax_mem_factorization`, `qMax_le_of_mem_factorization`,
`crtModuli_eq`, `crtModuli_dvd`, `combinedLog_def`, `combinedLog_congr`, `combinedLog_lt`,
`combinedLog_eq_of_range`, and `combinedLog_modEq`.

Statements only; every deferred proof body is exactly `:= sorry`.
-/

@[expose] public section

namespace DiscreteLog

/-- The source quantity `q := max{q₁,…,q_r}` of Definition 11.4.1: the largest prime dividing
`p - 1`. It is `((p - 1).factorization.support).sup id`, so it is `0` when `p - 1 = 1`
(the degenerate case `p = 2`, where the support is empty). -/
noncomputable def qMax (p : ℕ) : ℕ :=
  ((p - 1).factorization.support).sup id

/-- Defining equation of `qMax`: it is the supremum of the prime divisors of `p - 1`. -/
theorem qMax_eq (p : ℕ) :
    qMax p = ((p - 1).factorization.support).sup id :=
  rfl

/-- When `p - 1` has a prime divisor, the largest prime divisor `qMax p` is itself a prime divisor
of `p - 1`. -/
theorem qMax_mem_factorization (p : ℕ) (h : (p - 1).factorization.support.Nonempty) :
    qMax p ∈ (p - 1).factorization.support :=
  sorry

/-- Maximality of `qMax`: every prime divisor `q` of `p - 1` satisfies `q ≤ qMax p`. -/
theorem qMax_le_of_mem_factorization (p q : ℕ) (hq : q ∈ (p - 1).factorization.support) :
    q ≤ qMax p :=
  sorry

/-- The prime-power moduli family of the CRT step: `crtModuli p q = q ^ (p - 1).factorization q`,
the source's `qᵢ^{eᵢ}`. -/
def crtModuli (p : ℕ) : ℕ → ℕ :=
  fun q ↦ q ^ (p - 1).factorization q

/-- Defining equation of `crtModuli`. -/
theorem crtModuli_eq (p q : ℕ) :
    crtModuli p q = q ^ (p - 1).factorization q :=
  rfl

/-- Nonvanishing of the prime-power moduli: every prime divisor `q` of `p - 1` gives
`crtModuli p q = q ^ (p - 1).factorization q ≠ 0`. This is the well-definedness side condition of
the CRT owner `Nat.chineseRemainderOfFinset`. -/
theorem crtModuli_ne_zero (p : ℕ) {q : ℕ} (hq : q ∈ (p - 1).factorization.support) :
    crtModuli p q ≠ 0 :=
  sorry

/-- Pairwise coprimality of the prime-power moduli `crtModuli p`: distinct prime divisors of `p - 1`
give coprime prime powers. This is the coprimality side condition of the CRT owner
`Nat.chineseRemainderOfFinset`. -/
theorem pairwise_coprime_crtModuli (p : ℕ) :
    Set.Pairwise (p - 1).factorization.support (Function.onFun Nat.Coprime (crtModuli p)) :=
  sorry

/-- The prime power `crtModuli p q = q ^ (p - 1).factorization q` of a prime divisor `q` of
`p - 1` divides `p - 1`; this is the divisibility certificate required by the local-residue owner
`DiscreteLog.cofactorLog` of Algorithm RDL. -/
theorem crtModuli_dvd (p : ℕ) (hp : p.Prime) {q : ℕ}
    (hq : q ∈ (p - 1).factorization.support) :
    crtModuli p q ∣ p - 1 :=
  sorry

/-- The local-residue family of the CRT step: for a prime divisor `q` of `p - 1`, the value is the
local exponent `DiscreteLog.cofactorLog p hp γ α x hx hgen q` of Algorithm RDL, with the
divisibility certificate supplied by `crtModuli_dvd`. -/
noncomputable def crtResidue (p : ℕ) (hp : p.Prime) (γ α : (ZMod p)ˣ) (x : ℕ)
    (hx : γ ^ x = α) (hgen : Subgroup.zpowers γ = ⊤) (q : ℕ)
    (hq : q ∈ (p - 1).factorization.support) : ℕ :=
  cofactorLog p hp γ α x hx hgen q hq (crtModuli_dvd p hp hq)

/-- Defining equation of `crtResidue`: it is the Algorithm RDL local exponent `cofactorLog` at the
prime `q`. -/
theorem crtResidue_eq (p : ℕ) (hp : p.Prime) (γ α : (ZMod p)ˣ) (x : ℕ)
    (hx : γ ^ x = α) (hgen : Subgroup.zpowers γ = ⊤) (q : ℕ)
    (hq : q ∈ (p - 1).factorization.support) :
    crtResidue p hp γ α x hx hgen q hq
      = cofactorLog p hp γ α x hx hgen q hq (crtModuli_dvd p hp hq) :=
  rfl

/-- The source's global exponent recovered from the local residues `xᵢ`: for a prime `p`, a
generator `γ` of `Z_p^* = (ZMod p)ˣ`, and `γ ^ x = α`, the Chinese remainder theorem combines
`DiscreteLog.cofactorLog p hp γ α x hx hgen q …` over the prime divisors `q` of `p - 1` into the
unique `k < ∏ q ^ (p - 1).factorization q` with `k ≡ xᵢ [MOD q^{eᵢ}]`. It is concrete
`ℕ` data
(the value of the CRT subtype), not an existential witness. -/
noncomputable def combinedLog (p : ℕ) (hp : p.Prime) (γ α : (ZMod p)ˣ) (x : ℕ)
    (hx : γ ^ x = α) (hgen : Subgroup.zpowers γ = ⊤) : ℕ :=
  (Nat.chineseRemainderOfFinset
      (fun q ↦ if hq : q ∈ (p - 1).factorization.support then
          crtResidue p hp γ α x hx hgen q hq else 0)
      (crtModuli p) (p - 1).factorization.support
      (fun _ hq ↦ crtModuli_ne_zero p hq)
      (pairwise_coprime_crtModuli p) :
      { k // ∀ q ∈ (p - 1).factorization.support, k ≡ _ [MOD _] }).1

/-- Defining equation of `combinedLog`: it is the value of the mathlib CRT combination
`Nat.chineseRemainderOfFinset` of the local residues `cofactorLog` over the prime powers
`crtModuli p`. -/
theorem combinedLog_def (p : ℕ) (hp : p.Prime) (γ α : (ZMod p)ˣ) (x : ℕ)
    (hx : γ ^ x = α) (hgen : Subgroup.zpowers γ = ⊤) :
    combinedLog p hp γ α x hx hgen
      = (Nat.chineseRemainderOfFinset
          (fun q ↦ if hq : q ∈ (p - 1).factorization.support then
              crtResidue p hp γ α x hx hgen q hq else 0)
          (crtModuli p) (p - 1).factorization.support
          (fun _ hq ↦ crtModuli_ne_zero p hq)
          (pairwise_coprime_crtModuli p) :
          { k // ∀ q ∈ (p - 1).factorization.support, k ≡ _ [MOD _] }).1 :=
  rfl

/-- The global congruence clause of Definition 11.4.1: the CRT-combined exponent is congruent to
each local exponent modulo the corresponding prime power,
`combinedLog … ≡ xᵢ [MOD q ^ (p - 1).factorization q]`. -/
theorem combinedLog_congr (p : ℕ) (hp : p.Prime) (γ α : (ZMod p)ˣ) (x : ℕ)
    (hx : γ ^ x = α) (hgen : Subgroup.zpowers γ = ⊤) (q : ℕ)
    (hq : q ∈ (p - 1).factorization.support) :
    combinedLog p hp γ α x hx hgen
      ≡ crtResidue p hp γ α x hx hgen q hq [MOD crtModuli p q] :=
  sorry

/-- The range clause of Definition 11.4.1: for `p ≥ 2` the CRT-combined exponent lies in the
source range `0 ≤ x < p - 1` (since `∏ q ^ (p - 1).factorization q = p - 1`). -/
theorem combinedLog_lt (p : ℕ) (hp : p.Prime) (hp2 : 2 ≤ p) (γ α : (ZMod p)ˣ) (x : ℕ)
    (hx : γ ^ x = α) (hgen : Subgroup.zpowers γ = ⊤) :
    combinedLog p hp γ α x hx hgen < p - 1 :=
  sorry

/-- Correctness of the CRT step: when the global exponent is already in the source range
`x < p - 1`, the CRT-combined exponent equals `x`. Thus the algorithm `RDL` + CRT prints the exact
discrete logarithm `x = log_γ α`. -/
theorem combinedLog_eq_of_range (p : ℕ) (hp : p.Prime) (γ α : (ZMod p)ˣ) (x : ℕ)
    (hx : γ ^ x = α) (hgen : Subgroup.zpowers γ = ⊤) (hlt : x < p - 1) :
    combinedLog p hp γ α x hx hgen = x :=
  sorry

/-- Correctness of the CRT step in `Nat.ModEq` form: the CRT-combined exponent is congruent to the
global exponent modulo `p - 1`, for all `x` with `γ ^ x = α`. -/
theorem combinedLog_modEq (p : ℕ) (hp : p.Prime) (hp2 : 2 ≤ p) (γ α : (ZMod p)ˣ) (x : ℕ)
    (hx : γ ^ x = α) (hgen : Subgroup.zpowers γ = ⊤) :
    x ≡ combinedLog p hp γ α x hx hgen [MOD p - 1] :=
  sorry

end DiscreteLog

end
