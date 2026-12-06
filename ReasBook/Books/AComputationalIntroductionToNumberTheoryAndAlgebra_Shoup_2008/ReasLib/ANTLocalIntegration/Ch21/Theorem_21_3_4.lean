/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Algebra.IsPrimePow
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Theorem_21_3_4_Composite
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Theorem_21_3_4_AksProcedure
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Remark_21_3_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Remark_21_3_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Remark_21_3_3
import Mathlib.Data.Nat.Prime.Basic
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Exercise_3_7_22
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Theorem_21_3_4_AksProcedure
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Remark_21_2_1_Admissibility
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Remark_21_3_3_Setup

/-!
# Theorem 21.5 (keyed as Theorem 21.3.4): composite input makes Algorithm AKS output `false`

Shoup, Chapter 21 "Deterministic primality testing", §21.2.2 Correctness: "If the input to
Algorithm AKS is composite, then the output is false." This is the soundness half of the
correctness statement "Algorithm AKS outputs true if and only if `n` is prime" (Shoup §21.2).

The formalized procedure `AKS.aks : ℕ → Bool` (Fig. 21.1) and the compositeness predicate
`AKS.isComposite` are owned by the foundation modules `Ch21.Theorem_21_3_4_AksProcedure` and
`Ch21.Theorem_21_3_4_Composite`. This file holds the labeled source-facing theorem
`AKS.aks_eq_false_of_not_prime` in the primitive form `2 ≤ n ∧ ¬ n.Prime`, together with the
source-wording bridge `AKS.aks_eq_false_of_isComposite` and the contrapositive companion
`AKS.aks_eq_true_imp_prime`. The completeness direction is owned by `AKS.aks_eq_true_of_natPrime`
in `Ch21.Remark_21_3_1`, and the Fig. 21.1 branch characterization is `AKS.aks_eq_false_iff` in
`Ch21.Theorem_21_3_4_AksProcedure`; neither is restated here.
-/

public section

namespace AKS

/-- Theorem 21.3.4 (1) (source Theorem 21.5): if the input to Algorithm AKS is composite, then the
output is false. Formally, for `2 ≤ n` with `n` not prime (i.e. `AKS.isComposite n`, a positive
integer `n > 1` that is not prime), the procedure `AKS.aks n` of Fig. 21.1 returns `false`. -/
theorem aks_eq_false_of_not_prime {n : ℕ} (hn : 2 ≤ n) (hnp : ¬ n.Prime) : aks n = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨hpow, hresult⟩ := (aks_eq_true_iff hn).mp h
  let r := aksAdmissibleR n
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpdvd : p ∣ n := Nat.minFac_dvd n
  have hpn : p < n := by
    apply lt_of_le_of_ne (Nat.le_of_dvd (by omega) hpdvd)
    intro he
    exact hnp (he ▸ hp)
  obtain ⟨hr, _, hade, hMin⟩ := aksAdmissibleR_spec n hn
  have hrp : r ≤ p := by
    apply hMin p hp.one_lt
    apply (isAdmissible_iff n p).mpr
    exact Or.inl ((Nat.gcd_eq_right hpdvd).symm ▸ hp.one_lt)
  have hrn : r ≠ n := ((hrp.trans_lt hpn).ne)
  obtain ⟨hcop, htests⟩ := hresult.resolve_left hrn
  have hrp' : r < p := by
    apply lt_of_le_of_ne hrp
    intro he
    change n.gcd r = 1 at hcop
    rw [he, Nat.gcd_eq_right hpdvd] at hcop
    exact hp.ne_one hcop
  have h1 : ¬ IsPrimePow n := by
    intro hpw
    obtain ⟨q, k, hq, hk, he⟩ := (isPrimePow_nat_iff n).mp hpw
    have hk' : 1 < k := by
      by_contra! hn1
      have e : k = 1 := by omega
      simp only [e, pow_one] at he
      exact hnp (he ▸ hq)
    exact hpow ⟨hn, q, k, hq.one_lt, hk', he⟩
  let S : AKSSetup := ⟨n, r, aksLoopBound n r, p, hp, hpdvd, hcop, hn, hr, by
    simp [aksLoopBound]⟩
  have h3 : S.CongruencesHold := by
    intro j hj
    exact aksCongruence_cast p n r j hp hpdvd (htests j hj)
  have h4 : S.OrderGt := by
    rcases (isAdmissible_iff n r).mp hade with hg | ⟨_, hOrder⟩
    · change n.gcd r = 1 at hcop
      rw [hcop] at hg
      omega
    · exact hOrder
  have h5 : S.LengthGt := by
    change 2 * Nat.size n * Nat.sqrt r < aksLoopBound n r
    simp [aksLoopBound]
  exact remark_21_3_3 S ⟨h1, hrp', h3, h4, h5⟩

/-- Source-wording bridge for Theorem 21.5: a composite input `n` in the book's sense
(`AKS.isComposite n`, i.e. `2 ≤ n` and `n` not prime) makes the procedure `AKS.aks n` output
`false`. -/
theorem aks_eq_false_of_isComposite {n : ℕ} (hn : isComposite n) : aks n = false :=
  let ⟨hge, hnp⟩ := (isComposite_iff n).mp hn
  aks_eq_false_of_not_prime hge hnp

/-- Contrapositive companion of Theorem 21.5: for `2 ≤ n`, if the procedure `AKS.aks n` returns
`true`, then `n` is prime. -/
theorem aks_eq_true_imp_prime {n : ℕ} (hn : 2 ≤ n) (h : aks n = true) : n.Prime := by
  by_contra hnp
  rw [aks_eq_false_of_not_prime hn hnp] at h
  contradiction

end AKS

end
