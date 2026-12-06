/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Remark_21_3_3_Setup
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Lemma_21_3_5
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Lemma_21_3_6
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Lemma_21_3_7
import Mathlib.FieldTheory.Finite.GaloisField
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Remark_21_3_3_Setup
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Definition_21_3_6_AKS
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Definition_21_3_6_PairOrder
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch21.Assumption_21_3_4
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Remark_21_3_7_PowAction
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch21.Remark_21_3_7

/-!
# Remark 21.3.3: the AKS correctness assumptions are mutually inconsistent

Shoup, Chapter 21, "21.2.2 Correctness": after recording the abstract assumptions `(A0)`–`(A5)`
of the AKS correctness proof, the text fixes `(A0)` as the standing context and states that
assumptions `(A1)`, `(A2)`, `(A3)`, `(A4)`, and `(A5)` cannot all be true simultaneously.

The standing context `(A0)` and the five assumptions are owned by the foundation module
`Ch21.Remark_21_3_3_Setup`, which also exports the unfolding API
`AKSSetup.notPrimePower_spec`, `AKSSetup.primeGtR_spec`, `AKSSetup.congruencesHold_spec`,
`AKSSetup.orderGt_spec`, and `AKSSetup.lengthGt_spec` for later items that invoke the
assumptions one at a time. This file holds the labeled source-facing entry
`AKS.remark_21_3_3`.
-/

public section

open AKS Polynomial ANTLocal.Ch21

private theorem exists_primitive_root (S : AKSSetup) [Fact S.p.Prime] :
    ∃ ζ : GaloisField S.p S.s, IsPrimitiveRoot ζ S.r := by
  letI : NeZero S.r := ⟨by
    have := S.h_r
    omega⟩
  have hs : 0 < S.s := orderOf_pos S.pUnit
  let F := GaloisField S.p S.s
  have hF : Nat.card F = S.p ^ S.s := GaloisField.card _ _ hs.ne'
  have hp_power : ((S.p : ZMod S.r) ^ S.s) = 1 := by
    have h := congrArg (fun a : (ZMod S.r)ˣ ↦ (a : ZMod S.r)) (pow_orderOf_eq_one S.pUnit)
    simpa only [AKSSetup.s, AKSSetup.pUnit, Units.val_pow_eq_pow_val,
      ZMod.coe_unitOfCoprime, Units.val_one] using h
  have hp_pow_pos : 1 ≤ S.p ^ S.s := Nat.succ_le_of_lt (pow_pos S.h_prime.pos _)
  have hdvd : S.r ∣ Nat.card F - 1 := by
    rw [hF, ← ZMod.natCast_eq_zero_iff]
    rw [Nat.cast_sub hp_pow_pos, Nat.cast_pow, Nat.cast_one, hp_power, sub_self]
  have hCup : IsCyclic Fˣ := inferInstance
  obtain ⟨a, ha⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hCup
  have horder : S.r ∣ orderOf a := by rwa [ha, Nat.card_units]
  let w := a ^ (orderOf a / S.r)
  have hw : orderOf (w : F) = S.r := by
    rw [orderOf_units]
    exact orderOf_pow_orderOf_div (orderOf_pos a).ne' horder
  exact ⟨w, hw ▸ IsPrimitiveRoot.orderOf (w : F)⟩

private theorem upper_lower_conflict (S : AKSSetup) (h1 : S.NotPrimePower)
    (h2 : S.PrimeGtR) (h3 : S.CongruencesHold) (h4 : S.OrderGt) (h5 : S.LengthGt) : False := by
  letI : Fact S.p.Prime := ⟨S.h_prime⟩
  let F := GaloisField S.p S.s
  obtain ⟨ζ, hζ⟩ := exists_primitive_root S
  have hr : 0 < S.r := zero_lt_one.trans S.h_r
  have hp : Nat.Coprime S.p S.r := S.h_coprime.coprime_dvd_left S.h_dvd
  have hξ : S.quotientXi = ξ S.p S.r := by
    unfold AKSSetup.quotientXi ξ AdjoinRoot.root
    rfl
  have heval (j : ℕ) (hj₀ : 1 ≤ j) (hj₁ : j ≤ S.ell) :
      (ξ S.p S.r + j) ^ S.n = (ξ S.p S.r) ^ S.n + j := by
    have h := h3 j (Finset.mem_Icc.mpr ⟨hj₀, hj₁⟩)
    simp only [map_pow, map_add, map_natCast] at h
    rw [← hξ]
    exact h
  let T := AKSLower.evaluationHom S.p S.r ζ hζ.pow_eq_one
  have hsigma : S.sigma S.n = substitution S.p S.r S.n hr := by
    apply Ideal.Quotient.algHom_ext (ZMod S.p)
    apply Polynomial.algHom_ext
    change S.sigma S.n S.quotientXi = substitution S.p S.r S.n hr S.quotientXi
    rw [S.sigma_apply_xi, map_pow]
    change S.quotientXi ^ S.n = substitution S.p S.r S.n hr S.quotientXi
    rw [hξ]
    have hroot : substitution S.p S.r S.n hr (ξ S.p S.r) = (ξ S.p S.r) ^ S.n :=
      AdjoinRoot.liftAlgHom_root _ _ _ _
    exact hroot.symm
  have himage : T '' D S.p S.r S.n hr S.h_coprime =
      PowAction.image T.toRingHom (S.sigma S.n).toRingHom S.n := by
    rw [hsigma]
    unfold D PowAction.image PowAction.locus σ
    rfl
  have ht : Nat.card (generatedGroup S.p S.n S.r hp S.h_coprime) = S.t := by
    change Nat.card ↥(Subgroup.closure ({S.pUnit,S.nUnit} : Set (ZMod S.r)ˣ)) =
      Nat.card ↥(Subgroup.zpowers S.pUnit ⊔ Subgroup.zpowers S.nUnit)
    rw [show ({S.pUnit,S.nUnit} : Set (ZMod S.r)ˣ) = {S.pUnit} ∪ {S.nUnit} by
      ext
      simp [or_comm]]
    simp only [Subgroup.closure_union, Subgroup.zpowers_eq_closure]
  have hLower := image_size_lower_bound S.p S.n S.r S.ell S.h_n S.h_r S.h_ell
    S.h_dvd S.h_coprime hp h2 heval F ζ hζ hζ.pow_eq_one
  change 2 ^ min _ _ - 1 ≤ Nat.card ↥(T '' D S.p S.r S.n hr S.h_coprime) at hLower
  rw [Nat.card_coe_set_eq, ht, himage] at hLower
  have hUpper := S.image_ncard_le T.toRingHom h1
  exact (S.two_pow_min_sub_one_gt_pow h4 h5).not_ge (hLower.trans hUpper)

/-- Remark 21.3.3: under the standing context `(A0)`, the assumptions `(A1)` `n` is not a prime
power, `(A2)` `p > r`, `(A3)` the congruences `(X + j)^n ≡ X^n + j (mod X^r − 1)` hold in
`Z_p[X]` for `j = 1, …, ℓ`, `(A4)` the multiplicative order of `[n]_r ∈ Z_r^*` exceeds
`4·len(n)^2`, and `(A5)` `ℓ > 2·len(n)·⌊r^(1/2)⌋` cannot all hold at once.

This is the source's goal sentence: "assumptions (A1), (A2), (A3), (A4), and (A5) cannot all be
true simultaneously". -/
theorem AKS.remark_21_3_3 (S : AKSSetup) :
    ¬ (S.NotPrimePower ∧ S.PrimeGtR ∧ S.CongruencesHold ∧ S.OrderGt ∧ S.LengthGt) := by
  rintro ⟨h1, h2, h3, h4, h5⟩
  exact upper_lower_conflict S h1 h2 h3 h4 h5

end
