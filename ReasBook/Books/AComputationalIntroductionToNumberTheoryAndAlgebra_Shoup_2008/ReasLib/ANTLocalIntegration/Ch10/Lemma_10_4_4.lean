/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.ExponentFactoring
import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch10.Lemma_10_4_7
import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch10.Lemma_10_4_3
/-! General case: g is the MAXIMUM of the component 2-adic exponents,
unlike the MINIMUM in the earlier Miller–Rabin counting argument. -/
@[expose] public section
namespace ANTLocal.Ch10.GeneralBadSubgroup
open ANTLocal.Primality ANTLocal.ExponentFactoring
private theorem component_neg_one_ne_one {n r : ℕ} (F : OddFactorization n r) (i : Fin r) :
    (-1 : (ZMod (F.p i ^ F.e i))ˣ) ≠ 1 := by
  intro h
  have hv : (-1 : ZMod (F.p i ^ F.e i)) = 1 := congrArg Units.val h
  have hv' := congrArg (fun x : ZMod (F.p i ^ F.e i) => x + 1) hv
  have hz : (2 : ZMod (F.p i ^ F.e i)) = 0 := by
    simpa only [neg_add_cancel, one_add_one_eq_two] using hv'.symm
  have hp : F.p i ∣ 2 :=
    (dvd_pow_self _ (F.exponent_pos i).ne').trans ((ZMod.natCast_eq_zero_iff 2 _).mp hz)
  have hle := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) hp
  have hge := (F.prime i).two_le
  obtain ⟨k, hk⟩ := F.odd i
  omega

theorem bad_subgroup (n r f : ℕ) (F : OddFactorization n r) (hr : 2≤r)
    (hf : 0<f) (hlambda : reducedTotient n∣f) :
    1≤maximumH F ∧ maximumH F≤twoExp f ∧
      signedPowerPreimage n (mainExponent F f)≠⊤ ∧
      ∀ a : (ZMod n)ˣ, a∉signedPowerPreimage n (mainExponent F f) →
        ∃ d, trial n f a.val.val=some d ∧ ProperFactor n d := by
  classical
  have hm := Ch10.exponentFactoring_maximumH_bounds n r f F hr hf hlambda
  obtain ⟨⟨k, hk⟩, htype, hcrt⟩ := ANTLocal.Ch10.CRTImages.image_classification n r f F hr hf hlambda
  let v (i : Fin r) : (ZMod (F.p i ^ F.e i))ˣ := if i = k then -1 else 1
  have hv (i : Fin r) : v i ∈ componentImage F f i := by
    by_cases h : i = k
    · subst i
      rw [show v k = -1 from if_pos rfl, (htype k).1 hk]
      exact Subgroup.mem_zpowers _
    · rw [show v i = 1 from if_neg h]
      exact Subgroup.one_mem _
  obtain ⟨a, ha⟩ := (hcrt v).mpr hv
  have other : ∃ j : Fin r, j ≠ k := by
    let z : Fin r := ⟨0, by omega⟩
    let o : Fin r := ⟨1, by omega⟩
    by_cases h : z = k
    · exact ⟨o, fun h' ↦ by have hn := congrArg Fin.val (h'.trans h.symm); contradiction⟩
    · exact ⟨z, h⟩
  obtain ⟨j, hj⟩ := other
  have hOut : a ∉ signedPowerPreimage n (mainExponent F f) := by
    intro h
    change a ^ mainExponent F f ∈ Subgroup.zpowers (-1 : (ZMod n)ˣ) at h
    rcases ANTLocal.Ch10.CRTSplitting.sign_of_mem_zpowers_neg_one h with he | he
    · have hx := congrFun ha k
      change factorProjection F k (a ^ mainExponent F f) = v k at hx
      rw [he, map_one, show v k = -1 from if_pos rfl] at hx
      exact component_neg_one_ne_one F k hx.symm
    · have hx := congrFun ha j
      change factorProjection F j (a ^ mainExponent F f) = v j at hx
      rw [he, show v j = 1 from if_neg hj] at hx
      have hneg : factorProjection F j (-1) = -1 := by
        apply Units.ext
        simp [factorProjection]
      exact component_neg_one_ne_one F j (hneg.symm.trans hx)
  refine ⟨hm.1, hm.2, ?_, ?_⟩
  · intro he
    apply hOut
    rw [he]
    trivial
  · intro b hb
    exact (ANTLocal.Ch10.CRTSplitting.splitting_witness n r f F hr hf hlambda b hb).2.2.2
end ANTLocal.Ch10.GeneralBadSubgroup
