/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceProbabilityImports
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Factorial.BigOperators
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace AntStatements.Ch8
attribute [local instance] Classical.propDecidable

/-- Under the balls-and-bins setup the collision lower bound uses full mutual independence. -/
theorem mutually_independent_collision_lower_bound {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m n : ℕ) [NeZero m]
    (X : Fin n → Ω → Fin m)
    (huniform : ∀ i t, μ.real {ω | X i ω = t} = 1 / m)
    (hind : iIndepFun X μ) :
    1 - Real.exp (-((n : ℝ) * (n - 1) / (2 * m))) ≤
      μ.real {ω | ¬ Function.Injective (fun i => X i ω)} := by
        classical
        let I : Set Ω := {w | Function.Injective (fun i => X i w)}
        let A (f : Fin n ↪ Fin m) : Set Ω := {w | ∀ i, X i w = f i}
        have hI : I = ⋃ f, A f := by
          ext w
          constructor
          · intro hw
            exact Set.mem_iUnion.mpr ⟨⟨fun i => X i w, hw⟩, fun i => rfl⟩
          · intro hw
            obtain ⟨f, hf⟩ := Set.mem_iUnion.mp hw
            change ∀ i, X i w = f i at hf
            intro i j hij
            apply f.injective
            rw [← hf i, ← hf j]
            exact hij
        have hmass (f : Fin n ↪ Fin m) : μ.real (A f) = ((m : ℝ)⁻¹) ^ n := by
          have h := hind.measure_inter_preimage_eq_mul Finset.univ
            (sets := fun i => {f i}) (fun i _ => measurableSet_singleton (f i))
          have he : (⋂ i ∈ (Finset.univ : Finset (Fin n)), X i ⁻¹' {f i}) = A f := by
            ext w
            simp [A]
          rw [he] at h
          rw [measureReal_def, h, ENNReal.toReal_prod]
          simp only [Set.preimage, Set.mem_singleton_iff, ← measureReal_def, huniform, one_div,
            Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hb : μ.real I ≤ Real.exp (-((n : ℝ) * (n - 1) / (2 * m))) := by
          by_cases hnm : n ≤ m
          · have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
            calc
              μ.real I ≤ ∑ f, μ.real (A f) := hI.symm ▸ measureReal_iUnion_fintype_le A
              _ = ∏ i ∈ Finset.range n, ((m - i : ℕ) : ℝ) * (m : ℝ)⁻¹ := by
                simp only [hmass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_embedding_eq,
                  Fintype.card_fin, Nat.descFactorial_eq_prod_range, Nat.cast_prod, Finset.prod_mul_distrib,
                  Finset.prod_const, Finset.card_range]
              _ ≤ ∏ i ∈ Finset.range n, Real.exp (-(i : ℝ) / m) := by
                apply Finset.prod_le_prod
                · intro i hi
                  positivity
                · intro i hi
                  have him : i ≤ m := (Finset.mem_range.mp hi).le.trans hnm
                  rw [Nat.cast_sub him]
                  have he : ((m : ℝ) - i) * (m : ℝ)⁻¹ = -(i : ℝ) / m + 1 := by
                    field_simp [hm.ne']
                    ring
                  rw [he]
                  exact Real.add_one_le_exp _
              _ = _ := by
                rw [← Real.exp_sum]
                apply congrArg Real.exp
                have hrewrite : (∑ i ∈ Finset.range n, -(i : ℝ) / m) = -(∑ i ∈ Finset.range n, (i : ℝ)) / m := by
                  calc
                    _ = (∑ i ∈ Finset.range n, -(i : ℝ)) / m := (Finset.sum_div _ _ _).symm
                    _ = _ := by rw [Finset.sum_neg_distrib]
                rw [hrewrite]
                have hsum : (∑ i ∈ Finset.range n, (i : ℝ)) * 2 = (n : ℝ) * (n - 1) := by
                  by_cases hn : n = 0
                  · simp [hn]
                  have hn' : 1 ≤ n := by omega
                  have h := congrArg (fun k : ℕ => (k : ℝ)) (Finset.sum_range_id_mul_two n)
                  simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat, Nat.cast_sub hn', Nat.cast_one] using h
                field_simp [hm.ne']
                nlinarith
          · have he : I = ∅ := by
              ext w
              change Function.Injective (fun i => X i w) ↔ False
              constructor
              · intro h
                have hh := Fintype.card_le_of_injective _ h
                simp only [Fintype.card_fin] at hh
                exact hnm hh
              · exact False.elim
            rw [he, measureReal_empty]
            exact (Real.exp_pos _).le
        change _ ≤ μ.real Iᶜ
        rw [measureReal_compl (Set.toFinite I).measurableSet, probReal_univ]
        exact sub_le_sub_left hb 1

end AntStatements.Ch8
