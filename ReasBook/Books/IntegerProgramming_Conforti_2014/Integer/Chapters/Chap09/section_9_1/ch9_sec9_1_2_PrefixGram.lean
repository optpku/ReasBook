/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ScanUniform

/-! A certificate for the size of each Gram–Schmidt vector. A linearly
independent subfamily of the prefix is used solely in this proof. The
executed table still uses every preceding vector, including zeros. -/
namespace FlatnessBits.PrefixGram
open Conforti96.RationalOrthogonal InnerProductSpace Submodule
open scoped Matrix RealInnerProductSpace
variable {n k : ℕ}

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
def system (v : Fin k → Vec n) : Matrix (Fin k) (Fin k) ℚ :=
  Matrix.of fun i j ↦ v i ⬝ᵥ v j

def rhs (v : Fin k → Vec n) (x : Vec n) := fun i ↦ v i ⬝ᵥ x

def remainder (v : Fin k → Vec n) (x : Vec n) (a : Fin k → ℚ) :=
  x - ∑ i, a i • v i

theorem unit (v : Fin k → Vec n) (h : LinearIndependent ℝ (fun i ↦ embed (v i))) :
    IsUnit (system v).det := by
  have hg : (system v).map (fun q ↦ (q : ℝ)) = Matrix.gram ℝ (fun i ↦ embed (v i)) := by
    ext i j
    exact dotted _ _
  have hu := Matrix.det_gram_ne_zero_iff_linearIndependent.mpr h
  rw [← hg, ← Rat.cast_det] at hu
  exact isUnit_iff_ne_zero.mpr (fun he ↦ hu (by rw [he, Rat.cast_zero]))

theorem orthogonal (v : Fin k → Vec n) (x : Vec n) (a : Fin k → ℚ)
    (h : system v *ᵥ a = rhs v x) (i : Fin k) :
    ⟪embed (remainder v x a), embed (v i)⟫_ℝ = 0 := by
  rw [real_inner_comm, ← dotted, remainder, dotProduct_sub, dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul]
  have e : ∑ j, (v i ⬝ᵥ v j) * a j = v i ⬝ᵥ x := congrFun h i
  simp_rw [mul_comm (a _)]
  rw [e, sub_self, Rat.cast_zero]

theorem choose_prefix (f : Fin n → E n) (j : Fin n) :
    ∃ (k : ℕ) (r : Fin k → Fin n), k ≤ n ∧ (∀ i, r i < j) ∧
      span ℝ (Set.range (f ∘ r)) = span ℝ (f '' Set.Iio j) ∧
      LinearIndependent ℝ (f ∘ r) := by
  classical
  obtain ⟨ι, a, ha, hs, hl⟩ := exists_linearIndependent' ℝ ((Set.Iio j).restrict f)
  let b : ι → Fin n := fun i ↦ (a i).val
  have hb : Function.Injective b := Subtype.val_injective.comp ha
  letI := Fintype.ofInjective b hb
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, b ∘ e, by simpa using Fintype.card_le_of_injective b hb,
    fun i ↦ (a (e i)).property, ?_, hl.comp e e.injective⟩
  change span ℝ (Set.range (((Set.Iio j).restrict f ∘ a) ∘ e)) = _
  rw [Set.range_comp, e.surjective.range_eq, Set.image_univ, hs, Set.range_restrict]

theorem unique (f : Fin n → E n) (j : Fin n) (r : Fin k → Fin n)
    (hr : ∀ i, r i < j) (hs : span ℝ (Set.range (f ∘ r)) = span ℝ (f '' Set.Iio j))
    (z : E n) (hz : f j - z ∈ span ℝ (Set.range (f ∘ r)))
    (ho : ∀ i, ⟪z, f (r i)⟫_ℝ = 0) : z = gramSchmidt ℝ f j := by
  have hm : f j - gramSchmidt ℝ f j ∈ span ℝ (Set.range (f ∘ r)) := by
    rw [hs, ← span_gramSchmidt_Iio, gramSchmidt_def'' ℝ f j, add_sub_cancel_left]
    exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ <|
      subset_span ⟨i,Finset.mem_Iio.mp hi,rfl⟩
  let d := z - gramSchmidt ℝ f j
  have hd : d ∈ span ℝ (Set.range (f ∘ r)) := by
    simpa only [sub_sub_sub_cancel_left] using Submodule.sub_mem _ hm hz
  have hh : ∀ y ∈ span ℝ (Set.range (f ∘ r)), ⟪d,y⟫_ℝ = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i,rfl⟩ := hw
      rw [Function.comp_apply, show d = z - gramSchmidt ℝ f j from rfl, inner_sub_left, ho,
        gramSchmidt_inv_triangular ℝ f (hr i), sub_zero]
    | zero => exact inner_zero_right _
    | add u v _ _ hu hv => rw [inner_add_right, hu, hv, zero_add]
    | smul a u _ hu => rw [real_inner_smul_right, hu, mul_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hh _ hd))

theorem coordinates (T : Table n) (j : Fin n) (l : ℕ) (hj : j.val < l) :
    ∃ (k : ℕ) (r : Fin k → Fin n), k ≤ n ∧ IsUnit (system (T ∘ r)).det ∧
      table T l j = remainder (T ∘ r) (T j)
        (VertexTest.candidate (system (T ∘ r)) (rhs (T ∘ r) (T j)) id) := by
  let f : Fin n → E n := fun i ↦ embed (T i)
  obtain ⟨k,r,hk,hr,hs,hl⟩ := choose_prefix f j
  let v := T ∘ r
  have hu := unit v hl
  refine ⟨k,r,hk,hu,?_⟩
  let a := VertexTest.candidate (system v) (rhs v (T j)) id
  have ha : system v *ᵥ a = rhs v (T j) := by
    unfold a VertexTest.candidate
    rw [Matrix.submatrix_id_id, Checked.inverse_q _ hu, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
    rfl
  have hm : f j - embed (remainder v (T j) a) ∈ span ℝ (Set.range (f ∘ r)) := by
    rw [remainder, map_sub, map_sum, show f j = embed (T j) from rfl, sub_sub_cancel]
    exact Submodule.sum_mem _ fun i _ ↦ by
      rw [scaled]
      exact Submodule.smul_mem _ _ (subset_span ⟨i,rfl⟩)
  have he := (realizes T l j hj).trans
    (unique f j r hr hs _ hm (orthogonal _ _ _ ha)).symm
  funext i
  exact Rat.cast_injective (α := ℝ) (congrArg (fun z : E n ↦ z i) he)

end FlatnessBits.PrefixGram
