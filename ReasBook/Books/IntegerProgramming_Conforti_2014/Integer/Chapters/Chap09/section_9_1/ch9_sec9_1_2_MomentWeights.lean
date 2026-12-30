/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_MomentContact

/-! Push the finite John decomposition onto the given inequalities.
Several contacts may contribute to the same row. -/
namespace FlatnessBits.Moment
open FlatnessSupport
open scoped Matrix
variable {m n : ℕ} (U : Matrix (Fin m) (Fin n) ℝ) (s : Fin m → ℝ)

theorem weights (h : ∀ i, euclideanNorm (U i) ≤ s i)
    (L : Set (Fin n → ℝ)) (hL : ∀ x, x ∈ L ↔ U *ᵥ x ≤ s)
    (ht : n ≠ 0 → normalizedContactMomentTarget n ∈
      convexHull ℝ (contactMoment '' normalizedSupportingContacts L)) :
    ∃ w, (∀ i, 0 ≤ w i) ∧ mass s w = (n : ℝ) ∧ residue U s w = 0 := by
  classical
  by_cases hn : n = 0
  · subst n
    exact ⟨0,by simp [mass,residue]⟩
  obtain ⟨ι,hi,p,z,hp,hp1,hz,hm⟩ := mem_convexHull_iff_exists_fintype.mp (ht hn)
  letI : Fintype ι := hi
  choose u hu hzu using hz
  have he : ∑ i, p i • contactMoment (u i) = normalizedContactMomentTarget n := by
    simpa only [hzu] using hm
  choose r hr er using (fun i => contact_row U s h (u := u i) (hu i).1
    (fun x hx => (hu i).2 x ((hL x).mpr hx)))
  let c (i : ι) := (n : ℝ) * p i / (s (r i)) ^ 2
  let w (j : Fin m) := ∑ i, if r i = j then c i else 0
  have aggregate (f : Fin m → ℝ) :
      ∑ j, w j * f j = ∑ i, c i * f (r i) := by
    simp only [w,Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [ite_mul]
  have distribute (f : Fin m → ℝ) (g : ι → ℝ)
      (hf : ∀ i, f (r i) = (s (r i)) ^ 2 * g i) :
      ∑ j, w j * f j = (n : ℝ) * ∑ i, p i * g i := by
    rw [aggregate,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold c
    rw [hf,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero 2 (hr i).ne'),mul_assoc]
  have hfirst (j : Fin n) : first U s w j = 0 := by
    have eq : ∑ i, p i * u i j = 0 := by
      simpa [contactMoment,normalizedContactMomentTarget,Pi.smul_apply,smul_eq_mul] using
        congrArg (fun y : ContactMomentSpace n => (WithLp.ofLp y) (Sum.inl j)) he
    simp only [first,mul_assoc]
    rw [distribute (fun l => s l * U l j) (fun i => u i j) (by
      intro i; simp only [er,Pi.smul_apply,smul_eq_mul]; ring),eq,mul_zero]
  have hsecond (j k : Fin n) : second U w j k = (1 : Matrix (Fin n) (Fin n) ℝ) j k := by
    have eq : ∑ i, p i * (u i j * u i k) = if j = k then (n : ℝ)⁻¹ else 0 := by
      simpa [contactMoment,normalizedContactMomentTarget,Pi.smul_apply,smul_eq_mul] using
        congrArg (fun y : ContactMomentSpace n => (WithLp.ofLp y) (Sum.inr (j,k))) he
    simp only [second,mul_assoc]
    rw [distribute (fun l => U l j * U l k) (fun i => u i j * u i k) (by
      intro i; simp only [er,Pi.smul_apply,smul_eq_mul]; ring),eq,Matrix.one_apply]
    split_ifs
    · exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn)
    · simp
  refine ⟨w,?_,?_,by simp [residue,hfirst,hsecond]⟩
  · intro j
    apply Finset.sum_nonneg
    intro i _
    have := hp i
    unfold c
    split <;> positivity
  · rw [mass,distribute (fun j => s j ^ 2) (fun _ => 1) (by simp)]
    simp [hp1]

end FlatnessBits.Moment
