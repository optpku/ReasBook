/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap02.section_2_14.ch2_sec2_14_exercise_2_23.Intervals

namespace BrokenLine223.Knots
open Set
noncomputable section
variable {l u : ℝ} (D : Knots l u) (v : D.Ix → ℝ) {f g : ℝ → ℝ}

/-- Repeated abscissae describe one point precisely when all associated
ordinates agree. No strict monotonicity or positive interval length. -/
def Compatible := ∀ i j, D.t i = D.t j → v i = v j

def slope (i : D.Ix) := (v (D.next i)-v i) / (D.t (D.next i)-D.t i)
def intercept (i : D.Ix) := v i - D.slope v i * D.t i
def line (i : D.Ix) (x : ℝ) := D.slope v i * x + D.intercept v i

def Realizes (f : ℝ → ℝ) := ∀ i, EqOn f (D.line v i) (D.seg i)

lemma line_left (i : D.Ix) : D.line v i (D.t i) = v i := by
  unfold line intercept; ring

lemma line_right (hv : D.Compatible v) (i : D.Ix) :
    D.line v i (D.t (D.next i)) = v (D.next i) := by
  by_cases e : D.t (D.next i) = D.t i
  · rw [e,D.line_left,hv _ _ e]
  unfold line intercept slope
  have ne := sub_ne_zero.mpr e
  field_simp
  ring

lemma zero_width (i : D.Ix) (he : D.t (D.next i) = D.t i) :
    D.slope v i = 0 ∧ ∀ x, D.line v i x = v i := by
  simp [line,intercept,slope,he]

lemma sample (hf : D.Realizes v f) (i : D.Ix) : f (D.t i) = v i :=
  (hf i ⟨le_rfl,D.sorted (D.le_next i)⟩).trans (D.line_left v i)

lemma agree_lt (hv : D.Compatible v) {i j : D.Ix} (ij : i < j)
    {x : ℝ} (hi : x ∈ D.seg i) (hj : x ∈ D.seg j) :
    D.line v i x = D.line v j x := by
  have he := D.sorted (D.next_le ij)
  have hi' := le_antisymm hi.2 (he.trans hj.1)
  have hj' := le_antisymm (hi.2.trans he) hj.1
  exact (congrArg (D.line v i) hi').trans ((D.line_right v hv i).trans
    ((hv _ _ (hi'.symm.trans hj')).trans ((D.line_left v j).symm.trans
      (congrArg (D.line v j) hj'.symm))))

theorem agree (hv : D.Compatible v) {i j : D.Ix}
    {x : ℝ} (hi : x ∈ D.seg i) (hj : x ∈ D.seg j) :
    D.line v i x = D.line v j x := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact D.agree_lt v hv h hi hj
  · rfl
  · exact (D.agree_lt v hv h hj hi).symm

/-- Outside the supplied domain the value is immaterial for the model. -/
def interpolate (x : ℝ) : ℝ :=
  if hx : x ∈ Icc l u then D.line v (mem_iUnion.mp (D.cover hx)).choose x else 0

theorem realizes (hv : D.Compatible v) : D.Realizes v (D.interpolate v) := by
  intro i x hi
  have hx := D.sub i hi
  rw [interpolate,dif_pos hx]
  exact D.agree v hv (mem_iUnion.mp (D.cover hx)).choose_spec hi

theorem exists_iff : (∃ f, D.Realizes v f) ↔ D.Compatible v := by
  constructor
  · rintro ⟨f,hf⟩ i j eq
    rw [← D.sample v hf i,← D.sample v hf j,eq]
  · exact fun hv => ⟨_,D.realizes v hv⟩

theorem unique_on (hf : D.Realizes v f) (hg : D.Realizes v g) : EqOn f g (Icc l u) := by
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (D.cover hx)
  exact (hf i hi).trans (hg i hi).symm

def pieces (hf : D.Realizes v f) : PiecewiseLinearOnInterval l u f :=
  ⟨D.k+1,D.t,fun i => D.t (D.next i),D.slope v,D.intercept v,
    fun i => D.sorted (D.le_next i),D.cover,fun i _ hx => hf i hx⟩

theorem continuous_interpolation (hv : D.Compatible v) : ContinuousOn (D.interpolate v) (Icc l u) :=
  continuous (D.pieces v (D.realizes v hv))

/-- A given continuous function affine between knots equals the linear
interpolant of its own values, including on repeated knots. -/
theorem realizes_samples (hf : D.Interiors f) (hc : ContinuousOn f (Icc l u)) :
    D.Realizes (f ∘ D.t) f := by
  intro i x hx
  obtain ⟨a,b,eq⟩ := D.closed_piece hf hc i
  have le := D.sorted (D.le_next i)
  have el := eq (show D.t i ∈ D.seg i from ⟨le_rfl,le⟩)
  have er := eq (show D.t (D.next i) ∈ D.seg i from ⟨le,le_rfl⟩)
  rcases le.eq_or_lt with e | lt
  · have h := le_antisymm hx.1 (hx.2.trans e.ge)
    rw [← h,D.line_left]; rfl
  have hs : D.slope (f ∘ D.t) i = a := by
    simp only [slope,Function.comp_apply,el,er]
    apply (div_eq_iff (sub_ne_zero.mpr lt.ne')).mpr
    ring
  rw [eq hx,line,intercept,hs,Function.comp_apply,el]
  ring

end
end BrokenLine223.Knots
