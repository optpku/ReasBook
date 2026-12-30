/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import Mathlib
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap04.section_4_1.ch4_sec4_1_theorem_4_1.Polyhedron

/-! Active rows for the finite vertex test in Section 9.1.2. -/

namespace FlatnessBits.ActiveRows

open Filter Topology
open scoped Matrix
variable {m n : ℕ}

/-- A direction annihilated by every active row allows sufficiently small
perturbations of either sign. At an extreme point it must vanish. -/
private theorem no_direction (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {x : Fin n → ℝ} (hx : x ∈ Set.extremePoints ℝ (polyhedron_le_set A b))
    (v : Fin n → ℝ) (hv : ∀ i, (A *ᵥ x) i = b i → (A *ᵥ v) i = 0) :
    v = 0 := by
  have he : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ polyhedron_le_set A b := by
    change ∀ᶠ t : ℝ in 𝓝 0, ∀ i, (A *ᵥ (x + t • v)) i ≤ b i
    rw [eventually_all]
    intro i
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hi : (A *ᵥ x) i = b i
    · simp [hv i hi, hi]
    · have hc : ContinuousAt (fun t : ℝ ↦ (A *ᵥ x) i + t * (A *ᵥ v) i) 0 := by
        fun_prop
      have hlt := lt_of_le_of_ne (hx.1 i) hi
      exact (hc.eventually_lt (continuousAt_const (y := b i))
        (by simpa using hlt)).mono fun _ ht ↦ ht.le
  have hm : ∀ᶠ t : ℝ in 𝓝 0, x + (-t) • v ∈ polyhedron_le_set A b :=
    (show Tendsto (fun t : ℝ ↦ -t) (𝓝 0) (𝓝 0) by
      simpa using (show Tendsto (fun t : ℝ ↦ -t) (𝓝 0) (𝓝 (-0)) from continuousAt_id.neg)).eventually he
  obtain ⟨t, ⟨hp, hn⟩, ht⟩ :=
    (((he.and hm).filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))).and
      eventually_mem_nhdsWithin).exists
  have ht' : t ≠ 0 := ht
  have hminus : x - t • v ∈ polyhedron_le_set A b := by simpa [sub_eq_add_neg] using hn
  by_contra hne
  have hne' := smul_ne_zero ht' hne
  have hl : x - t • v ≠ x := fun h ↦ hne' (sub_eq_self.mp h)
  have hr : x + t • v ≠ x := fun h ↦ hne' (add_eq_left.mp h)
  exact hl ((mem_extremePoints_iff_left.mp hx).2 _ hminus _ hp
    (mem_openSegment_of_ne_left_right hl hr (mem_segment_sub_add (𝕜 := ℝ) x (t • v))))

/-- Every extreme point satisfies a nonsingular square subsystem of tight
inequalities, including when the polyhedron is lower-dimensional. -/
theorem select (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) {x : Fin n → ℝ}
    (hx : x ∈ Set.extremePoints ℝ (rational_matrix_polyhedron A b)) :
    ∃ r : Fin n → Fin m, IsUnit (A.submatrix r id).det ∧
      (A.submatrix r id).map (Rat.castHom ℝ) *ᵥ x = fun i ↦ (b (r i) : ℝ) := by
  let B := A.map (Rat.castHom ℝ)
  let S := Set.range (fun i : {i // (B *ᵥ x) i = (b i : ℝ)} ↦ B i.1)
  have hspan : Submodule.span ℝ S = ⊤ := by
    by_contra h
    obtain ⟨φ, hφ, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
    let v := (dotProductEquiv ℝ (Fin n)).symm φ
    have hv : (dotProductEquiv ℝ (Fin n)) v = φ := by simp [v]
    have hz : v = 0 := by
      apply no_direction B (fun i ↦ (b i : ℝ)) hx
      intro i hi
      have hφi : φ (B i) = 0 := hker (Submodule.subset_span (show B i ∈ S from ⟨⟨i,hi⟩, rfl⟩))
      change B i ⬝ᵥ v = 0
      rw [dotProduct_comm]
      change (dotProductEquiv ℝ (Fin n)) v (B i) = 0
      rw [hv, hφi]
    exact hφ (by rw [← hv, hz, map_zero])
  have hdim : Module.finrank ℝ ↥(Submodule.span ℝ S) = n := by
    rw [hspan]
    simp
  obtain ⟨g, hg, _, hlin⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ S
  let e := (Fin.castOrderIso hdim).toEquiv.symm
  choose u hu using fun i : Fin n ↦ hg (e i)
  let r : Fin n → Fin m := fun i ↦ (u i).1
  refine ⟨r, ?_, funext fun i ↦ (u i).2⟩
  let D := A.submatrix r id
  have hrow : (D.map (Rat.castHom ℝ)).row = g ∘ e := funext hu
  have hunit : IsUnit (D.map (Rat.castHom ℝ)) :=
    Matrix.linearIndependent_rows_iff_isUnit.mp (by rw [hrow]; exact (linearIndependent_equiv e).2 hlin)
  have hd := ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
  apply isUnit_iff_ne_zero.mpr
  intro hzero
  apply hd
  change D.det = 0 at hzero
  exact (RingHom.map_det (Rat.castHom ℝ) D).symm.trans (by rw [hzero, map_zero])

end FlatnessBits.ActiveRows
