/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_MomentOpen

/-! Contract the real affine image before applying density, so all
nonconstant inequalities remain feasible under a small rational perturbation. -/
namespace FlatnessBits.Moment
open FlatnessSupport Filter Topology Columns
open scoped Matrix
variable {m n : ℕ} (R : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)

theorem contract (D : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (w : Fin m → ℝ)
    (hd : IsUnit D.det) (hu : ∀ i, euclideanNorm ((R * D) i) ≤ (b - R *ᵥ a) i)
    (hw : ∀ i, 0 ≤ w i) (hm : mass (b - R *ᵥ a) w = n)
    (hr : residue (R * D) (b - R *ᵥ a) w = 0) :
    ∃ p, window R b p ∧ strictRows R b p := by
  have he : window R b (D,a,w) := by
    simp only [window,abs_of_nonneg (hw _),hd,hm,hr]
    simp
  let f : ℝ → Data m n := fun t => (t • D,a,w)
  have hf : Continuous f := continuous_id.smul continuous_const |>.prodMk continuous_const
  have hh : ∀ᶠ t in 𝓝 (1 : ℝ), window R b (f t) :=
    hf.continuousAt ((open_window R b).mem_nhds (by simpa [f] using he))
  obtain ⟨t,⟨ht,hpos⟩,hlt⟩ := (((hh.and (Ioi_mem_nhds (zero_lt_one : (0:ℝ) < 1))).filter_mono
    (nhdsWithin_le_nhds (s := Set.Iio 1))).and eventually_mem_nhdsWithin).exists
  refine ⟨f t,ht,?_⟩
  intro i hi
  have hp : 0 < euclideanNorm ((R * D) i) := by
    apply lt_of_le_of_ne (euclideanNorm_nonneg _)
    intro hz
    have hh := euclideanNorm_eq_zero.mp hz.symm
    apply hi
    have eq : R * D * D⁻¹ = R := by rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv D hd,Matrix.mul_one]
    rw [← eq]
    funext j
    rw [Matrix.mul_apply]
    simp [hh]
  change euclideanNorm ((R * (t • D)) i) < (b - R *ᵥ a) i
  rw [Matrix.mul_smul,show (t • (R * D)) i = t • (R * D) i from rfl,
    euclideanNorm_smul,abs_of_pos hpos]
  exact (mul_lt_of_lt_one_left hp hlt).trans_le (hu i)

theorem rational_window (h : ∃ p, window R b p ∧ strictRows R b p) :
    ∃ (D : Shape n) (a : Fin n → ℚ) (w : Fin m → ℚ),
      let p : Data m n := (D.map (Rat.castHom ℝ),fun i => (a i : ℝ),fun i => (w i : ℝ))
      window R b p ∧ strictRows R b p := by
  have hd : DenseRange (fun D : Shape n => D.map (Rat.castHom ℝ)) := by
    simpa [Matrix.map_apply] using (DenseRange.piMap fun _ : Fin n =>
      DenseRange.piMap fun _ : Fin n => Rat.denseRange_cast)
  have hv (d : ℕ) : DenseRange (fun a : Fin d → ℚ => fun i => (a i : ℝ)) :=
    DenseRange.piMap (f := fun _ : Fin d => (Rat.cast : ℚ → ℝ)) (fun _ => Rat.denseRange_cast)
  obtain ⟨⟨D,a,w⟩,hp⟩ := (hd.prodMap ((hv n).prodMap (hv m))).exists_mem_open
    ((open_window R b).inter (open_rows R b)) h
  exact ⟨D,a,w,hp⟩

end FlatnessBits.Moment
