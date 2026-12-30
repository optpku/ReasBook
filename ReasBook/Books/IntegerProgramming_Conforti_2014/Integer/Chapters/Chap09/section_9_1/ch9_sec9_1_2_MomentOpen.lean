/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_MomentBody

/-! Strict moment bounds define an open neighborhood, including zero
weights by taking absolute values before the test. -/
namespace FlatnessBits.Moment
open FlatnessSupport Filter Topology
open scoped Matrix
variable {m n : ℕ} (R : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)

abbrev Data (m n : ℕ) := Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) × (Fin m → ℝ)

def window (p : Data m n) :=
  let w := fun i => |p.2.2 i|
  let s := b - R *ᵥ p.2.1
  IsUnit p.1.det ∧ residue (R * p.1) s w < 1 ∧
    mass s w + (n + 1 : ℝ) * residue (R * p.1) s w < n + 1

def strictRows (p : Data m n) :=
  ∀ i, R i ≠ 0 → euclideanNorm ((R * p.1) i) < (b - R *ᵥ p.2.1) i

theorem open_window : IsOpen {p | window R b p} := by
  let e (p : Data m n) := residue (R * p.1) (b - R *ᵥ p.2.1) (fun i => |p.2.2 i|)
  let f (p : Data m n) := mass (b - R *ᵥ p.2.1) (fun i => |p.2.2 i|)
  have hc : Continuous e := by
    simp only [e,residue,first,second,Matrix.mul_apply,Matrix.mulVec,dotProduct,Pi.sub_apply]
    fun_prop
  have hf : Continuous f := by
    simp only [f,mass,Matrix.mulVec,dotProduct,Pi.sub_apply]
    fun_prop
  have hd : IsOpen {p : Data m n | IsUnit p.1.det} := by
    have ho : IsOpen {x : ℝ | x ≠ 0} := isClosed_singleton.isOpen_compl
    simpa [isUnit_iff_ne_zero] using
      (continuous_fst.matrix_det : Continuous (fun p : Data m n => p.1.det)).isOpen_preimage _ ho
  exact hd.inter ((isOpen_lt hc continuous_const).inter
    (isOpen_lt (hf.add (continuous_const.mul hc)) continuous_const))

theorem open_one (i : Fin m) :
    IsOpen {p : Data m n | R i ≠ 0 → euclideanNorm ((R * p.1) i) < (b - R *ᵥ p.2.1) i} := by
  by_cases hi : R i = 0
  · simp [hi]
  simp only [show (R i ≠ 0) = True from eq_true hi,true_implies]
  have hc : Continuous (fun q : Data m n => (R * q.1) i) := by
    apply continuous_pi
    intro j
    simp only [Matrix.mul_apply]
    fun_prop
  have hf : Continuous (fun q : Data m n => (b - R *ᵥ q.2.1) i) := by
    simp only [Pi.sub_apply,Matrix.mulVec,dotProduct]
    fun_prop
  exact isOpen_lt (continuous_euclideanNorm.comp hc) hf

theorem open_rows : IsOpen {p | strictRows R b p} := by
  unfold strictRows
  rw [Set.setOf_forall]
  exact isOpen_iInter_of_finite (open_one R b)

end FlatnessBits.Moment
