/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CentralDirection

namespace FlatnessBits.Central
open scoped Matrix
variable {ι : Type} [Fintype ι]

variable [DecidableEq ι]
noncomputable def volume (S : State ι) := |(realMat S.1).det|
def covers (S : State ι) := Holds (realMat S.1) (col S.2)

theorem direction (S : State ι) (d : ι → ℚ) (hv : 0 < volume S) (hd : d ≠ 0) :
    col (d ᵥ* S.1) ≠ 0 := by
  rw [row]
  intro h
  have hu := isUnit_iff_ne_zero.mpr (abs_pos.mp hv)
  have he := congrArg (fun w => w ᵥ* (realMat S.1)⁻¹) h
  change (col d ᵥ* realMat S.1) ᵥ* (realMat S.1)⁻¹ = (0 : ι → ℝ) ᵥ* (realMat S.1)⁻¹ at he
  rw [Matrix.vecMul_vecMul,Matrix.mul_nonsing_inv _ hu,Matrix.vecMul_one,Matrix.zero_vecMul] at he
  exact hd (by ext i; simpa [col] using congrFun he i)

theorem advance_volume (S : State ι) (d : ι → ℚ) (hv : 0 < volume S) (hd : d ≠ 0) :
    0 < volume (advance S d) ∧ volume (advance S d) ≤
      volume S * (1 - (rate (Fintype.card ι) : ℝ) / 8) := by
  have h := direction S d hv hd
  obtain ⟨hp,hb⟩ := cut_volume _ (normalized _ h)
  have e : volume (advance S d) =
      volume S * (cut (rate (Fintype.card ι)) (unit (d ᵥ* S.1))).det := by
    simp only [volume,advance,prod,shape,Matrix.det_mul,abs_mul,abs_of_pos hp]
  rw [e]
  exact ⟨mul_pos hv hp,mul_le_mul_of_nonneg_left hb hv.le⟩

theorem advance_keeps (S : State ι) (d : ι → ℚ) (hv : 0 < volume S) (hd : d ≠ 0)
    (x : ι → ℝ) (hx : covers S x) (hc : col d ⬝ᵥ (x - col S.2) ≤ 0) :
    covers (advance S d) x := by
  have h := direction S d hv hd
  obtain ⟨hs,ht,_⟩ := rate_bounds (Fintype.card ι)
  obtain ⟨hl,hh⟩ := tolerance _ h
  intro v
  simp only [advance,prod,shape,center _ _ _ h]
  have hu := preserve hx hc (pos h) (z := unit (d ᵥ* S.1)) (by rw [← row]; rfl)
    (normalized _ h) hs ht hl hh v
  by_cases hn : 0 ≤ v ⬝ᵥ (x - (col S.2 - offset (d ᵥ* S.1) •
      (realMat S.1 *ᵥ unit (d ᵥ* S.1))))
  · exact le_trans (le_mul_of_one_le_left hn (by nlinarith)) hu
  · exact (le_of_not_ge hn).trans (nn _)

end FlatnessBits.Central
