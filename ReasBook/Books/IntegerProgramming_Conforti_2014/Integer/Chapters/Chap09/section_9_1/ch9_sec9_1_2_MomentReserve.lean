/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_MomentTotal

/-! Explicit contraction margin at the real John data for 9.7(2).
This only controls the moments prior to rational approximation. -/
namespace FlatnessBits.Moment
open FlatnessSupport
open scoped Matrix
variable {m n : ℕ} (U : Matrix (Fin m) (Fin n) ℝ) (s w : Fin m → ℝ)

theorem scaled_residue (he : residue U s w = 0) (r : ℝ) :
    residue (r • U) s w = n * |1 - r ^ 2| := by
  have hp : (∑ j, |first U s w j|) = 0 :=
    le_antisymm (le_trans (le_add_of_nonneg_right (by positivity)) he.le) (by positivity)
  have hq := he
  rw [residue,hp,zero_add] at hq
  have hf (j : Fin n) : first U s w j = 0 :=
    abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp hp j
      (Finset.mem_univ _))
  have hg (j k : Fin n) : second U w j k = (1 : Matrix (Fin n) (Fin n) ℝ) j k := by
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).mp hq j
      (Finset.mem_univ _)
    have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp hj k
      (Finset.mem_univ _)
    exact (sub_eq_zero.mp (abs_eq_zero.mp hk)).symm
  have fr (j : Fin n) : first (r • U) s w j = 0 := by
    calc
      _ = r * first U s w j := by
        simp only [first,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [hf,mul_zero]
  have gr (j k : Fin n) : second (r • U) w j k = r ^ 2 * second U w j k := by
    simp only [second,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have diag (j k : Fin n) :
      |(1 : Matrix (Fin n) (Fin n) ℝ) j k - second (r • U) w j k| =
        if j = k then |1 - r ^ 2| else 0 := by
    by_cases h : j = k <;> simp [gr,hg,Matrix.one_apply,h]
  simp [residue,fr,diag]

theorem contraction_margin (he : residue U s w = 0)
    (hm : mass s w = n) :
    let δ := 1 / (4 * (n + 1 : ℝ) ^ 2)
    0 < δ ∧ δ ≤ 1/4 ∧ residue ((1 - δ) • U) s w < 1 / (2 * (n + 1 : ℝ)) ∧
      mass s w + (n + 1 : ℝ) * residue ((1 - δ) • U) s w < n + (1:ℝ)/2 := by
  intro δ
  have hn : (0 : ℝ) ≤ n := by positivity
  have hd : 0 < δ := by unfold δ; positivity
  have hs : δ ≤ 1/4 := (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)
  have hb : residue ((1 - δ) • U) s w < 1 / (2 * (n + 1 : ℝ)) := by
    rw [scaled_residue U s w he,abs_of_nonneg (by nlinarith)]
    calc
      _ ≤ (n : ℝ) * (2 * δ) := mul_le_mul_of_nonneg_left (by nlinarith) hn
      _ < ((n : ℝ) + 1) * (2 * δ) := by linarith
      _ = _ := by unfold δ; field_simp; norm_num
  refine ⟨hd,hs,hb,?_⟩
  rw [hm]
  have := (lt_div_iff₀ (by positivity)).mp hb
  linarith

end FlatnessBits.Moment
