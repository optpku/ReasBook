/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_MomentRun

/-! Across all levels count every rejected scan, with a bound in the
total serialized volume. This volume is not the original input length. -/
namespace FlatnessBits.MomentBatch
open AxisCost Polynomial
attribute [local irreducible] scan readLevel
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def volume (k : ℕ) := k + 1 + ∑ i ∈ Finset.range (k + 1), (words A b i).length

theorem charged {p : Polynomial ℕ} (hp : ∀ l, p.eval l = scan.fuel l)
    {j k : ℕ} {y : Bits} {t : ℕ} (h : History A b j k y t) :
    j ≤ k ∧ t + j * p.eval (volume A b k) ≤ (k + 1) * p.eval (volume A b k) := by
  have single {i k : ℕ} {z : Bits} {u : ℕ} (hi : i ≤ k)
      (hu : Trace scan (words A b i) z u) : u ≤ p.eval (volume A b k) := by
    obtain ⟨_,_,he,_,hb,_⟩ := level_spec A b i
    unfold readLevel at he
    have eq := (Prod.mk.inj (Option.some.inj (hu.1.symm.trans he))).2
    rw [eq]
    apply hb.trans
    rw [← hp]
    apply evalMono
    exact le_trans (Finset.single_le_sum (f := fun l => (words A b l).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))) (Nat.le_add_left _ _)
  induction h with
  | last hu _ =>
    refine ⟨le_rfl,?_⟩
    rw [Nat.add_mul,one_mul,add_comm]
    exact Nat.add_le_add_left (single le_rfl hu) _
  | next hu _ ih =>
    have hb := single (Nat.le_of_succ_le ih.1) hu
    have hc := ih.2
    simp only [Nat.add_mul,one_mul] at hc ⊢
    constructor <;> omega

theorem total : ∃ p : Polynomial ℕ, ∀ {r d : ℕ} (A : Matrix (Fin r) (Fin d) ℚ)
    (b : Fin r → ℚ) (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hc : IsCompact (rational_matrix_polyhedron A b)),
    let ans := solve A b hi hc
    FrameRounding.Valid A b ans.1 ∧ History A b 0 (level A b hi hc) ans.1 ans.2 ∧
      ans.2 ≤ p.eval (volume A b (level A b hi hc)) := by
  obtain ⟨p,hp⟩ := scan.polynomial
  refine ⟨X * p,?_⟩
  intro r d A b hi hc ans
  obtain ⟨h,hv⟩ := correct A b hi hc
  refine ⟨hv,h,?_⟩
  have hb := (charged A b hp h).2
  rw [zero_mul,add_zero] at hb
  rw [eval_mul,eval_X]
  exact hb.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))

end FlatnessBits.MomentBatch
