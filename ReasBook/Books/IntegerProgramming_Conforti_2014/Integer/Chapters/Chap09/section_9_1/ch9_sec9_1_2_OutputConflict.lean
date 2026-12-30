/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_OutputExact

/-! Compare the first mandatory return on pp. 354–355 with the original
terminal condition. No assumption on subsequent iterations or their cost. -/
namespace FlatnessBits.PrintedOutput
open Conforti96 RationalOrthogonal Binary Stream
open scoped Matrix

/-- Necessary first-return rule in dimension two. There is one ordered
pair in Step 1. Any closest integer is allowed, including either tie.
The rule makes no demand when the test calls for a swap. -/
def HonorsFirstStop (out : RationalBasis 2 → RationalBasis 2 → Prop) : Prop :=
  ∀ B, ∃ z : ℤ,
    (∀ k : ℤ, |gram_schmidt_coefficient B.basis 1 0 - (z : ℝ)| ≤
      |gram_schmidt_coefficient B.basis 1 0 - (k : ℝ)|) ∧
    ∀ D : RationalBasis 2, D.basis 0 = B.basis 0 →
      D.basis 1 = B.basis 1 - (z : ℝ) • B.basis 0 → Stable D.basis → out B D

theorem forced {out : RationalBasis 2 → RationalBasis 2 → Prop} (h : HonorsFirstStop out)
    (B : RationalBasis 2) (hz : coeff B 1 1 0 = 0) (hs : Stable B.basis) : out B B := by
  obtain ⟨z, hmin, hstop⟩ := h B
  have he := coeff_real B 1 (by simp) 1 0
  rw [ConditionGap.unit_change, hz, Rat.cast_zero] at he
  have hn := hmin 0
  rw [← he, Int.cast_zero, sub_zero, abs_zero, abs_nonpos_iff, sub_eq_zero] at hn
  exact hstop B rfl (by rw [← hn, zero_smul, sub_zero]) hs

theorem forced_family {out : RationalBasis 2 → RationalBasis 2 → Prop} (h : HonorsFirstStop out)
    (x y : ℚ) (hx : x ≠ 0) (hy : y ≠ 0) (ht : 3 * x ^ 2 ≤ 4 * y ^ 2) (hg : y ^ 2 < x ^ 2) :
    let B := ConditionGap.diagonal x y hx hy
    out B B ∧ ¬ LegacyReduction.conditionII B.basis := by
  intro B
  obtain ⟨_, hp, hn, _⟩ := ConditionGap.family x y hx hy ht hg
  exact ⟨forced h B (ConditionGap.values x y hx hy).2.2 hp.stable,
    fun hii => hn ⟨hp.condition_i, hii⟩⟩

/-- The terminal basis alone is incompatible. Arbitrary intermediate bases,
termination indices and choices in the swapping step do not affect this. -/
theorem original_conflict (A : LegacyReduction.Algorithm 2) :
    ¬ HonorsFirstStop (fun B D => A.basisAt B (A.terminationIndex B) = D.basis) := by
  intro h
  obtain ⟨he, hn⟩ := forced_family h 10 9 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact hn (he ▸ A.strict_terminal _)

def EmitsBasis (p : Program) (B D : RationalBasis 2) : Prop :=
  ∃ l t : ℕ, IndexedCode.evalCode p (data B.basisMatrix) l = some (data D.basisMatrix, t)

theorem unique_answer {p : Program} {B D E : RationalBasis 2}
    (hd : EmitsBasis p B D) (he : EmitsBasis p B E) : D = E := by
  obtain ⟨l, t, h⟩ := hd
  obtain ⟨k, u, e⟩ := he
  rw [IndexedCode.exact_run] at h e
  rw [ChapterNineCost.single h k] at e
  split at e
  · have hm := (Prod.mk.inj (Option.some.inj e)).1
    exact (basis_prefix (B := D) (D := E) (s := []) (t := []) (by simpa using hm)).1
  · contradiction

/-- Even allowing separate fuel limits for the two interpretations, no
single program can realize both specifications on the given encoding. -/
theorem program_conflict :
    ¬ ∃ (p : Program) (A : LegacyReduction.Algorithm 2),
      HonorsFirstStop (EmitsBasis p) ∧
      ∀ B, ∃ D, EmitsBasis p B D ∧ A.basisAt B (A.terminationIndex B) = D.basis := by
  rintro ⟨p, A, h, ha⟩
  apply original_conflict A
  intro B
  obtain ⟨z, hm, hs⟩ := h B
  refine ⟨z,hm,?_⟩
  intro D h0 h1 hd
  obtain ⟨E, he, eq⟩ := ha B
  rwa [unique_answer (hs D h0 h1 hd) he]

end FlatnessBits.PrintedOutput
