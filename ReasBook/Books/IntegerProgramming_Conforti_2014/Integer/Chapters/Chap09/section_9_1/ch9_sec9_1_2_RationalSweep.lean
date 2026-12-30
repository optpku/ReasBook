/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RationalOrthogonal

/-! Check the two loops of the size-reduction proof of Theorem 9.6
against the data computed by the rational Gram–Schmidt formula. -/
namespace Conforti96.RationalSweep
open InnerProductSpace RationalOrthogonal
variable {n : ℕ} (B : RationalBasis n)

def shear (V : Change n) (j k : Fin n) :=
  V * Matrix.transvection k j (-round (coeff B V j k))

def column (U : Change n) (j : Fin n) : ℕ → Change n
  | 0 => U
  | m+1 =>
    let V := column U j m
    if h : m < j.val then shear B V j ⟨j.val - (m+1),by omega⟩ else V

def sweep (U : Change n) : ℕ → Change n
  | 0 => U
  | m+1 =>
    let V := sweep U m
    if h : m < n then column B V ⟨m,h⟩ m else V

theorem column_spec (U : Change n) (hu : IsUnit U.det) (j : Fin n)
    (m : ℕ) (hm : m ≤ j.val) :
    let V := column B U j m
    ∃ hv : IsUnit V.det,
      gramSchmidtBasis (B.basisAfterUnimodular U hu) =
        gramSchmidtBasis (B.basisAfterUnimodular V hv) ∧
      (∀ l, l ≠ j → B.basisAfterUnimodular V hv l = B.basisAfterUnimodular U hu l) ∧
      ∀ l, j.val - m ≤ l.val → l < j →
        |gram_schmidt_coefficient (B.basisAfterUnimodular V hv) j l| ≤ (1 : ℝ)/2 := by
  induction m with
  | zero =>
    refine ⟨hu,rfl,fun _ _ ↦ rfl,?_⟩
    intro l hl h
    omega
  | succ m ih =>
    let V := column B U j m
    obtain ⟨hv,he,ho,hb⟩ := ih (by omega)
    let k : Fin n := ⟨j.val-(m+1),by omega⟩
    have hk : k < j := Fin.mk_lt_mk.mpr (by omega)
    let q := round (coeff B V j k)
    rw [column]
    dsimp only
    rw [dif_pos (show m < j.val by omega)]
    refine ⟨RationalBasis.mulTransvection_isUnit_det V hv (ne_of_lt hk) (-q),
      he.trans (B.basisAfterUnimodular_mulTransvection_gramSchmidtBasis V hv hk q),?_,?_⟩
    · intro l hl
      refine Eq.trans ?_ (ho l hl)
      exact (B.basisAfterUnimodular_mulTransvection_apply V hv (ne_of_lt hk) (-q) l).trans
        (if_neg hl)
    · intro l hl hj
      change |gram_schmidt_coefficient (B.basisAfterUnimodular
        (V * Matrix.transvection k j (-q)) _) j l| ≤ _
      by_cases h : l = k
      · subst l
        rw [B.basisAfterUnimodular_mulTransvection_coefficient V hv hk q]
        unfold q
        rw [nearest B V hv]
        exact abs_sub_round _
      · have hkl : k < l := lt_of_le_of_ne (show k ≤ l from hl) (Ne.symm h)
        rw [B.basisAfterUnimodular_mulTransvection_coefficient_of_lt V hv hk hkl q]
        have : j.val-(m+1) < l.val := hkl
        exact hb l (by omega) hj

theorem sweep_spec (U : Change n) (hu : IsUnit U.det) (m : ℕ) (hm : m ≤ n) :
    let V := sweep B U m
    ∃ hv : IsUnit V.det,
      gramSchmidtBasis (B.basisAfterUnimodular U hu) =
        gramSchmidtBasis (B.basisAfterUnimodular V hv) ∧
      ∀ j : Fin n, j.val < m → ∀ k, k < j →
        |gram_schmidt_coefficient (B.basisAfterUnimodular V hv) j k| ≤ (1 : ℝ)/2 := by
  induction m with
  | zero => exact ⟨hu,rfl,fun j hj ↦ by omega⟩
  | succ m ih =>
    have h : m < n := hm
    let V := sweep B U m
    let j : Fin n := ⟨m,h⟩
    obtain ⟨hv,he,hb⟩ := ih h.le
    obtain ⟨hw,he',ho,hb'⟩ := column_spec B V hv j m le_rfl
    rw [sweep]
    dsimp only
    rw [dif_pos h]
    refine ⟨hw,he.trans he',?_⟩
    intro l hl k hkl
    by_cases e : l = j
    · subst l
      exact hb' k (by simp [j]) hkl
    · have hn : l.val ≠ m := fun e' ↦ e (Fin.ext e')
      have heq := GramSchmidtUpdate.coefficient_eq_of_apply_eq_of_gramSchmidtBasis_eq
        _ _ l k (ho l e) he'
      exact heq.symm ▸ hb l (by omega) k hkl

theorem complete (U : Change n) (hu : IsUnit U.det) :
    let V := sweep B U n
    ∃ hv : IsUnit V.det,
      gramSchmidtBasis (B.basisAfterUnimodular U hu) =
        gramSchmidtBasis (B.basisAfterUnimodular V hv) ∧
      basis_reduction_condition_i (B.basisAfterUnimodular V hv) := by
  obtain ⟨hv,he,hb⟩ := sweep_spec B U hu n le_rfl
  exact ⟨hv,he,fun j k h ↦ hb j j.isLt k h⟩

end Conforti96.RationalSweep
