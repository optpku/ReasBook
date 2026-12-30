/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_1_theorem_9_6.Printed

/-! The rational arithmetic of the Gram–Schmidt formula in §9.1.
The projection uses the original column, including during the sum. -/
namespace Conforti96.RationalOrthogonal
open InnerProductSpace
open scoped Matrix RealInnerProductSpace
variable {n : ℕ}
abbrev Vec (d : ℕ) := Fin d → ℚ
abbrev Table (d : ℕ) := Fin d → Vec d

def ratio (x y : Vec n) := (x ⬝ᵥ y) / (y ⬝ᵥ y)

def residual (x : Vec n) (T : Table n) (j : Fin n) :=
  x - ∑ i ∈ Finset.Iio j, ratio x (T i) • T i

def table (X : Table n) : ℕ → Table n
  | 0 => 0
  | m+1 =>
    let T := table X m
    if h : m < n then
      let j : Fin n := ⟨m,h⟩
      Function.update T j (residual (X j) T j)
    else T

noncomputable def embed : Vec n →+ EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 (fun i ↦ (x i : ℝ))
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

theorem scaled (q : ℚ) (x : Vec n) : embed (q • x) = (q : ℝ) • embed x := by
  ext
  simp [embed]

theorem dotted (x y : Vec n) : ((x ⬝ᵥ y : ℚ) : ℝ) = ⟪embed x,embed y⟫_ℝ := by
  simp [dotProduct, PiLp.inner_apply, embed, mul_comm]

theorem squared (x : Vec n) : ((x ⬝ᵥ x : ℚ) : ℝ) = ‖embed x‖ ^ 2 := by
  rw [dotted, real_inner_self_eq_norm_sq]

theorem projected (x y : Vec n) :
    (ratio x y : ℝ) = ⟪embed x,embed y⟫_ℝ / ‖embed y‖ ^ 2 := by
  rw [ratio, Rat.cast_div, dotted, squared]

theorem realizes (X : Table n) (m : ℕ) (j : Fin n) (hj : j.val < m) :
    embed (table X m j) = gramSchmidt ℝ (fun i ↦ embed (X i)) j := by
  induction m generalizing j with
  | zero => omega
  | succ m ih =>
    rw [table]
    dsimp only
    split
    · rename_i hm
      by_cases e : j = (⟨m,hm⟩ : Fin n)
      · subst j
        rw [Function.update_self, residual, map_sub, map_sum, sub_eq_iff_eq_add]
        refine Eq.trans (gramSchmidt_def'' ℝ (fun i ↦ embed (X i)) ⟨m,hm⟩) ?_
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        have h : i < (⟨m,hm⟩ : Fin n) := Finset.mem_Iio.mp hi
        rw [scaled, projected, ih i h, real_inner_comm]
        rfl
      · rw [Function.update_of_ne e]
        have ne : j.val ≠ m := fun h ↦ e (Fin.ext h)
        apply ih
        omega
    · apply ih
      omega

def columns (B : RationalBasis n) (U : Change n) : Table n :=
  fun j ↦ (B.basisMatrix * U.map (Int.castRingHom ℚ)).col j

def orth (B : RationalBasis n) (U : Change n) := table (columns B U) n

def coeff (B : RationalBasis n) (U : Change n) (j k : Fin n) :=
  ratio (columns B U j) (orth B U k)

variable (B : RationalBasis n) (U : Change n) (hu : IsUnit U.det)
include hu

theorem col_real (j : Fin n) : embed (columns B U j) = B.basisAfterUnimodular U hu j := by
  rw [B.basisAfterUnimodular_apply]
  rfl

theorem orth_real (k : Fin n) :
    embed (orth B U k) = gramSchmidtBasis (B.basisAfterUnimodular U hu) k := by
  rw [orth, realizes _ _ _ k.isLt, coe_gramSchmidtBasis]
  simp_rw [col_real B U hu]

theorem coeff_real (j k : Fin n) :
    (coeff B U j k : ℝ) = gram_schmidt_coefficient (B.basisAfterUnimodular U hu) j k := by
  rw [coeff, projected, col_real B U hu, orth_real B U hu, gram_schmidt_coefficient]

theorem nearest (j k : Fin n) :
    round (coeff B U j k) = round (gram_schmidt_coefficient (B.basisAfterUnimodular U hu) j k) := by
  rw [← coeff_real, Rat.round_cast]

end Conforti96.RationalOrthogonal
