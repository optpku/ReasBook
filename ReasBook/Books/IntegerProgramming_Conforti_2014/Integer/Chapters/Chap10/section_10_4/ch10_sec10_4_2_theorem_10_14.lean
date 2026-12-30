/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap10.section_10_4.ch10_sec10_4_1_theorem_10_11
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap10.section_10_4.ch10_sec10_4_2_proposition_10_13

-- Declarations for this item will be appended below by the statement pipeline.

-- This source-facing theorem reuses the Section 10.4 monotone-iterate bridge built on
-- mathlib's `Monotone.seq_le_seq`.

section Theorem1014

variable {n : ℕ}

/-- Theorem 10.14. Let `P ⊆ ℝ^n`, let `Nplus` denote the positive-semidefinite lift-and-project
operator, and let `L t` denote the `t`th Lasserre relaxation. If `Nplus` is monotone, if
`L 1 ⊆ Nplus P`, and if every higher Lasserre level satisfies
`L (t + 1) ⊆ Nplus (L t)`, then each positive Lasserre level is contained in the corresponding
iterate `(Nplus^[t]) P`, i.e. in the textbook notation `N_+^t`. -/
theorem lasserre_relaxation_subset_positive_semidefinite_iterate
    (P : Set (Fin n → ℝ))
    (Nplus : Set (Fin n → ℝ) → Set (Fin n → ℝ))
    (L : ℕ → Set (Fin n → ℝ))
    (hNplus_mono : Monotone Nplus)
    (hL_one : L 1 ⊆ Nplus P)
    (hL_step : ∀ t : ℕ, 1 ≤ t → L (t + 1) ⊆ Nplus (L t))
    {t : ℕ}
    (ht : 1 ≤ t) :
    L t ⊆ (Nplus^[t]) P :=
  hNplus_mono.seq_le_iterate_of_succ hL_one hL_step ht

end Theorem1014

namespace SheraliAdams
open scoped SheraliAdamsNotation Matrix
noncomputable section

/-- Pull back the form along e_i ↦ e_(f i) - e_(g i), even when f and g overlap. -/
theorem psd_difference {ι κ : Type} [Fintype ι] [Fintype κ] {M : Matrix ι ι ℝ}
    (hm : M.PosSemidef) (f g : κ → ι) :
    (Matrix.of fun i j => M (f i) (f j) - M (g i) (f j) -
      (M (f i) (g j) - M (g i) (g j))).PosSemidef := by
  classical
  let B : Matrix κ ι ℝ := Matrix.of fun i j =>
    (if f i = j then 1 else 0) - (if g i = j then 1 else 0)
  have he (i : κ) (j : ι) : (B * M) i j = M (f i) j - M (g i) j := by
    simp [Matrix.mul_apply,B,sub_mul,ite_mul,Finset.sum_sub_distrib]
  convert hm.mul_mul_conjTranspose_same B using 1
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [he]
  simp [B,mul_sub,mul_ite,Finset.sum_sub_distrib]

variable {n t : ℕ} {P : System n} {y : Moment n}

abbrev Idx (n t : ℕ) := {I : Finset (Fin n) // I.card ≤ t + 1}

def nextIdx (I : Idx n t) : Idx n (t+1) := ⟨I.1, Nat.le_succ_of_le I.2⟩
def insertIdx (j : Fin n) (I : Idx n t) : Idx n (t+1) :=
  ⟨insert j I.1,(Finset.card_insert_le _ _).trans (Nat.succ_le_succ I.2)⟩

theorem psd_branch (hm : (lasserre_moment_matrix (t+1) y).PosSemidef)
    (j : Fin n) (s : Bool) : (lasserre_moment_matrix t (branch y j s)).PosSemidef := by
  cases s
  · convert psd_difference hm nextIdx (insertIdx j) using 1
    ext I J
    simp [branch,nextIdx,insertIdx,Finset.insert_union,Finset.union_insert]
  · convert hm.submatrix (insertIdx j) using 1
    ext I J
    simp [branch,insertIdx,Finset.insert_union,Finset.union_insert]

/-- Claim 2. The conditioned moment matrix is the rescaled pullback. -/
theorem psd_normalized (hm : (lasserre_moment_matrix (t+1) y).PosSemidef)
    (j : Fin n) (s : Bool) (hp : 0 < branch y j s ∅) :
    (lasserre_moment_matrix t (normalized (branch y j s))).PosSemidef :=
  (psd_branch hm j s).smul (inv_nonneg.mpr hp.le)

theorem psd_witness (hm : (lasserre_moment_matrix t y).PosSemidef) :
    (witness y).PosSemidef := by
  let e : Fin (n+1) → Idx n t := fun i => ⟨index i,by
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [index]⟩
  exact hm.submatrix e

/-- Use the printed K_t, including all linear rows of R_t as well as M_(t+1). -/
def positiveLevel (P : System n) (t : ℕ) : Set (Fin n → ℝ) :=
  point '' {y | y ∈ R_{t}(P) ∧ (lasserre_moment_matrix t y).PosSemidef}

theorem positive_step (P : System n) (t : ℕ) :
    positiveLevel P (t+1) ⊆ lovasz_schrijver_N_plus (positiveLevel P t) := by
  rintro _ ⟨y,⟨hy,hm⟩,rfl⟩
  have hlow : (lasserre_moment_matrix t y).PosSemidef := hm.submatrix nextIdx
  exact ⟨witness y,witness_valid hy ⟨y,⟨lower_level hy,hlow⟩,rfl⟩
    (fun j s hp => ⟨_,⟨condition_mem hy j s hp,psd_normalized hm j s hp⟩,rfl⟩),
    psd_witness hm,first_col hy⟩

/-- Theorem 10.14, including the first step, with no recurrence assumptions. -/
theorem positive_subset_iterate (P : System n) (t : ℕ) :
    positiveLevel P t ⊆ (lovasz_schrijver_N_plus^[t]) P.points := by
  induction t with
  | zero =>
    rintro _ ⟨y,⟨hy,_⟩,rfl⟩
    exact point_mem hy
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    rintro _ ⟨y,⟨hy,hm⟩,rfl⟩
    have hlow : (lasserre_moment_matrix t y).PosSemidef := hm.submatrix nextIdx
    exact ⟨witness y,witness_valid hy (ih ⟨y,⟨lower_level hy,hlow⟩,rfl⟩)
      (fun j s hp => ih ⟨_,⟨condition_mem hy j s hp,psd_normalized hm j s hp⟩,rfl⟩),
      psd_witness hm,first_col hy⟩

end
end SheraliAdams

namespace SheraliAdams
open MixedLovaszSchrijver

theorem positive_subset_column_iterate {n : ℕ} (P : System n) (t : ℕ) :
    positiveLevel P t ⊆ ((stepPlus (Nat.le_refl n))^[t]) P.points := by
  induction t with
  | zero =>
    rintro _ ⟨y,⟨hy,_⟩,rfl⟩
    exact point_mem hy
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    rintro _ ⟨y,⟨hy,hm⟩,rfl⟩
    have hlow : (lasserre_moment_matrix t y).PosSemidef := hm.submatrix nextIdx
    have hx := ih ⟨_,⟨lower_level hy,hlow⟩,rfl⟩
    refine ⟨hx, fun j => point (branch y j true), ?_, ?_, fun j => ⟨?_,
      conditioned_columns hy hx
        (fun i s hp => ih ⟨_,⟨condition_mem hy i s hp,psd_normalized hm i s hp⟩,rfl⟩) j⟩⟩
    · let e : Option (Fin n) → Fin (n+1) := fun i => i.elim 0 Fin.succ
      convert (psd_witness hm).submatrix e using 1
      ext i j
      cases i <;> cases j <;> simp [binaryBlock,witness,index,point,branch,e,hy.1]
    · intro i j
      exact congrArg y (Finset.pair_comm i j)
    · simp [point,branch]

end SheraliAdams
