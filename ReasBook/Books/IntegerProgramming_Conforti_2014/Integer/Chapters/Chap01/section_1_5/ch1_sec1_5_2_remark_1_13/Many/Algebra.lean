/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_5.ch1_sec1_5_2_remark_1_13.Many.Cleanup

namespace ColumnProgram
open Matrix Exercise1_22
variable {m n k b : ℕ} {A B : Tab m n} {l : List (Op n)}

def rat (A : Tab m n) := A.map (Int.castRingHom ℚ)
def cut (A : Tab m n) (k : ℕ) : Tab m n := fun r c => if c.val < k then A r c else 0

lemma Legal.reach (hl : Legal k l) (A : Tab m n) : Reach (rat A) (rat (play A l)) := by
  refine ⟨l.map Op.mat,?_,?_⟩
  · intro E he
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp he
    exact Op.elem (hl o ho)
  · rw [play_mul,rat,Matrix.map_mul]; rfl

lemma Legal.cut_eq (hl : Legal k l) (A : Tab m n) :
    cut (play A l) k = play (cut A k) l := by
  induction l generalizing A with
  | nil => rfl
  | cons o l ih =>
    have h := hl o (by simp)
    have e : cut (step A o) k = step (cut A k) o := by
      ext r c
      cases o with
      | neg i =>
        by_cases hc : c.val < k <;> simp [cut,hc]
      | swap i j =>
        obtain ⟨hi,hj,_⟩ := h
        by_cases e : c = i
        · subst c; simp [cut,hi,hj]
        by_cases g : c = j
        · subst c; simp [cut,hi,hj]
        simp [cut,Equiv.swap_apply_of_ne_of_ne e g]
      | add i j q =>
        obtain ⟨hi,hj,_⟩ := h
        by_cases g : c = j
        · subst c; simp [cut,hi,hj]
        · simp [cut,g]
    change cut (play (step A o) l) k = play (step (cut A k) o) l
    rw [ih (fun x hx => hl x (by simp [hx])),e]

lemma Legal.future (hl : Legal k l) (A : Tab m n) (i j : Fin n)
    (hi : k ≤ i.val) (hj : k ≤ j.val) :
    step (play A l) (.swap i j) = play (step A (.swap i j)) l := by
  have fixed (c : Fin n) (e : c.val < k) : Equiv.swap i j c = c :=
    Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega))
  have iff (c a : Fin n) (e : a.val < k) : Equiv.swap i j c = a ↔ c = a :=
    (Equiv.swap i j).apply_eq_iff_eq_symm_apply.trans (by rw [Equiv.symm_swap,fixed a e])
  induction l generalizing A with
  | nil => rfl
  | cons o l ih =>
    have h := hl o (by simp)
    have eq : step (step A o) (.swap i j) = step (step A (.swap i j)) o := by
      ext r c
      cases o with
      | neg a => simp only [swap_at,neg_at,iff c a h]
      | add a d q => simp only [swap_at,add_at,iff c d h.2.1,fixed a h.1]
      | swap a d =>
        obtain ⟨ha,hd,_⟩ := h
        by_cases e : c = a
        · subst c; simp [fixed _ ha,fixed _ hd]
        by_cases g : c = d
        · subst c; simp [fixed _ ha,fixed _ hd]
        simp only [swap_at,Equiv.swap_apply_of_ne_of_ne e g,
          Equiv.swap_apply_of_ne_of_ne (mt (iff c a ha).mp e) (mt (iff c d hd).mp g)]
    change step (play (step A o) l) _ = play (step (step A _) o) l
    rw [ih (fun x hx => hl x (by simp [hx])),eq]

/-- The processed columns have a history on a permutation of the input.
The history uses only the first k columns, so the rest are untouched. -/
def Origin (k b : ℕ) (A : Tab m n) :=
  ∃ B l, Small B b ∧ Legal k l ∧ A = play B l

lemma Origin.swap (ho : Origin k b A) (i j : Fin n) (hi : k ≤ i.val) (hj : k ≤ j.val) :
    Origin k b (step A (.swap i j)) := by
  obtain ⟨B,l,hb,hl,rfl⟩ := ho
  exact ⟨_,_,swap_small hb i j,hl,hl.future B i j hi hj⟩

lemma Origin.next (ho : Origin k b A) {z : Trace m n} (hz : Runs A (k+1) z) :
    Origin (k+1) b z.out := by
  obtain ⟨B,l,hb,hl,rfl⟩ := ho
  refine ⟨B,l++z.ops,hb,?_,by rw [hz.exact,play_append]⟩
  intro o H
  exact (List.mem_append.mp H).elim (fun x => Op.mono (hl _ x) (Nat.le_succ k)) (hz.legal _)

lemma reach_self (A : GeneralHermite.Mat m n) : Reach A A := ⟨[],by simp,by simp⟩

lemma Runs.full {z : Trace m n} (h : Runs A k z) (hr : (rat A).rank = m) :
    (rat z.out).rank = m := by
  obtain ⟨W,hw⟩ := change (show Reach (rat A) (rat z.out) by rw [h.exact]; exact h.legal.reach A)
    (reach_self _)
  have e := rank_mul_le_left (rat z.out) (W.map (Int.castRingHom ℚ))
  rw [hw,hr] at e
  exact le_antisymm (rank_le_height _) e

def corner (A : Tab m n) {k} (hm : k ≤ m) (hn : k ≤ n) :=
  (rat A).submatrix (Fin.castLE hm) (Fin.castLE hn)

lemma pivot_unit (h : m ≤ n) (ha : Tri h A k) (hm : k ≤ m) (hn : k ≤ n) :
    IsUnit (corner A hm hn) := by
  rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_of_lowerTriangular]
  · apply isUnit_iff_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    change (A (i.castLE hm) (i.castLE hn) : ℚ) ≠ 0
    exact_mod_cast (ha (i.castLE hm) i.isLt).1.ne'
  · intro i j hij
    change (A (i.castLE hm) (j.castLE hn) : ℚ) = 0
    exact_mod_cast (ha (i.castLE hm) i.isLt).2 (j.castLE hn) (show i.val < j.val from hij) j.isLt

end ColumnProgram
