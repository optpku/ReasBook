/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_5.ch1_sec1_5_2_remark_1_13.Many.Round

/-! At a column boundary, cut away untouched columns. On the leading
min(m,k) rows this is a reduced form. A short auxiliary change realizing
that reduced form must give the very same columns on the remaining rows:
the leading square block determines all coefficients on the active support.
This identifies the actual state, without replacing the program's history. -/
namespace ColumnProgram
open Matrix Finset Polynomial Exercise1_22 EncodingSize
open GeneralHermite ChapterOneCheck.LP
variable {m n k b s : ℕ} {A B : Tab m n}

def topRows (k : ℕ) (M : Mat m n) :=
  M.submatrix (Fin.castLE (min_le_left m k)) id

lemma top_mul (M : Mat m n) (N : Mat n n) (k) :
    topRows k (M*N) = topRows k M * N := rfl

lemma head_form (h : m ≤ n) (f : Form h A k) :
    (topRows k (rat (cut A k))).IsColumnHermiteNormalForm := by
  let a := min m k
  have hn : a ≤ n := (min_le_left ..).trans h
  have eq : n = a+(n-a) := by omega
  let M := topRows k (rat (cut A k))
  have left (i j : Fin a) : M i (j.castLE hn) =
      (A (i.castLE (min_le_left m k)) (j.castLE hn) : ℚ) := by
    simp [M,topRows,rat,cut,show j.val < k from j.isLt.trans_le (min_le_right ..)]
  have up (i : Fin a) (j : Fin n) (l : i.val < j.val) : M i j = 0 := by
    have e : i.val < k := i.isLt.trans_le (min_le_right ..)
    by_cases g : j.val < k
    · have z := (f.1 (i.castLE (min_le_left m k)) e).2 j l g
      simp [M,topRows,rat,cut,g,z]
    · simp [M,topRows,rat,cut,g]
  refine ⟨n-a,eq,?_,?_,?_,?_⟩
  · ext i j
    exact up i ((finCongr eq).symm (finSumFinEquiv (Sum.inr j)))
      (by change i.val < a+j.val; omega)
  · intro i j l
    exact up i (j.castLE hn) l
  · intro i
    change 0 < M i (i.castLE hn)
    rw [left]
    exact_mod_cast (f.1 (i.castLE (min_le_left m k)) (i.isLt.trans_le (min_le_right ..))).1
  · intro i j l
    change 0 ≤ M i (j.castLE hn) ∧ M i (j.castLE hn) < M i (i.castLE hn)
    rw [left,left]
    exact_mod_cast f.2 (i.castLE (min_le_left m k)) (i.isLt.trans_le (min_le_right ..))
      (j.castLE hn) l

lemma cut_corner (h : m ≤ n) (f : Tri h A k) :
    let M := topRows k (rat (cut A k))
    IsUnit (M.submatrix id (Fin.castLE ((min_le_left m k).trans h))) := by
  have tr : Tri h (cut A k) (min m k) := by
    intro r e
    have er := e.trans_le (min_le_right m k)
    refine ⟨by simpa [cut,er] using (f r er).1,?_⟩
    intro j l p
    have ej := p.trans_le (min_le_right m k)
    simp [cut,ej,(f r er).2 j l ej]
  exact pivot_unit h tr _ _

lemma full_head (h : m ≤ n) (f : Tri h A k) :
    (topRows k (rat (cut A k))).rank = min m k := by
  have e := rank_of_isUnit _ (cut_corner h f)
  rw [Fintype.card_fin] at e
  exact le_antisymm (rank_le_height _) (e.symm.le.trans (rank_submatrix_le _ _ _))

/-- Right multiplication fixing the processed rows fixes the complete
cut matrix, including rows not used as pivots. -/
lemma rigid (h : m ≤ n) (f : Tri h A k) (T : Mat n n)
    (e : topRows k (rat (cut A k)) * T = topRows k (rat (cut A k))) :
    rat (cut A k) * T = rat (cut A k) := by
  let M := rat (cut A k)
  let F := topRows k M
  let hn := (min_le_left m k).trans h
  ext i j
  by_cases hi : i.val < min m k
  · exact congrArg (fun N => N ⟨i.val,hi⟩ j) e
  have hk : min m k = k := by omega
  obtain ⟨v,hv⟩ := vecMul_surjective_iff_isUnit.mpr (cut_corner h f)
    (fun c => M i (c.castLE hn))
  have hr : v ᵥ* F = M i := by
    funext c
    by_cases hc : c.val < min m k
    · exact congrFun hv ⟨c.val,hc⟩
    · have g : ¬ c.val < k := by omega
      simp [F,M,topRows,vecMul,dotProduct,rat,cut,g]
  change (M i ᵥ* T) j = M i j
  rw [← hr,Matrix.vecMul_vecMul,show F*T = F from e]

lemma reach_top {M N : Mat m n} (r : Reach M N) (k) :
    Reach (topRows k M) (topRows k N) := by
  obtain ⟨l,hl,rfl⟩ := r
  exact ⟨l,hl,rfl⟩

lemma size_table (hs : Small A s) (hm : m ≤ s) (hn : n ≤ s) :
    rationalMatrix (rat (cut A k)) ≤ s*(s*(s+3)) := by
  have entry (i j) : rational (rat (cut A k) i j) ≤ s+3 := by
    change rational ((cut A k i j):ℚ) ≤ _
    rw [IntegerSystem.rat_size]
    by_cases e : j.val < k
    · simp only [cut,if_pos e]
      have := mag (hs i j)
      omega
    · simp [cut,e]
  rw [rationalMatrix_eq_sum_entries]
  calc
    _ ≤ ∑ _ : Fin m, ∑ _ : Fin n, (s+3) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => entry i j
    _ = m*(n*(s+3)) := by simp
    _ ≤ _ := by gcongr

lemma untouched (B : Tab m n) {l : List (Op n)} (h : Legal k l)
    (i : Fin m) (j : Fin n) (hj : k ≤ j.val) : play B l i j = B i j := by
  induction l generalizing B with
  | nil => rfl
  | cons o l ih =>
    have ho := h o (by simp)
    refine (ih (B := step B o) (fun x e => h x (by simp [e]))).trans ?_
    cases o with
    | neg a =>
      have ne : j ≠ a := Fin.ne_of_val_ne (ne_of_gt (lt_of_lt_of_le ho hj))
      simp [ne]
    | swap a b =>
      obtain ⟨ha,hb,_⟩ := ho
      rw [swap_at,Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by omega))
        (Fin.ne_of_val_ne (by omega))]
    | add a b q =>
      have ne : j ≠ b := Fin.ne_of_val_ne (ne_of_gt (lt_of_lt_of_le ho.2.1 hj))
      simp [ne]

/-- The bound is independent of the number and sizes of the previously
chosen quotients. It applies to the table produced by that very history. -/
theorem boundary :
    ∃ p : Polynomial ℕ, ∀ {m n s k : ℕ} (h : m ≤ n) (A : Tab m n),
      n ≤ s → Form h A k → Origin k s A → Small A (p.eval s) := by
  obtain ⟨p,hp⟩ := rectangular_changes
  let t : Polynomial ℕ := X*(X*(X+3))
  refine ⟨X+X*(X*(2*(t+p.comp (X+t+X*(3*X)))+3)),?_⟩
  intro m n s k h A hn f ho
  obtain ⟨B,l,hb,hl,ea⟩ := ho
  let M := rat (cut B k)
  let H := rat (cut A k)
  have r : Reach M H := by
    unfold H
    rw [ea,hl.cut_eq]; exact hl.reach _
  have rt := reach_top r k
  have full : (topRows k M).rank = min m k := by
    obtain ⟨W,e⟩ := change (reach_self _) rt
    have hle := rank_mul_le_left (topRows k M) (W.map (Int.castRingHom ℚ))
    rw [e,show (topRows k H).rank = min m k from full_head h f.1] at hle
    exact le_antisymm (rank_le_height _) hle
  let u := s*(s*(s+3))
  let v := s+u+s*(3*s)
  have hm : rationalMatrix M ≤ u := size_table hb (h.trans hn) hn
  have ht : rationalMatrix (topRows k M) ≤ rationalMatrix M := by
    let g : Fin (min m k) ↪ Fin m := ⟨Fin.castLE (min_le_left ..),fun _ _ e =>
      Fin.ext (congrArg (fun a : Fin m => a.val) e)⟩
    change (∑ i, rationalVector (M (g i))) ≤ ∑ i, rationalVector (M i)
    rw [← sum_map (f := fun i => rationalVector (M i)) univ g]
    exact sum_le_sum_of_subset (subset_univ _)
  have bound : rationalMatrix (topRows k M) + (n-min m k)*(3*n) ≤ v :=
    Nat.add_le_add ((ht.trans hm).trans (Nat.le_add_left _ _))
      (Nat.mul_le_mul ((Nat.sub_le ..).trans hn) (Nat.mul_le_mul_left _ hn))
  obtain ⟨U,V,hu,hv,hs,hu',_⟩ := hp _ full (by unfold v; omega) bound
  have ru : Reach (topRows k M) (topRows k M * GeneralHermite.image U) := by
    have hd := (Matrix.isUnit_det_iff_exists_int_inverse U).mpr ⟨V,hu,hv⟩
    obtain ⟨ops,hops,eq⟩ := (Matrix.isUnit_det_iff_column_product U).mp hd
    exact ⟨ops,hops,by rw [← eq]; rfl⟩
  have same : topRows k M * GeneralHermite.image U = topRows k H :=
    (exercise_1_22 _ full).unique ⟨ru,hs⟩ ⟨rt,head_form h f⟩
  obtain ⟨W,e⟩ := change r (reach_self M)
  have eq : M * GeneralHermite.image U = H := by
    rw [← e,Matrix.mul_assoc]
    apply rigid h f.1
    rw [← Matrix.mul_assoc,← top_mul,e]
    exact same
  have size : rationalMatrix H ≤ s*(s*(2*(u+p.eval v)+3)) := by
    rw [← eq]
    exact (product_bits _ _).trans (Nat.mul_le_mul (h.trans hn) (Nat.mul_le_mul hn
      (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add hm hu')) le_rfl)))
  simp only [eval_add,eval_mul,eval_ofNat,eval_X,eval_comp,t]
  intro i j
  by_cases hj : j.val < k
  · have he := (ChapterOneCheck.entry (H i) j).trans ((ChapterOneCheck.row H i).trans size)
    change rational ((cut A k i j):ℚ) ≤ _ at he
    rw [IntegerSystem.rat_size,cut,if_pos hj] at he
    have hs : (A i j).natAbs.size ≤ s + s*(s*(2*(u+p.eval v)+3)) := by omega
    have e := (Nat.size_le.mp hs).le
    rw [← Int.ofNat_le,Int.natCast_natAbs] at e
    exact_mod_cast e
  · rw [ea,untouched _ hl _ _ (le_of_not_gt hj)]
    exact hb.mono (Nat.le_add_right _ _) _ _

end ColumnProgram
