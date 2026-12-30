/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SwapField
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_Staged

/-! The emitted row order is the one prescribed by the adjacent
transposition. No split point or field length is given to the code. -/
namespace FlatnessBits.SwapRows
open Stream SwapField Conforti96 RationalAdjacent PrintedRun MatrixWrite
variable {n : ℕ}

theorem repeat_pass {α : Type} {f : Block} {x y : α → Bits} {cost : α → ℕ}
    (h : ∀ a, Pass f (x a) [] [] (y a) (cost a)) (v : Fin n → α) :
    Pass (repeatB f n) ((List.ofFn v).flatMap x) [] [] ((List.ofFn v).flatMap y)
      (∑ j, cost (v j)) := by
  induction n with
  | zero =>
    simp only [List.ofFn_zero,List.flatMap_nil,Finset.univ_eq_empty,Finset.sum_empty]
    intro pre post tail acc out fuel c p he
    simpa [repeatB,nilB] using he
  | succ n ih =>
    rw [List.ofFn_succ,List.flatMap_cons,List.flatMap_cons,Fin.sum_univ_succ]
    exact (h _).seq (ih _)

theorem copy (v : Fin n → ℤ) :
    Pass (repeatB echo n) (vector v) [] [] (vector v) (2*(vector v).length) := by
  simpa only [vector,flat_length,Finset.mul_sum] using
    repeat_pass (x := integer) (y := integer) (cost := fun a ↦ 2*(integer a).length)
      (fun a ↦ echoed a []) v

def row : ℕ → ℕ → Block
  | n, 0 => pair ⊙ₛ repeatB echo (n-2)
  | n, j+1 => echo ⊙ₛ row (n-1) j

theorem cons_vec (v : Fin (n+1) → ℤ) :
    vector v = integer (v 0) ++ vector (fun i : Fin n ↦ v i.succ) := by
  rw [vector,List.ofFn_succ,List.flatMap_cons]; rfl

theorem row_spec (v : Fin n → ℤ) (j k : Fin n) (hk : k.val = j.val+1) :
    Pass (row n j.val) (vector v) [] [] (vector (fun i ↦ v (Equiv.swap j k i)))
      (2*(vector v).length + (4*(integer (v j)).length + 1)) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    cases j using Fin.cases with
    | zero =>
      cases n with
      | zero => omega
      | succ n =>
        have e : k = (0 : Fin (n+1)).succ := Fin.ext hk
        subst k
        let u := fun i : Fin n ↦ v i.succ.succ
        have hv : vector v = integer (v 0) ++ integer (v (Fin.succ 0)) ++ vector u := by
          rw [cons_vec,cons_vec,List.append_assoc]
        have hw : vector (fun i ↦ v (Equiv.swap 0 (Fin.succ 0) i)) =
            integer (v (Fin.succ 0)) ++ integer (v 0) ++ vector u := by
          rw [cons_vec,cons_vec,Equiv.swap_apply_left,Equiv.swap_apply_right,List.append_assoc]
          congr 3
        rw [hv,hw,List.length_append,List.length_append]
        rw [show 2*((integer (v 0)).length+(integer (v (Fin.succ 0))).length+(vector u).length)
            + (4*(integer (v 0)).length+1) =
            6*(integer (v 0)).length + 2*(integer (v (Fin.succ 0))).length + 1 +
              2*(vector u).length by omega]
        exact (exchanged _ _).seq (copy u)
    | succ j =>
      cases k using Fin.cases with
      | zero => simp at hk
      | succ k =>
        let u := fun i : Fin n ↦ v i.succ
        have hw : vector (fun i ↦ v (Equiv.swap j.succ k.succ i)) =
            integer (v 0) ++ vector (fun i ↦ u (Equiv.swap j k i)) := by
          rw [cons_vec,Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm
            (Fin.succ_ne_zero _).symm]
          congr 2
          funext i
          simp only [u,Equiv.swap_apply_def,Fin.succ_inj]
          split_ifs <;> rfl
        rw [hw,cons_vec,List.length_append,Nat.mul_add,Nat.add_assoc]
        exact (echoed _ []).seq (ih u j k (by simpa using hk))

def code (i : Fin (n-1)) := program (repeatB (row n i.val) n)

def charge (V : Change n) (i : Fin (n-1)) :=
  1 + ∑ a, (2*(vector (V a)).length + (4*(integer (V a (left n i))).length + 1))

theorem execution (V : Change n) (i : Fin (n-1)) (tail : Bits) :
    run (code (n := n) i) (enc V ++ tail) (charge V i) =
      some (enc (interchange V i),charge V i) := by
  have hw : (fun a ↦ interchange V i a) =
      (fun a b ↦ V a (Equiv.swap (left n i) (right n i) b)) := by
    funext a b
    exact Matrix.mul_swap_apply_equiv _ _ _ _ _
  have hr := repeat_pass (x := @vector n)
    (y := fun v ↦ vector (fun b ↦ v (Equiv.swap (left n i) (right n i) b)))
    (cost := fun v ↦ 2*(vector v).length+(4*(integer (v (left n i))).length+1))
    (fun v ↦ row_spec v (left n i) (right n i) rfl) (fun a ↦ V a)
  have he := complete hr tail
  rw [enc,enc,hw]
  have hm : (List.ofFn (fun a ↦ V a)).map
      (fun v b ↦ v (Equiv.swap (left n i) (right n i) b)) =
      List.ofFn (fun a b ↦ V a (Equiv.swap (left n i) (right n i) b)) := by
    rw [List.map_ofFn]; rfl
  rw [← hm,List.flatMap_map]
  exact he

theorem charge_bound (V : Change n) (i : Fin (n-1)) :
    charge V i ≤ 1 + 6*(enc V).length + n := by
  rw [charge,enc,flat_length,Finset.mul_sum,Nat.add_assoc]
  have h (a : Fin n) : (integer (V a (left n i))).length ≤ (vector (V a)).length := by
    rw [vector,flat_length]
    exact Finset.single_le_sum (f := fun j ↦ (integer (V a j)).length)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
  exact Nat.add_le_add_left ((Finset.sum_le_sum (fun a _ ↦
    show 2*(vector (V a)).length+(4*(integer (V a (left n i))).length+1) ≤
      6*(vector (V a)).length+1 by have := h a; omega)).trans
      (by simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]; exact le_rfl)) _


theorem repeat_length {f : Block} {k : ℕ} (h : ∀ j, (f j).length = k) (m j : ℕ) :
    (repeatB f m j).length = m*k := by
  induction m generalizing j with
  | zero => simp [repeatB,nilB]
  | succ m ih => simp only [repeatB,seqB,List.length_append,h,ih,Nat.succ_mul,Nat.add_comm]

theorem row_length (n a : ℕ) (h : a+1 < n) (j : ℕ) :
    (row n a j).length = 9*n+12 := by
  have he (k : ℕ) : (echo k).length = 9 := rfl
  induction a generalizing n j with
  | zero =>
    rw [row,seqB,List.length_append,repeat_length he,show (pair j).length = 30 from rfl]
    omega
  | succ a ih =>
    rw [row,seqB,List.length_append,he,ih _ (by omega)]
    omega

theorem code_length (i : Fin (n-1)) : (code (n := n) i).length = n*(9*n+12)+1 := by
  rw [code,program,List.length_append,repeat_length (row_length n i.val (by omega))]
  rfl

theorem terminates (V : Change n) (i : Fin (n-1)) :
    TotalRun.Halts (code (n := n) i) (emit V).1 := by
  obtain ⟨t,he,_⟩ := emit_spec V
  rw [he]
  exact ⟨_,_,_,by simpa only [List.append_nil] using execution V i []⟩

def exchange (V : Change n) (i : Fin (n-1)) : Bits × ℕ :=
  let w := emit V
  let r := TotalRun.run (code (n := n) i) w.1 (terminates V i)
  (r.1,w.2+r.2)

theorem exchange_spec (V : Change n) (i : Fin (n-1)) :
    exchange V i = (enc (interchange V i),(emit V).2 + charge V i) := by
  have h := execution V i []
  have e : (emit V).1 = enc V := (congrArg Prod.fst (WriteLoop.emit_bound V le_rfl).1)
  rw [List.append_nil,← e] at h
  simp only [exchange,TotalRun.agrees _ h]

end FlatnessBits.SwapRows
