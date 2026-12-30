/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_5.ch1_sec1_5_2_remark_1_13.Many.Scans

/-! The algorithm returns a table of signed numerators, one positive
denominator per row and an explicit program in the original columns.
Decoding and multiplication by dense matrices are specifications only. -/
namespace ColumnProgram
open GeneralHermite EncodingSize Polynomial Matrix
variable {m n : ℕ}

structure Answer (m n : ℕ) where
  nums : Tab m n
  dens : Vector ℕ m
  ops : List (Op n)
  time : ℕ

def Answer.value (y : Answer m n) : Mat m n :=
  fun i j => (y.nums i j : ℚ) / (y.dens.get i : ℚ)

def package (A : Mat m n) (t : Trace m n) : Answer m n :=
  ⟨t.out,Vector.ofFn (fun i => den (A i)),t.ops,
    1 + prepScans m n (size A) + t.bill + matrixBits A t.out⟩

@[noinline] def onGrid (h : m ≤ n) (g : Grid m n) := loop h (readGrid g) n

/-- For zero rows the answer has no entries and no instructions.
In particular there is no loop (or allocation) proportional to n.
The fallback for m > n is unreachable for full row rank. -/
def solve (A : Mat m n) : Answer m n :=
  if h : 0 < m ∧ m ≤ n then package A (onGrid h.2 (freeze (raw A)))
  else ⟨0,Vector.replicate m 1,[],1⟩

lemma solve_eq (A : Mat m n) (hm : 0 < m) (h : m ≤ n) :
    solve A = package A (loop h (raw A) n) := by
  rw [solve,dif_pos ⟨hm,h⟩]
  unfold onGrid
  rw [show readGrid (freeze (raw A)) = raw A from store_eq _]

def bound {R : Type} [Semiring R] (s b : R) : R :=
  let v := fun w => (s+1)*(s+1)*(80*(s+s+w+5)^2)
  1 + (s+3)*v s + (b+b^2) + v (b+1+s) + (b+1)

lemma bound_eval (p : Polynomial ℕ) (l : ℕ) :
    (bound (2*X+2) (p.comp (2*X+2))).eval l =
      bound (2*l+2) (p.eval (2*l+2)) := by
  simp only [bound,eval_add,eval_mul,eval_pow,eval_X,eval_one,eval_ofNat,eval_comp]

structure Verified (A : Mat m n) (y : Answer m n) (t : ℕ) : Prop where
  legal : Legal n y.ops
  positive : ∀ i, 0 < y.dens.get i
  actual : y.nums = play (raw A) y.ops
  effect : y.value = applyTo A y.ops
  standard : y.value.IsColumnHermiteNormalForm
  count : y.ops.length ≤ t
  traffic : scans (raw A) y.ops + code y.ops ≤ t
  prefixes : ∀ a b, y.ops = a ++ b → width (play (raw A) a) ≤ t
  output : matrixBits A y.nums ≤ t
  charged : scans (raw A) y.ops + code y.ops + matrixBits A y.nums ≤ y.time
  time : y.time ≤ t

lemma package_spec (A : Mat m n) (h : m ≤ n) (hn : n ≤ size A)
    (z : Trace m n) (b : ℕ) (r : Runs (raw A) n z) (f : Form h z.out n)
    (u : Small z.out b) (c : z.cost ≤ b) : Verified A (package A z) (bound (size A) b) := by
  let s := size A
  have hm := h.trans hn
  have he : (package A z).value = applyTo A z.ops := by
    ext i j
    simp only [Answer.value,package,Vector.get_ofFn,r.exact,scale_play]
    have d : (den (A i) : ℚ) ≠ 0 := by exact_mod_cast (den_pos (A i)).ne'
    exact mul_div_cancel_left₀ _ d
  have hu := width_le u
  have hv : matrixBits A z.out ≤ charge s s (b+1+s) := by
    apply (output_paid ..).trans
    unfold charge s; gcongr
  have hp : prepScans m n s ≤ prep s s s := by
    apply (prep_paid ..).trans
    unfold prep charge s; gcongr
  have hb : z.bill ≤ b+b^2 := z.account.2.2.trans (by gcongr)
  have ht : b+1 ≤ bound s b := Nat.le_add_left _ _
  have hc : z.cost ≤ bound s b := c.trans ((Nat.le_succ _).trans ht)
  have htime : (package A z).time ≤ bound s b := by
    change 1 + prepScans m n s + z.bill + matrixBits A z.out ≤
      1 + prep s s s + (b+b^2) + charge s s (b+1+s) + (b+1)
    exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl hp) hb) hv).trans
      (Nat.le_add_right _ _)
  refine ⟨r.legal,?_,r.exact,he,?_,r.count.trans hc,
    (scans_paid ..).trans (r.paid.trans hc),?_,?_,?_,htime⟩
  · intro i; simp only [package,Vector.get_ofFn]; exact den_pos _
  · rw [he]
    apply scale_form h
    rw [← r.exact]; exact f
  · intro a l e
    cases l with
    | nil =>
      change z.ops = a ++ [] at e
      rw [List.append_nil] at e
      rw [← e,← r.exact]; exact hu.trans ht
    | cons o l => exact (Nat.le_add_right _ _).trans ((before r a o l e).trans hc)
  · exact (Nat.le_add_left _ _).trans htime
  · exact Nat.add_le_add (r.accounted.trans (Nat.le_add_left _ _)) le_rfl

lemma empty_spec (A : Mat 0 n) (b : ℕ) (hb : 1 ≤ b) : Verified A (solve A) b := by
  rw [solve,dif_neg (by omega)]
  have f : Form (Nat.zero_le n) (play (raw A) []) n :=
    ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  have he (y : Answer 0 n) : y.value = applyTo A [] := Subsingleton.elim ..
  refine ⟨by simp [Legal],fun i => Fin.elim0 i,Subsingleton.elim ..,he _,?_,
    Nat.zero_le _,by simp [scans,code],?_,by simp [matrixBits],by simp [scans,code,matrixBits],hb⟩
  · rw [he]; exact scale_form _ A [] f
  · intro a l e; simp [width]

/-- Remark 1.13, with the very same output and instruction list in
all the assertions, measured in the chapter's rational input encoding. -/
theorem remark_1_13 :
    ∃ p : Polynomial ℕ, ∀ {m n : ℕ} (A : Mat m n), A.rank = m →
      Verified A (solve A) (p.eval (rationalMatrix A)) := by
  obtain ⟨q,hq⟩ := loop_spec
  refine ⟨bound (2*X+2) (q.comp (2*X+2)),?_⟩
  intro m n A ha
  rw [bound_eval]
  change Verified A (solve A) (bound (size A) (q.eval (size A)))
  have h : m ≤ n := ha ▸ A.rank_le_width
  by_cases hm : 0 < m
  · have hn : n ≤ size A := by
      have := (ChapterOneCheck.dimension (A ⟨0,hm⟩)).trans (ChapterOneCheck.row A _)
      unfold size; omega
    rw [solve_eq A hm h]
    obtain ⟨r,f,u,c⟩ := hq h (raw A) hn (raw_bits A) ((raw_full A).trans ha)
    exact package_spec A h hn _ _ r f u c
  · obtain rfl : m = 0 := by omega
    apply empty_spec
    exact (Nat.le_add_left 1 _).trans (Nat.le_add_left _ _)

theorem column_operations :
    ∃ p : Polynomial ℕ, ∀ {m n : ℕ} (A : Mat m n), A.rank = m →
      let ops := (solve A).ops.map Op.mat
      (∀ E ∈ ops, E.IsElementaryUnimodularColumnMatrix) ∧
      (ops.foldl (fun B E => B * E.map (Int.castRingHom ℚ)) A).IsColumnHermiteNormalForm ∧
      ops.length ≤ p.eval (rationalMatrix A) ∧ (solve A).time ≤ p.eval (rationalMatrix A) := by
  obtain ⟨p,hp⟩ := remark_1_13
  refine ⟨p,?_⟩
  intro m n A ha
  have e := hp A ha
  refine ⟨?_,by change (applyTo A (solve A).ops).IsColumnHermiteNormalForm; rw [← e.effect]; exact e.standard,by simpa using e.count,e.time⟩
  intro E hE
  obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hE
  exact Op.elem (o := o) (e.legal o ho)

end ColumnProgram
