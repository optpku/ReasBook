/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_5.ch1_sec1_5_2_remark_1_13.Prefix

/-! Elementary column instructions for the incremental Hermite construction.
The running matrix is backed by nested vectors. Its entries are integers
after a single positive rescaling of each row. -/
namespace ColumnProgram
open Matrix Finset

abbrev Tab (m n : ℕ) := Matrix (Fin m) (Fin n) ℤ
variable {m n : ℕ}

abbrev Grid (m n : ℕ) := Vector (Vector ℤ n) m
def freeze (A : Tab m n) : Grid m n := Vector.ofFn fun i => Vector.ofFn (A i)
def readGrid (rows : Grid m n) : Tab m n := fun i j => (rows.get i).get j
def storeTable (A : Tab m n) : Tab m n := readGrid (freeze A)

@[simp] lemma store_eq (A : Tab m n) : storeTable A = A := by ext; simp [storeTable,readGrid,freeze]

inductive Op (n : ℕ)
  | neg (i : Fin n)
  | swap (i j : Fin n)
  | add (i j : Fin n) (q : ℤ)
  deriving Repr

def Op.legal (k : ℕ) : Op n → Prop
  | .neg i => i.val < k
  | .swap i j | .add i j _ => i.val < k ∧ j.val < k ∧ i ≠ j

def Op.mat : Op n → Tab n n
  | .neg i => columnNegMatrix i
  | .swap i j => columnSwapMatrix i j
  | .add i j q => columnAddMatrix i j q

lemma Op.elem {o : Op n} {k} (h : o.legal k) : o.mat.IsElementaryUnimodularColumnMatrix := by
  cases o with
  | neg i => exact .inr (.inl ⟨_,rfl⟩)
  | swap i j => exact .inl ⟨_,_,h.2.2,rfl⟩
  | add i j q => exact .inr (.inr ⟨_,_,_,h.2.2,rfl⟩)

lemma Op.mono {o : Op n} {k l} (h : o.legal k) (e : k ≤ l) : o.legal l := by
  cases o <;> simp only [Op.legal] at * <;> omega

def updated (A : Tab m n) (o : Op n) : Tab m n :=
  match o with
  | .neg i => fun r c => if c = i then -A r c else A r c
  | .swap i j => fun r c => A r (Equiv.swap i j c)
  | .add i j q => fun r c => if c = j then A r c + q*A r i else A r c

def step (A : Tab m n) (o : Op n) : Tab m n := storeTable (updated A o)

@[simp] lemma neg_at (A : Tab m n) (i j r) :
    step A (.neg i) r j = if j = i then -A r j else A r j := by simp [step,updated]
@[simp] lemma swap_at (A : Tab m n) (i j c r) :
    step A (.swap i j) r c = A r (Equiv.swap i j c) := by simp [step,updated]
@[simp] lemma add_at (A : Tab m n) (i j q r c) :
    step A (.add i j q) r c = if c = j then A r c + q*A r i else A r c := by simp [step,updated]

lemma step_eq (A : Tab m n) (o : Op n) : step A o = A * o.mat := by
  cases o with
  | neg i =>
    ext r j
    by_cases h : j = i <;> simp [h,Op.mat,columnNegMatrix,Matrix.mul_apply]
  | swap i j =>
    ext r c
    simp only [swap_at,Op.mat,columnSwapMatrix,Matrix.mul_apply_eq_vecMul,vecMul_swap]
    rfl
  | add i j q =>
    simp only [Op.mat,columnAddMatrix,transvection,Matrix.mul_add,Matrix.mul_one,
      Matrix.mul_single_eq_updateCol_zero]
    ext r c
    by_cases h : c = j <;> simp [h,mul_comm]

def play (A : Tab m n) (l : List (Op n)) := l.foldl step A
def Legal (k : ℕ) (l : List (Op n)) := ∀ o ∈ l, o.legal k
lemma play_append (A : Tab m n) (l r) :
    play A (l++r) = play (play A l) r := List.foldl_append
lemma play_mul (A : Tab m n) (l) :
    play A l = A * ((l.map Op.mat).foldl (· * ·) 1) := by
  have aux (l : List (Op n)) (P : Tab n n) :
      play (A*P) l = A * ((l.map Op.mat).foldl (· * ·) P) := by
    induction l generalizing P with
    | nil => rfl
    | cons o l ih =>
      change play (step _ o) l = _
      rw [step_eq,Matrix.mul_assoc,ih]; rfl
  simpa using aux l 1

def Small (A : Tab m n) (b : ℕ) := ∀ i j, |A i j| ≤ (2:ℤ)^b
lemma Small.mono {A : Tab m n} {b w} (h : Small A b) (hw : b ≤ w) : Small A w :=
  fun i j => (h i j).trans (pow_le_pow_right₀ (by decide) hw)

def Op.bits : Op n → ℕ
  | .add _ _ q => q.natAbs.size
  | _ => 0

def width (A : Tab m n) := univ.sup fun i => univ.sup fun j => (A i j).natAbs.size

lemma mag {x : ℤ} {b : ℕ} (h : |x| ≤ (2:ℤ)^b) : x.natAbs.size ≤ b+1 := by
  rw [Nat.size_le]
  have hx : x.natAbs ≤ 2^b := by
    rw [← Int.ofNat_le,Int.natCast_natAbs]
    exact_mod_cast h
  rw [pow_succ]
  have : 0 < 2^b := by positivity
  omega

lemma width_le {A : Tab m n} {b} (h : Small A b) : width A ≤ b+1 :=
  Finset.sup_le fun i _ => Finset.sup_le fun j _ => mag (h i j)

/-- One visit reserves full binary register scans. There are (m+1)(n+1)
fields including headers. Per field this pays for long division with sign
correction, shift-and-add multiplication, signed sum, addressing, copies,
tests, and an instruction record. The two squares also cover carry bits.
Width is measured on the current table and the actual coefficient. -/
def charge (m n w : ℕ) := (m+1)*(n+1)*(80*(m+n+w+5)^2)

def record (o : Op n) := 2*n.size + 2*o.bits + 6

def code (l : List (Op n)) := (l.map record).sum

def divideScans (b : ℕ) := b*(8*(2*b+1)) + 4*(2*b+1)
def timesScans (b : ℕ) := b*(5*(2*b+1))
def fieldScans (b : ℕ) := divideScans b + timesScans b + 24*(2*b+1)

lemma field_le {b : ℕ} (h : 5 ≤ b) : fieldScans b + 4*b ≤ 80*b^2 := by
  unfold fieldScans divideScans timesScans
  nlinarith

def work (m n w : ℕ) := (m+1)*(n+1)*fieldScans (m+n+w+5)

lemma block_le (a b : ℕ) (ha : 1 ≤ a) (hb : 5 ≤ b) :
    a*fieldScans b + 4*b ≤ a*(80*b^2) := by
  have h := Nat.mul_le_mul_left a (field_le hb)
  rw [Nat.mul_add] at h
  exact (Nat.add_le_add le_rfl (Nat.le_mul_of_pos_left (4*b) ha)).trans h

lemma work_le (m n w : ℕ) : work m n w + 4*(m+n+w+5) ≤ charge m n w :=
  block_le ((m+1)*(n+1)) (m+n+w+5) (Nat.succ_le_of_lt (by positivity)) (by omega)

lemma nat_width (n : ℕ) : n.size ≤ n := Nat.size_le.mpr (Nat.lt_two_pow_self)

lemma rec_le (A : Tab m n) (o : Op n) :
    work m n (width A+o.bits) + record o ≤ charge m n (width A+o.bits) := by
  apply le_trans _ (work_le ..)
  unfold record
  have := nat_width n
  omega

/-- The log is a flat list. Appending copies its left operand. The bill
retains those copies and the work of all discarded trials. The additive
counter cost bounds the number of visits and the sizes of all records. -/
def Account (l : List (Op n)) (cost bill : ℕ) :=
  code l ≤ cost ∧ 1 ≤ cost ∧ bill ≤ cost + cost^2

lemma Account.add {l r : List (Op n)} {c d x y : ℕ} (h : Account l c x)
    (k : Account r d y) : Account (l++r) (c+d) (x+y+code l) := by
  obtain ⟨hc,hp,hx⟩ := h
  obtain ⟨hd,hq,hy⟩ := k
  have e : code (l++r) = code l + code r := by simp [code]
  refine ⟨by omega,by omega,?_⟩
  nlinarith

lemma Account.discard {l r : List (Op n)} {c d x y : ℕ} (h : Account l c x)
    (k : Account r d y) : Account r (c+d) (x+y) := by
  obtain ⟨_,_,hx⟩ := h
  obtain ⟨hd,hq,hy⟩ := k
  exact ⟨by omega,by omega,by nlinarith⟩

lemma positive_charge (m n w) : 1 ≤ charge m n w := by
  apply Nat.succ_le_of_lt; unfold charge; positivity

structure Trace (m n : ℕ) where
  out : Tab m n
  ops : List (Op n)
  cost : ℕ
  bill : ℕ
  account : Account ops cost bill

def stop (A : Tab m n) : Trace m n := ⟨A,[],charge m n (width A),
    work m n (width A),Nat.zero_le _,positive_charge ..,
    ((Nat.le_add_right _ _).trans (work_le ..)).trans (Nat.le_add_right _ _)⟩
/-- Keeping the vector as the argument of a saturated constructor makes
the array materialization eager, even when the output is read repeatedly. -/
@[noinline] def save (g : Grid m n) (o : Op n) (c t : ℕ) (a : Account [o] c t) : Trace m n :=
  ⟨readGrid g,[o],c,t,a⟩
def one (A : Tab m n) (o : Op n) : Trace m n :=
  save (freeze (updated A o)) o (charge m n (width A + o.bits))
    (work m n (width A+o.bits)+record o)
    ⟨by simpa [code] using (Nat.le_add_left _ _).trans (rec_le A o),
      positive_charge ..,(rec_le A o).trans (Nat.le_add_right _ _)⟩

@[simp] lemma one_out (A : Tab m n) (o : Op n) : (one A o).out = step A o := rfl
@[simp] lemma one_ops (A : Tab m n) (o : Op n) : (one A o).ops = [o] := rfl
@[simp] lemma one_cost (A : Tab m n) (o : Op n) : (one A o).cost = charge m n (width A+o.bits) := rfl
def join (p q : Trace m n) : Trace m n := ⟨q.out,p.ops ++ q.ops,p.cost + q.cost,
  p.bill+q.bill+code p.ops,p.account.add q.account⟩

/-- Failed probes are charged, but their instructions are not committed. -/
def skip (p q : Trace m n) : Trace m n := ⟨q.out,q.ops,p.cost + q.cost,
  p.bill+q.bill,p.account.discard q.account⟩

/-- Cost of replaying just the committed instructions on the actual
successive operands. Trial runs and loop exits are extra. -/
def replay (A : Tab m n) : List (Op n) → ℕ
  | [] => 0
  | o::l => charge m n (width A+o.bits) + replay (step A o) l

lemma replay_append (A : Tab m n) (l r : List (Op n)) :
    replay A (l++r) = replay A l + replay (play A l) r := by
  induction l generalizing A with
  | nil => simp [play,replay]
  | cons o l ih => simp only [List.cons_append,replay,ih,add_assoc]; rfl

def scans (A : Tab m n) : List (Op n) → ℕ
  | [] => 0
  | o::l => work m n (width A+o.bits) + scans (step A o) l

lemma scans_append (A : Tab m n) (l r : List (Op n)) :
    scans A (l++r) = scans A l + scans (play A l) r := by
  induction l generalizing A with
  | nil => simp [play,scans]
  | cons o l ih => simp only [List.cons_append,scans,ih,add_assoc]; rfl

lemma code_append (l r : List (Op n)) : code (l++r) = code l + code r := by
  simp [code]

structure Runs (A : Tab m n) (k : ℕ) (z : Trace m n) : Prop where
  legal : Legal k z.ops
  exact : z.out = play A z.ops
  count : z.ops.length ≤ z.cost
  paid : replay A z.ops ≤ z.cost
  accounted : scans A z.ops + code z.ops ≤ z.bill

variable {A : Tab m n} {k l : ℕ} {p q : Trace m n}

lemma idle (A : Tab m n) (k) : Runs A k (stop A) := ⟨by simp [Legal,stop],rfl,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
lemma single (A : Tab m n) {o : Op n} (h : o.legal k) : Runs A k (one A o) :=
  ⟨by simpa [Legal] using h,rfl,by simp only [one_ops,List.length_singleton,one_cost,charge]; apply Nat.succ_le_of_lt; positivity,by simp [replay],
    by simp only [one_ops,scans,code,List.map_singleton,List.sum_singleton,add_zero]; exact le_rfl⟩

lemma Runs.join (h : Runs A k p) (g : Runs p.out k q) : Runs A k (join p q) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro o ho; exact (List.mem_append.mp ho).elim (h.legal o) (g.legal o)
  · simp only [ColumnProgram.join,play_append,g.exact,← h.exact]
  · simpa only [ColumnProgram.join,List.length_append] using Nat.add_le_add h.count g.count
  · simp only [ColumnProgram.join,replay_append,← h.exact]
    exact Nat.add_le_add h.paid g.paid
  · simp only [ColumnProgram.join,scans_append,code_append,← h.exact]
    rw [add_add_add_comm]
    exact (Nat.add_le_add h.accounted g.accounted).trans (Nat.le_add_right _ _)

lemma Runs.raise (h : Runs A k p) (e : k ≤ l) : Runs A l p :=
  ⟨fun o ho => Op.mono (h.legal o ho) e,h.exact,h.count,h.paid,h.accounted⟩

lemma Runs.skip (h : Runs A k q) (p : Trace m n) : Runs A k (skip p q) :=
  ⟨h.legal,h.exact,h.count.trans (Nat.le_add_left _ _),h.paid.trans (Nat.le_add_left _ _),
    h.accounted.trans (Nat.le_add_left _ _)⟩

lemma charge_le {A : Tab m n} {b w} (h : Small A b) (hw : b ≤ w) :
    (stop A).cost ≤ charge m n (2*w+4) := by
  have := width_le h
  unfold stop charge; dsimp only
  gcongr; omega

lemma one_le {A : Tab m n} {b w} {o : Op n} (h : Small A b) (hw : b ≤ w)
    (ho : o.bits ≤ w+2) : (one A o).cost ≤ charge m n (2*w+4) := by
  have := width_le h
  have hsum : width A + o.bits ≤ 2*w+4 := by omega
  simp only [one_cost,charge]
  gcongr

end ColumnProgram
