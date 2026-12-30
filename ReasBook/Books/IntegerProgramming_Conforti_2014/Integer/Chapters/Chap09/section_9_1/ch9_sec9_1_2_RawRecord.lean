/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FrameEntry

/-! Read the first residual directly from its stack encoding. All jumps
are fixed by the original dimension. No field lengths are supplied. -/
namespace FlatnessBits.RawRecord
open ReadDigits

def silent : Instr → Prop
  | .emit _ _ => False
  | _ => True

def Keeps (p q : Program) := ∀ {j : ℕ} {i : Instr}, p[j]? = some i → silent i → q[j]? = some i

/-- A silent segment can lead into either the original halt or a
continuation which emits the retained path. -/
def Steps (p : Program) (s t : Config) (n : ℕ) : Prop :=
  ∀ ⦃q : Program⦄, Keeps p q → ∀ ⦃f c : ℕ⦄ ⦃o ys : Bits⦄, trace q f t = some (o,ys,c) →
    trace q (f+n) s = some (o,ys,c+n)

theorem keep (p : Program) : Keeps p p := fun h _ ↦ h

theorem stop {p s} : Steps p s s 0 := by intro q h f c o ys he; exact he

theorem step {p : Program} {s u t : Config} {i : Instr} {n : ℕ}
    (hi : p[s.pc]? = some i) (ha : advance s i = some u)
    (h : Steps p u t n) (hs : silent i := by exact True.intro) : Steps p s t (n+1) := by
  intro q hq f c o ys he
  rw [← Nat.add_assoc,trace,hq hi hs]
  simp only [Option.bind_eq_bind,Option.bind_some,ha,h hq he,Nat.add_assoc]
  rfl

theorem join {p s u t n k} (h : Steps p s u n) (g : Steps p u t k) :
    Steps p s t (n+k) := by
  intro q hq f c o ys he
  rw [Nat.add_comm n k,← Nat.add_assoc,← Nat.add_assoc]
  exact h hq (g hq he)

/-- Row count to markers, then a delimited, reversed column count.
The delimiter on the left protects the unprocessed record. -/
def front : Program :=
  [.pop false 23 3 1, .pop false 0 2 4, .push true false 0,
   .push false false 5, .push true true 0, .pop true 14 6 7,
   .push true false 8, .push true false 10, .pop false 0 11 9,
   .push true true 12, .push true true 8, .push false false 13,
   .push true true 8, .pop true 0 5 15, .pop false 0 16 17,
   .push false true 13, .push true false 18, .push true true 14,
   .pop false 0 26 19, .pop false 0 20 21, .push true false 22,
   .push true true 22, .push true true 18,
   .emit false 24, .halt, .emit true 24]

def marks (m : ℕ) := List.replicate m true
def field (xs : Bits) : Bits := xs.flatMap (fun b => [true,b])

variable (q : Program)

theorem gather (xs tail r : Bits) :
    Steps (front++q) ⟨0,field xs ++ (false::tail),r,[]⟩
      ⟨5,false::tail,xs.reverse ++ r,[]⟩ (3*xs.length+2)
    := by
  induction xs generalizing r with
  | nil =>
    exact step (i := .pop false 23 3 1) rfl rfl
      (step (i := .push false false 5) rfl rfl stop)
  | cons b xs ih =>
    rw [List.length_cons,show 3*(xs.length+1)+2 = 3*xs.length+2+3 by omega,
      List.reverse_cons,List.append_assoc,List.singleton_append]
    refine step (i := .pop false 23 3 1) rfl rfl ?_
    cases b
    · exact step (i := .pop false 0 2 4) rfl rfl (step (i := .push true false 0) rfl rfl (ih _))
    · exact step (i := .pop false 0 2 4) rfl rfl (step (i := .push true true 0) rfl rfl (ih _))

variable (tail : Bits)
def pile (m : ℕ) (xs : Bits) := marks m ++ (false::xs)

private theorem double (m k : ℕ) (r : Bits) :
    Steps (front++q) ⟨8,pile m tail,marks k ++ r,[]⟩
      ⟨13,pile 0 tail,marks (2*m+k) ++ r,[]⟩ (3*m+2) := by
  induction m generalizing k with
  | zero =>
    rw [Nat.mul_zero,Nat.zero_add]
    exact step (i := .pop false 0 11 9) rfl rfl (step (i := .push false false 13) rfl rfl stop)
  | succ m ih =>
    rw [show 3*(m+1)+2 = 3*m+2+3 by omega,show 2*(m+1)+k = 2*m+(k+2) by omega]
    refine step (i := .pop false 0 11 9) rfl rfl ?_
    refine step (i := .push true true 12) rfl rfl ?_
    exact step (i := .push true true 8) rfl rfl (ih (k+2))

private theorem restore (m k : ℕ) (r : Bits) :
    Steps (front++q) ⟨13,pile k tail,pile m r,[]⟩
      ⟨5,pile (m+k) tail,r,[]⟩ (2*m+1) := by
  induction m generalizing k with
  | zero =>
    rw [Nat.zero_add]
    exact step (i := .pop true 0 5 15) rfl rfl stop
  | succ m ih =>
    rw [show 2*(m+1)+1 = 2*m+1+2 by omega,show m+1+k = m+(k+1) by omega]
    refine step (i := .pop true 0 5 15) rfl rfl ?_
    exact step (i := .push false true 13) rfl rfl (ih (k+1))

private theorem digit (b : Bool) (m : ℕ) (r : Bits) :
    Steps (front++q) ⟨5,pile m tail,b::r,[]⟩ ⟨5,pile (Nat.bit b m) tail,r,[]⟩
      (7*m+5+3*b.toNat) := by
  cases b
  · rw [show Nat.bit false m = 2*m+0 by simp [Nat.bit],
      show 7*m+5+3*false.toNat = 3*m+2+(2*(2*m+0)+1)+2 by simp; omega]
    refine step (i := .pop true 14 6 7) rfl rfl ?_
    refine step (i := .push true false 8) rfl rfl ?_
    exact join (double q tail m 0 (false::r)) (restore q tail _ 0 r)
  · rw [show Nat.bit true m = 2*m+1 by simp [Nat.bit],
      show 7*m+5+3*true.toNat = 3*m+2+(2*(2*m+1)+1)+3 by simp; omega]
    refine step (i := .pop true 14 6 7) rfl rfl ?_
    refine step (i := .push true false 10) rfl rfl ?_
    refine step (i := .push true true 8) rfl rfl ?_
    exact join (double q tail m 1 (false::r)) (restore q tail _ 0 r)

theorem expand (m : ℕ) (r : Bits) :
    ∃ c, (∀ tail, Steps (front++q) ⟨5,pile 0 tail,m.bits.reverse ++ r,[]⟩
      ⟨5,pile m tail,r,[]⟩ c) ∧ c ≤ 12*m := by
  induction m using Nat.binaryRec' generalizing r with
  | zero => exact ⟨0,fun _ ↦ stop,le_rfl⟩
  | bit b m h ih =>
    obtain ⟨c,hc,hb⟩ := ih (b::r)
    rw [Nat.bits_append_bit m b h,List.reverse_cons,List.append_assoc,List.singleton_append]
    refine ⟨_,fun tail ↦ join (hc tail) (digit q tail b m r),?_⟩
    cases b <;> simp [Nat.bit] at * <;> omega

theorem transfer (m k : ℕ) :
    Steps (front++q) ⟨14,pile m tail,marks k,[]⟩
      ⟨18,tail,false::marks (m+k),[]⟩ (2*m+2) := by
  induction m generalizing k with
  | zero =>
    rw [Nat.zero_add]
    exact step (i := .pop false 0 16 17) rfl rfl (step (i := .push true false 18) rfl rfl stop)
  | succ m ih =>
    rw [show 2*(m+1)+2 = 2*m+2+2 by omega,show m+1+k = m+(k+1) by omega]
    refine step (i := .pop false 0 16 17) rfl rfl ?_
    exact step (i := .push true true 14) rfl rfl (ih (k+1))

theorem rows (m : ℕ) :
    ∃ t, (∀ tail, Steps (front++q) ⟨0,natural m ++ tail,[],[]⟩ ⟨18,tail,false::marks m,[]⟩ t) ∧
      3*m.size+5 ≤ t ∧ t ≤ 3*m.size+14*m+5 := by
  obtain ⟨c,hc,hl⟩ := expand q m []
  refine ⟨3*m.bits.length+2+(c+(2*m+2+1)),?_,by rw [Nat.size_eq_bits_len];omega⟩
  intro tail
  rw [natural,List.append_assoc,List.singleton_append]
  exact join (gather q m.bits tail []) (join (hc tail)
    (step (i := .pop true 14 6 7) rfl rfl (transfer q tail m 0)))

theorem columns (xs r : Bits) :
    Steps (front++q) ⟨18,field xs ++ (false::tail),r,[]⟩
      ⟨26,tail,field xs.reverse ++ r,[]⟩ (4*xs.length+1) := by
  induction xs generalizing r with
  | nil => exact step (i := .pop false 0 26 19) rfl rfl stop
  | cons b xs ih =>
    have he : field (b::xs).reverse ++ r = field xs.reverse ++ (true::b::r) := by
      simp [field,List.reverse_cons,List.append_assoc]
    rw [he,List.length_cons,show 4*(xs.length+1)+1 = 4*xs.length+1+4 by omega]
    refine step (i := .pop false 0 26 19) rfl rfl ?_
    cases b
    · refine step (i := .pop false 0 20 21) rfl rfl ?_
      exact step (i := .push true false 22) rfl rfl (step (i := .push true true 18) rfl rfl (ih _))
    · refine step (i := .pop false 0 20 21) rfl rfl ?_
      exact step (i := .push true true 22) rfl rfl (step (i := .push true true 18) rfl rfl (ih _))

end FlatnessBits.RawRecord

namespace FlatnessBits.RawRecord
open ProgramChain (shift move)
variable {k n : ℕ}

def base : ℕ → ℕ
  | 0 => 26
  | n+1 => base n + (3+5*(n+1))

def slot (n j : ℕ) := base n + 3 + 5*j
def enter (n : ℕ) : ℕ → ℕ
  | 0 => base n+2
  | j+1 => slot n j

def cell (n j : ℕ) : Program :=
  let a := slot n j
  [.pop false 0 (a+1) (a+1),
   .pop false 0 (a+3) (a+2), .pop false 0 (a+1) (a+1),
   .pop false 0 (enter n j) (a+4), .pop false 0 (a+3) (a+3)]

def cells (n : ℕ) : ℕ → Program
  | 0 => []
  | j+1 => cells n j ++ cell n j

def jump (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => base (k+1)+3*i

def skipCell (k i : ℕ) : Program :=
  let a := jump k (i+1)
  [.pop false 0 (a+1) (a+1),.pop false 0 (jump k i) (a+2),.pop false 0 (a+1) (a+1)]

def skips (k : ℕ) : ℕ → Program
  | 0 => []
  | i+1 => skips k i ++ skipCell k i

def exit (scan : Bool) (k n : ℕ) :=
  if scan then
    if n = 0 then 25 else jump k (PathSlice.count n k+1)
  else base (k+1) + FrameCursor.entry (PathSlice.count n k)

variable (scan : Bool)
def head (scan : Bool) (k n : ℕ) : Program :=
  [.pop true 0 (base n+2) (base n+1),
   .pop true 0 (base (2*n)) (base (2*n+1)),
   .pop true (exit scan k n) 0 (enter n (n+1))]
def blocks (scan : Bool) (k : ℕ) : ℕ → Program
  | 0 => []
  | n+1 => blocks scan k n ++ (head scan k n ++ cells n (n+1))
def pre (scan : Bool) (k : ℕ) := front ++ blocks scan k (k+1)
def extra (scan : Bool) (k : ℕ) :=
  if scan then skips k (PathSlice.count 0 k+1)
  else (FrameCursor.table k).map (shift (pre false k).length)
def code (scan : Bool) (k : ℕ) := pre scan k ++ extra scan k

theorem cells_len (n j : ℕ) : (cells n j).length = 5*j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [cells,List.length_append,ih,show (cell n j).length = 5 from rfl];omega

theorem blocks_len (scan : Bool) (k n : ℕ) : 26 + (blocks scan k n).length = base n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [blocks,List.length_append,List.length_append,show (head scan k n).length = 3 from rfl,
      cells_len,← Nat.add_assoc,ih,base]

theorem pre_len (scan : Bool) (k : ℕ) : (pre scan k).length = base (k+1) := by
  rw [pre,List.length_append,show front.length = 26 from rfl,blocks_len]

theorem closed (n : ℕ) : 2*base n = 52+11*n+5*n^2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [base,Nat.mul_add,ih];ring

theorem code_len (k : ℕ) :
    (code false k).length ≤ base (k+1) + (8+3*k^3) := by
  simp only [code,extra,Bool.false_eq_true,if_false,List.length_append,List.length_map,pre_len]
  exact Nat.add_le_add_left (FrameCursor.size _) _

theorem grow {p q : Program} {j : ℕ} {i : Instr} (h : p[j]? = some i) :
    (p++q)[j]? = some i := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose]
  exact h

theorem offset {p q : Program} {j : ℕ} {i : Instr} (h : q[j]? = some i) :
    (p++q)[p.length+j]? = some i := by
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left];exact h

theorem get_blockWith (continuation : Program) (hn : n ≤ k) {j : ℕ} {i : Instr}
    (h : (head scan k n ++ cells n (n+1))[j]? = some i) :
    (pre scan k ++ continuation)[base n+j]? = some i := by
  have H : ∀ l, n < l → (front ++ blocks scan k l)[base n+j]? = some i := by
    intro l hl
    induction hl with
    | refl =>
      rw [blocks,← List.append_assoc,← blocks_len scan k n,
        ← show (front++blocks scan k n).length = 26+(blocks scan k n).length from List.length_append]
      exact offset h
    | step _ ih =>
      rw [blocks,← List.append_assoc]
      exact grow ih
  exact grow (H _ (Nat.lt_succ_of_le hn))

theorem get_block (hn : n ≤ k) {j : ℕ} {i : Instr}
    (h : (head scan k n ++ cells n (n+1))[j]? = some i) :
    (code scan k)[base n+j]? = some i :=
  get_blockWith scan (extra scan k) hn h

theorem get_headWith (continuation : Program) (hn : n ≤ k) {j : ℕ} {i : Instr}
    (h : (head scan k n)[j]? = some i) : (pre scan k ++ continuation)[base n+j]? = some i :=
  get_blockWith scan continuation hn (grow h)

theorem get_head (hn : n ≤ k) {j : ℕ} {i : Instr}
    (h : (head scan k n)[j]? = some i) : (code scan k)[base n+j]? = some i :=
  get_headWith scan (extra scan k) hn h

theorem get_cellWith (continuation : Program) (hn : n ≤ k) {j : ℕ} (hj : j ≤ n) {l : ℕ} {i : Instr}
    (h : (cell n j)[l]? = some i) : (pre scan k ++ continuation)[slot n j+l]? = some i := by
  have H : ∀ a, j < a → (cells n a)[5*j+l]? = some i := by
    intro a ha
    induction ha with
    | refl => rw [cells,← cells_len n j];exact offset h
    | step _ ih => rw [cells];exact grow ih
  rw [slot,Nat.add_assoc,Nat.add_assoc]
  exact get_blockWith scan continuation hn (offset (H _ (Nat.lt_succ_of_le hj)))

theorem get_cell (hn : n ≤ k) {j : ℕ} (hj : j ≤ n) {l : ℕ} {i : Instr}
    (h : (cell n j)[l]? = some i) : (code scan k)[slot n j+l]? = some i :=
  get_cellWith scan (extra scan k) hn hj h

end FlatnessBits.RawRecord

namespace FlatnessBits.RawRecord
variable {k n : ℕ} (scan : Bool)

theorem choose_widthWith (continuation : Program) (hn : n ≤ k) (xs ys : Bits) :
    Steps (pre scan k ++ continuation) ⟨26,xs,field n.bits.reverse ++ ys,[]⟩
      ⟨base n,xs,ys,[]⟩ (2*n.bits.length) := by
  induction n using Nat.binaryRec' generalizing ys with
  | zero => exact stop
  | bit b n hb ih =>
    have he : Nat.bit b n = 2*n + if b then 1 else 0 := by cases b <;> simp [Nat.bit]
    have hl : n ≤ k := by omega
    have ht : field (b::n.bits).reverse ++ ys = field n.bits.reverse ++ (true::b::ys) := by
      simp [field,List.reverse_cons,List.append_assoc]
    rw [Nat.bits_append_bit n b hb,ht,List.length_cons,Nat.mul_succ]
    refine join (ih hl _) ?_
    refine step (u := ⟨base n+1,xs,b::ys,[]⟩) (i := .pop true 0 (base n+2) (base n+1)) (get_headWith scan continuation hl (j:=0) rfl) rfl ?_
    cases b
    · rw [he,if_neg (by decide : ¬ false = true),Nat.add_zero]
      exact step (i := .pop true 0 (base (2*n)) (base (2*n+1))) (get_headWith scan continuation hl (j:=1) rfl) rfl stop
    · rw [he,if_pos rfl]
      exact step (i := .pop true 0 (base (2*n)) (base (2*n+1))) (get_headWith scan continuation hl (j:=1) rfl) rfl stop

theorem choose_width (hn : n ≤ k) (xs ys : Bits) :
    Steps (code scan k) ⟨26,xs,field n.bits.reverse ++ ys,[]⟩
      ⟨base n,xs,ys,[]⟩ (2*n.bits.length) :=
  choose_widthWith scan (extra scan k) hn xs ys

theorem headerWith (continuation : Program) (m : ℕ) (hn : n ≤ k) :
    ∃ t, (∀ tail, Steps (pre scan k ++ continuation) ⟨0,natural m ++ (natural n ++ tail),[],[]⟩
        ⟨base n+2,tail,marks m,[]⟩ t) ∧ 3*m.size+6*n.size+7 ≤ t ∧ t ≤ 3*m.size+14*m+6*n.size+7 := by
  let q := blocks scan k (k+1) ++ continuation
  have hc : pre scan k ++ continuation = front ++ q := List.append_assoc _ _ _
  obtain ⟨t,hr,hl,hb⟩ := rows q m
  refine ⟨t+(4*n.bits.length+1+(2*n.bits.length+1)),?_,by simp only [Nat.size_eq_bits_len];omega⟩
  intro tail
  have ht := hr (natural n ++ tail)
  have hv := columns q tail n.bits (false::marks m)
  rw [← hc] at ht hv
  rw [show natural n ++ tail = field n.bits ++ (false::tail) by
    rw [natural,List.append_assoc,List.singleton_append];rfl] at ht
  have hs := join ht (join hv (join (choose_widthWith scan continuation hn tail (false::marks m))
    (step (i := .pop true 0 (base n+2) (base n+1)) (get_headWith scan continuation hn (j:=0) rfl) rfl stop)))
  rw [show natural n ++ tail = field n.bits ++ (false::tail) by
    rw [natural,List.append_assoc,List.singleton_append];rfl]
  exact hs

theorem header (m : ℕ) (hn : n ≤ k) :
    ∃ t, (∀ tail, Steps (code scan k) ⟨0,natural m ++ (natural n ++ tail),[],[]⟩
        ⟨base n+2,tail,marks m,[]⟩ t) ∧ 3*m.size+6*n.size+7 ≤ t ∧ t ≤ 3*m.size+14*m+6*n.size+7 :=
  headerWith scan (extra scan k) m hn

theorem skip_nat {p : Program} {a d : ℕ}
    (ha : p[a]? = some (.pop false 0 d (a+1)))
    (hu : p[a+1]? = some (.pop false 0 a a))
    (xs tail r : Bits) :
    Steps p ⟨a,field xs ++ (false::tail),r,[]⟩ ⟨d,tail,r,[]⟩ (2*xs.length+1) := by
  induction xs with
  | nil => exact step ha rfl stop
  | cons b xs ih =>
    rw [List.length_cons,show 2*(xs.length+1)+1 = 2*xs.length+1+2 by omega]
    refine step ha rfl ?_
    cases b <;> exact step hu rfl ih

theorem skip_num {p : Program} {a d : ℕ}
    (ha : p[a]? = some (.pop false 0 d (a+1)))
    (hu : p[a+1]? = some (.pop false 0 a a))
    (x : ℕ) (tail r : Bits) :
    Steps p ⟨a,natural x ++ tail,r,[]⟩ ⟨d,tail,r,[]⟩ (natural x).length := by
  rw [natural_length,natural,List.append_assoc,List.singleton_append,← Nat.size_eq_bits_len]
  exact skip_nat ha hu _ _ _

theorem skip_ratWith (continuation : Program) (hn : n ≤ k) {j : ℕ} (hj : j ≤ n) (v : ℚ) (tail r : Bits) :
    Steps (pre scan k ++ continuation) ⟨enter n (j+1),rational v ++ tail,r,[]⟩
      ⟨enter n j,tail,r,[]⟩ (rational v).length := by
  let a := slot n j
  have g := skip_num (p:=pre scan k ++ continuation) (a:=a+1) (d:=a+3) (get_cellWith scan continuation hn hj (l:=1) rfl)
    (get_cellWith scan continuation hn hj (l:=2) rfl) v.num.natAbs (natural v.den ++ tail) r
  have h := skip_num (p:=pre scan k ++ continuation) (a:=a+3) (d:=enter n j) (get_cellWith scan continuation hn hj (l:=3) rfl)
    (get_cellWith scan continuation hn hj (l:=4) rfl) v.den tail r
  rw [rational,integer,List.append_assoc,List.cons_append,List.length_append,List.length_cons,
    Nat.add_right_comm]
  generalize decide (v.num < 0) = b
  cases b <;> exact step (i := .pop false 0 (a+1) (a+1)) (get_cellWith scan continuation hn hj (l:=0) rfl) rfl (join g h)

theorem skip_rat (hn : n ≤ k) {j : ℕ} (hj : j ≤ n) (v : ℚ) (tail r : Bits) :
    Steps (code scan k) ⟨enter n (j+1),rational v ++ tail,r,[]⟩
      ⟨enter n j,tail,r,[]⟩ (rational v).length :=
  skip_ratWith scan (extra scan k) hn hj v tail r

end FlatnessBits.RawRecord

namespace FlatnessBits.RawRecord
open SystemReader
variable {k n : ℕ} (scan : Bool)

theorem batchWith (continuation : Program) (hn : n ≤ k) (vs : List ℚ) (h : vs.length ≤ n+1) (tail r : Bits) :
    Steps (pre scan k ++ continuation) ⟨enter n vs.length,vs.flatMap rational ++ tail,r,[]⟩
      ⟨base n+2,tail,r,[]⟩ (vs.flatMap rational).length := by
  induction vs with
  | nil => exact stop
  | cons a vs ih =>
    rw [List.length_cons] at h
    rw [List.length_cons,List.flatMap_cons,List.length_append,List.append_assoc]
    exact join (skip_ratWith scan continuation hn (by omega) a _ _) (ih (by omega))

theorem batch (hn : n ≤ k) (vs : List ℚ) (h : vs.length ≤ n+1) (tail r : Bits) :
    Steps (code scan k) ⟨enter n vs.length,vs.flatMap rational ++ tail,r,[]⟩
      ⟨base n+2,tail,r,[]⟩ (vs.flatMap rational).length :=
  batchWith scan (extra scan k) hn vs h tail r

/-- Only the total count is used. The right-hand side follows all
matrix entries, so a group of n+1 is not generally one matrix row. -/
theorem consumeWith (continuation : Program) (hn : n ≤ k) (m : ℕ) (vs : List ℚ) (h : vs.length = (n+1)*m) (tail : Bits) :
    Steps (pre scan k ++ continuation) ⟨base n+2,vs.flatMap rational ++ tail,marks m,[]⟩
      ⟨exit scan k n,tail,[],[]⟩ ((vs.flatMap rational).length + m + 1) := by
  induction m generalizing vs with
  | zero =>
    rw [Nat.mul_zero] at h
    obtain rfl := List.length_eq_zero_iff.mp h
    exact step (i := .pop true (exit scan k n) 0 (enter n (n+1))) (get_headWith scan continuation hn (j:=2) rfl) rfl stop
  | succ m ih =>
    rw [Nat.mul_succ] at h
    let u := vs.take (n+1)
    let v := vs.drop (n+1)
    have hu : u.length = n+1 := by simp only [u,List.length_take];omega
    have hv : v.length = (n+1)*m := by simp only [v,List.length_drop];omega
    have hg := batchWith scan continuation hn u hu.le (v.flatMap rational ++ tail) (marks m)
    rw [hu] at hg
    have he : vs.flatMap rational = u.flatMap rational ++ v.flatMap rational := by
      rw [← List.flatMap_append,show u++v = vs from List.take_append_drop _ _]
    rw [he,List.append_assoc,List.length_append,
      show ∀ x y : ℕ, x+y+(m+1)+1 = x+(y+m+1)+1 by intros;omega]
    exact step (i := .pop true (exit scan k n) 0 (enter n (n+1))) (get_headWith scan continuation hn (j:=2) rfl) rfl
      (join hg (ih v hv))

theorem consume (hn : n ≤ k) (m : ℕ) (vs : List ℚ) (h : vs.length = (n+1)*m) (tail : Bits) :
    Steps (code scan k) ⟨base n+2,vs.flatMap rational ++ tail,marks m,[]⟩
      ⟨exit scan k n,tail,[],[]⟩ ((vs.flatMap rational).length + m + 1) :=
  consumeWith scan (extra scan k) hn m vs h tail

def values (s : Input) := (List.ofFn fun i ↦ s.A i).flatMap (fun a ↦ List.ofFn a) ++ List.ofFn s.b

theorem count (s : Input) : (values s).length = (s.n+1)*s.m := by
  have aux (xs : List (Fin s.n → ℚ)) :
      (xs.flatMap fun a ↦ List.ofFn a).length = s.n * xs.length := by
    induction xs with
    | nil => simp
    | cons a l ih => rw [List.flatMap_cons,List.length_append,List.length_ofFn,ih,
        List.length_cons,Nat.mul_succ,Nat.add_comm]
  rw [values,List.length_append,aux,List.length_ofFn,List.length_ofFn,Nat.add_mul,Nat.one_mul]

theorem fields (s : Input) :
    s.encode = natural s.m ++ (natural s.n ++ (values s).flatMap rational) := by
  simp only [Input.encode,system,values,List.flatMap_append,List.flatMap_assoc,rationals,
    List.append_assoc]
  rfl

/-- The system reader stops at a dimension-dependent program counter without touching the appended instructions. -/
theorem system_skipWith (continuation : Program) (s : Input) (hn : s.n ≤ k) :
    ∃ t, (∀ tail, Steps (pre scan k ++ continuation) ⟨0,s.encode ++ tail,[],[]⟩ ⟨exit scan k s.n,tail,[],[]⟩ t) ∧
      s.encode.length ≤ t ∧ t ≤ 16*s.encode.length := by
  obtain ⟨t,ht,hl,hb⟩ := headerWith scan continuation s.m hn
  have hm : s.m + 2*s.m.size + 2*s.n.size + 2 ≤ s.encode.length := by
    rw [Input.encode,system_length];omega
  refine ⟨t+((values s).flatMap rational).length + s.m + 1,?_,?_⟩
  · intro tail
    rw [fields,List.append_assoc,List.append_assoc]
    simpa only [Nat.add_assoc] using join (ht _) (consumeWith scan continuation hn s.m _ (count s) tail)
  · rw [fields,List.length_append,List.length_append,natural_length,natural_length] at hm
    rw [fields,List.length_append,List.length_append,natural_length,natural_length]
    omega

theorem system_skip (s : Input) (hn : s.n ≤ k) :
    ∃ t, (∀ tail, Steps (code scan k) ⟨0,s.encode ++ tail,[],[]⟩ ⟨exit scan k s.n,tail,[],[]⟩ t) ∧
      s.encode.length ≤ t ∧ t ≤ 16*s.encode.length :=
  system_skipWith scan (extra scan k) s hn

end FlatnessBits.RawRecord

namespace FlatnessBits.RawRecord
open LiftPath ResidualStorage ReadDigits Polynomial
open FrameCursor (word debit)
variable {k : ℕ}

theorem suffix (r : Residual k) (tail : Bits) :
    trace (code false k) (debit r.path r.ellipsoid)
        ⟨exit false k r.s.n,ResidualPath.encode r.path ++ (ResidualFrame.pack r.ellipsoid ++ tail),[],[]⟩ =
      some (word r.ellipsoid,tail,debit r.path r.ellipsoid) := by
  have h := QueueBoot.relocated (pre false k) (FrameCursor.table k)
    (FrameCursor.state (FrameCursor.entry (PathSlice.count r.s.n k))
      (ResidualPath.encode r.path ++ (ResidualFrame.pack r.ellipsoid ++ tail)))
    (debit r.path r.ellipsoid)
  rw [FrameCursor.uniform] at h
  simp only [ProgramChain.move,FrameCursor.state,pre_len] at h
  simpa only [code,extra,pre_len,exit,Bool.false_eq_true,if_false] using h

theorem machine (r : Residual k) :
    ∃ t, (∀ tail, trace (code false k) t ⟨0,record r ++ tail,[],[]⟩ =
      some (word r.ellipsoid,tail,t)) ∧ (record r).length < t ∧ t ≤ 16*(record r).length := by
  obtain ⟨c,hc,hl,hu⟩ := system_skip false r.s r.path.dimension
  refine ⟨debit r.path r.ellipsoid+c,?_,?_⟩
  · intro tail
    rw [record,List.append_assoc,List.append_assoc]
    exact hc _ (keep _) (suffix r tail)
  · rw [record,List.length_append,List.length_append,ResidualPath.length,ResidualFrame.length,FrameCursor.debit]
    omega

noncomputable def solver (k : ℕ) : Solver := ⟨code false k,16*X⟩

theorem execution (r : Residual k) :
    ∃ t, (record r).length < t ∧ t ≤ 16*(record r).length ∧
      ∀ tail, FlatnessBits.run (solver k).code (record r ++ tail)
        ((solver k).bound.eval (record r ++ tail).length) = some (word r.ellipsoid,t) := by
  obtain ⟨t,ht,hl,hu⟩ := machine r
  refine ⟨t,hl,hu,?_⟩
  intro tail
  have he := ht tail
  have hr : FlatnessBits.run (code false k) (record r ++ tail) t = some (word r.ellipsoid,t) := by
    rw [FlatnessBits.run,← ReadDigits.projection,he];rfl
  apply run_mono hr
  simp only [solver,eval_mul,eval_ofNat,eval_X,List.length_append]
  omega

theorem produces (r : Residual k) (tail : Bits) :
    (solver k).Produces (record r ++ tail) (word r.ellipsoid) := by
  obtain ⟨t,_,_,ht⟩ := execution r
  exact ⟨t,ht tail⟩

theorem terminates {xs : Bits} (h : FrameCursor.Prefix k xs) :
    TotalRun.Terminates (code false k) ⟨0,xs,[],[]⟩ := by
  obtain ⟨r,tail,rfl⟩ := h
  obtain ⟨t,ht,_,_⟩ := machine r
  exact ⟨t,by rw [← ReadDigits.projection,ht];rfl⟩

def read (k : ℕ) (xs : Bits) (h : FrameCursor.Prefix k xs) : Option Bits × Bits × ℕ :=
  let (zs,tail,t) := FrameCursor.follow _ _ (terminates h)
  (if zs.headD false then some zs.tail else none,tail,t)

theorem exact (r : Residual k) :
    ∃ t, (∀ tail (h : FrameCursor.Prefix k (record r ++ tail)),
      read k (record r ++ tail) h = (r.ellipsoid,tail,t)) ∧
      (record r).length < t ∧ t ≤ 16*(record r).length := by
  obtain ⟨t,ht,hl,hu⟩ := machine r
  refine ⟨t,?_,hl,hu⟩
  intro tail h
  rw [read,FrameCursor.agrees _ (ht tail)]
  cases r.ellipsoid <;> rfl

end FlatnessBits.RawRecord
