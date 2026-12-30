/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SignedSum

/-! Execute a finite program on one delimited field. Data below the
delimiter is invisible to the source program. After a halt, clear both
working stacks up to the next field, then repeat or copy the suffix. -/
namespace FlatnessBits.FrameMachine
open Binary
open ProgramChain (Steps step stop join)

def addr (j : ℕ) := 10+3*j
def resume (many : Bool) : ℕ := if many then 0 else 7

def header (many : Bool) : Program :=
  [.pop false 3 1 2, .push false false 10, .push false true 10, .halt,
   .pop false 3 6 5, .pop false 3 4 4,
   .pop true (resume many) 6 6,
   .pop false 3 8 9, .emit false 7, .emit true 7]

def cell (tag : Bool) (a : ℕ) : Instr → ℕ → Instr
  | .push true b k, _ => .push true b (addr k)
  | .push false b _, 0 => .push false b (a+1)
  | .push false _ k, _ => .push false true (addr k)
  | .pop true e z o, _ => .pop true (addr e) (addr z) (addr o)
  | .pop false _ _ _, 0 => .pop false 3 (a+1) (a+2)
  | .pop false e _ _, 1 => .push false false (addr e)
  | .pop false _ z o, _ => .pop false 3 (addr z) (addr o)
  | .emit b k, 0 => if tag then .emit true (a+1) else .emit b (addr k)
  | .emit b k, _ => .emit b (addr k)
  | .halt, _ => if tag then .emit false 4 else .push true false 4

def code (many tag : Bool) (p : Program) : Program :=
  header many ++ List.ofFn fun j : Fin (3*p.length) ↦
    cell tag (addr (j.val/3)) (p[j.val/3]?.getD .halt) (j.val%3)

theorem size (many tag : Bool) (p : Program) : (code many tag p).length = addr p.length := by
  rw [code,List.length_append,List.length_ofFn]
  rfl

theorem fetch (many tag : Bool) {p : Program} {j : ℕ} {i : Instr}
    (h : p[j]? = some i) (k : ℕ) (hk : k < 3) :
    (code many tag p)[addr j+k]? = some (cell tag (addr j) i k) := by
  have hj : j < p.length := (List.getElem?_eq_some_iff.mp h).choose
  have hl : (header many).length = 10 := rfl
  have hd : (3*j+k)/3 = j := by omega
  have hm : (3*j+k)%3 = k := by omega
  rw [code,List.getElem?_append_right (by rw [hl]; unfold addr; omega),hl,
    show addr j+k-10 = 3*j+k by unfold addr; omega,
    List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega),List.getElem_ofFn]
  simp only [hd,hm,h,Option.getD_some]

def stamp (tag : Bool) : Bits → Bits
  | [] => []
  | b::bs => if tag then b::true::stamp tag bs else b::stamp tag bs

def output (tag : Bool) (y : Bits) := if tag then frame y else y

theorem stamp_append (tag : Bool) (x y : Bits) :
    stamp tag (x ++ y) = stamp tag x ++ stamp tag y := by
  induction x with
  | nil => rfl
  | cons b x ih => cases tag <;> simp [stamp,ih]

theorem stamp_spec (tag : Bool) (w : Bits) :
    (output tag w.reverse).reverse = if tag then false::stamp tag w else stamp tag w := by
  suffices ∀ y : Bits, (output tag y).reverse =
      if tag then false::stamp tag y.reverse else stamp tag y.reverse by
    simpa only [List.reverse_reverse] using this w.reverse
  intro y
  induction y with
  | nil => cases tag <;> rfl
  | cons b y ih =>
    cases tag <;> simp only [output, Bool.false_eq_true, if_false,if_true,frame,
      List.reverse_cons,stamp_append] at ih ⊢ <;>
      (conv_lhs => rw [ih]) <;> simp [stamp,List.append_assoc]

def embed (tag : Bool) (tail acc : Bits) (s : Config) : Config :=
  ⟨addr s.pc,frame s.left ++ tail,s.right,stamp tag s.written ++ acc⟩

def count (tag : Bool) : Instr → ℕ
  | .push r _ _ | .pop r _ _ _ => if r then 1 else 2
  | .emit _ _ => if tag then 2 else 1
  | .halt => 1

theorem instruction (many tag : Bool) {p : Program} {s t : Config} {i : Instr}
    (tail acc : Bits) (hi : p[s.pc]? = some i) (ha : advance s i = some t) :
    Steps (code many tag p) (embed tag tail acc s) (embed tag tail acc t) (count tag i) := by
  rcases s with ⟨j,l,r,w⟩
  change p[j]? = some i at hi
  have f := fetch many tag hi
  cases i with
  | halt => contradiction
  | emit b k =>
    cases ha
    cases tag
    · exact step (f 0 (by decide)) rfl stop
    · refine step (f 0 (by decide)) rfl ?_
      exact step (f 1 (by decide)) rfl stop
  | push side b k =>
    cases side
    · cases ha
      refine step (f 0 (by decide)) rfl ?_
      exact step (f 1 (by decide)) rfl stop
    · cases ha
      exact step (f 0 (by decide)) rfl stop
  | pop side e z o =>
    cases side
    · cases l with
      | nil =>
        cases ha
        refine step (f 0 (by decide)) rfl ?_
        exact step (f 1 (by decide)) rfl stop
      | cons a l =>
        cases a <;> cases ha <;> refine step (f 0 (by decide)) rfl ?_ <;>
          exact step (f 2 (by decide)) rfl stop
    · cases r with
      | nil => cases ha; exact step (f 0 (by decide)) rfl stop
      | cons a r => cases a <;> cases ha <;> exact step (f 0 (by decide)) rfl stop

end FlatnessBits.FrameMachine
