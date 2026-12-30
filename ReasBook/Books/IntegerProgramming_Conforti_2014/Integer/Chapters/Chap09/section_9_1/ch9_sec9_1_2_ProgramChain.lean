/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_theorem_9_7.Algorithm

/-! Sequential execution on the original two stacks. The left stack is
unchanged at source instruction boundaries. The right stack stores tagged
data, a zero delimiter and the pending output in reverse order. -/
namespace FlatnessBits.ProgramChain

def shift (a : ℕ) : Instr → Instr
  | .push r b k => .push r b (a+k)
  | .pop r e z o => .pop r (a+e) (a+z) (a+o)
  | .emit b k => .emit b (a+k)
  | .halt => .halt

def move (a : ℕ) (s : Config) : Config := {s with pc := a+s.pc}

theorem shift_step (a : ℕ) (s : Config) (i : Instr) :
    advance (move a s) (shift a i) = (advance s i).map (move a) := by
  cases i with
  | halt | emit => rfl
  | push r b k => cases r <;> rfl
  | pop r e z o =>
    cases r
    · cases hl : s.left with
      | nil => simp [move,shift,advance,hl]
      | cons b bs => cases b <;> simp [move,shift,advance,hl]
    · cases hr : s.right with
      | nil => simp [move,shift,advance,hr]
      | cons b bs => cases b <;> simp [move,shift,advance,hr]

theorem relocated (pre q : Program) (s : Config) (f : ℕ) :
    execute (pre ++ q.map (shift pre.length)) f (move pre.length s) =
      execute q f s := by
  induction f generalizing s with
  | zero => rfl
  | succ f ih =>
    have get : (pre ++ q.map (shift pre.length))[(move pre.length s).pc]? =
        q[s.pc]?.map (shift pre.length) := by
      simp only [move,List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left,List.getElem?_map]
    rw [execute,execute,get]
    cases hx : q[s.pc]? with
    | none => rfl
    | some i =>
      simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,shift_step]
      cases h : advance s i with
      | none => rfl
      | some s' => simp only [Option.map_some,ih]

def base (i : ℕ) := 1 + 13*i

def cell (a exit : ℕ) : Instr → ℕ → Instr
  | .push false b k, _ => .push false b (base k)
  | .push true b _, 0 => .push true b (a+1)
  | .push true _ k, _ => .push true true (base k)
  | .pop false e z o, _ => .pop false (base e) (base z) (base o)
  | .pop true _ _ _, 0 => .pop true a (a+1) (a+2)
  | .pop true e _ _, 1 => .push true false (base e)
  | .pop true _ z o, _ => .pop true a (base z) (base o)
  | .emit _ _, 0 => .push false false (a+1)
  | .emit _ _, 1 => .pop true a (a+6) (a+2)
  | .emit _ _, 2 => .pop true a (a+3) (a+4)
  | .emit _ _, 3 => .push false false (a+5)
  | .emit _ _, 4 => .push false true (a+5)
  | .emit _ _, 5 => .push false true (a+1)
  | .emit b _, 6 => .push true b (a+7)
  | .emit _ _, 7 => .push true false (a+8)
  | .emit _ k, 8 => .pop false a (base k) (a+9)
  | .emit _ _, 9 => .pop false a (a+10) (a+11)
  | .emit _ _, 10 => .push true false (a+12)
  | .emit _ _, 11 => .push true true (a+12)
  | .emit _ _, _ => .push true true (a+8)
  | .halt, 0 => .pop false (a+1) a a
  | .halt, 1 => .pop true a (a+3) (a+2)
  | .halt, 2 => .pop true a (a+1) (a+1)
  | .halt, 3 => .pop true exit (a+4) (a+5)
  | .halt, 4 => .push false false (a+3)
  | .halt, _ => .push false true (a+3)

def body (p : Program) : Program :=
  List.ofFn fun j : Fin (13*p.length) ↦
    cell (base (j.val/13)) (base p.length) (p[j.val/13]?.getD .halt) (j.val%13)

def preamble (p : Program) : Program := .push true false (base 0) :: body p

theorem size (p : Program) : (preamble p).length = base p.length := by
  simp only [preamble,body,List.length_cons,List.length_ofFn,base]
  omega

def chain (p q : Program) := preamble p ++ q.map (shift (preamble p).length)

theorem fetch {p : Program} (q : Program) {j : ℕ} {i : Instr} (h : p[j]? = some i)
    (k : ℕ) (hk : k < 13) :
    (chain p q)[base j + k]? = some (cell (base j) (base p.length) i k) := by
  have hj : j < p.length := List.getElem?_eq_some_iff.mp h |>.choose
  have hjk : 13*j+k < 13*p.length := by omega
  have hd : (13*j+k)/13 = j := by omega
  have hm : (13*j+k)%13 = k := by omega
  rw [chain,List.getElem?_append_left (by rw [size]; unfold base; omega),
    show base j+k = (13*j+k)+1 by unfold base; omega,preamble,List.getElem?_cons_succ,
    body,List.getElem?_eq_getElem (by simpa using hjk),List.getElem_ofFn]
  simp only [hd,hm,h,Option.getD_some]

def Steps (p : Program) (s t : Config) (n : ℕ) : Prop :=
  ∀ ⦃f c : ℕ⦄ ⦃o : Bits⦄, execute p f t = some (o,c) →
    execute p (f+n) s = some (o,c+n)

theorem stop {p s} : Steps p s s 0 := by intro f c o h; exact h

theorem step {p : Program} {s u t : Config} {i : Instr} {n : ℕ}
    (hi : p[s.pc]? = some i) (ha : advance s i = some u)
    (h : Steps p u t n) : Steps p s t (n+1) := by
  intro f c o he
  rw [← Nat.add_assoc,execute,hi]
  simp only [Option.bind_eq_bind,Option.bind_some,ha,h he,Nat.add_assoc]
  rfl

theorem join {p s u t n k} (h : Steps p s u n) (g : Steps p u t k) :
    Steps p s t (n+k) := by
  intro f c o he
  rw [Nat.add_comm n k,← Nat.add_assoc,← Nat.add_assoc]
  exact h (g he)

def pack : Bits → Bits → Bits
  | [], v => false :: v
  | b::bs, v => true :: b :: pack bs v

def state (j : ℕ) (l r : Bits) : Config := ⟨j,l,r,[]⟩
def encode (s : Config) := state (base s.pc) s.left (pack s.right s.written)

end FlatnessBits.ProgramChain
