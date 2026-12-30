/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RowAccess
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_theorem_9_7.Stream

/-! A single pass over a canonical matrix. A unary address on the left
becomes a right-stack loop counter. No conversion to column tables. -/
namespace FlatnessBits.SeekRow
open Binary Stream
open ProgramChain (Steps step stop join)

def addr (j : ℕ) := 7+5*j

def header (n : ℕ) : Program :=
  [.pop false 0 3 1, .pop false 0 0 2, .push true true 0,
   .pop false 0 5 4, .pop false 0 3 3,
   .pop false 0 (addr n) 6, .pop false 0 5 5]

def cell (a : ℕ) : ℕ → Instr
  | 0 => .pop false 0 (a+1) (a+1)
  | 1 => .pop false 0 (a+3) (a+2)
  | 2 => .pop false 0 (a+1) (a+1)
  | 3 => .pop false 0 (a+5) (a+4)
  | _ => .pop false 0 (a+3) (a+3)

def body (n : ℕ) : Program :=
  List.ofFn fun k : Fin (5*n) ↦ cell (addr (k.val/5)) (k.val%5)

def again (n : ℕ) : Instr := .pop true (addr n+1) 0 (addr 0)
def pre (n : ℕ) := header n ++ body n ++ [again n]
def copyQ := copyBit ⊙ₛ copyNat ⊙ₛ copyNat
def block (n : ℕ) := repeatB copyQ n
def code (n : ℕ) := pre n ++ block n (pre n).length ++ [.halt]

theorem size (n : ℕ) : (pre n).length = addr n+1 := by
  simp only [pre,List.length_append,body,List.length_ofFn,show (header n).length = 7 from rfl,
    List.length_singleton,addr]

variable (n : ℕ)

theorem fetch {j : ℕ} (h : j < n) (k : ℕ) (hk : k < 5) :
    (code n)[addr j + k]? = some (cell (addr j) k) := by
  have hl : (header n).length = 7 := rfl
  have hd : (5*j+k)/5 = j := by omega
  have hm : (5*j+k)%5 = k := by omega
  simp only [code,pre,List.append_assoc]
  rw [List.getElem?_append_right (by rw [hl]; unfold addr; omega),hl,
    show addr j+k-7 = 5*j+k by unfold addr; omega,body,
    List.getElem?_append_left (by rw [List.length_ofFn]; omega),
    List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega),List.getElem_ofFn,hd,hm]

theorem loop_fetch : (code n)[addr n]? = some (again n) := by
  have he : (header n ++ body n).length = addr n := by
    rw [List.length_append,body,List.length_ofFn]; rfl
  rw [code,List.append_assoc,pre,List.append_assoc,List.getElem?_append_right (by rw [he]),
    he,Nat.sub_self]
  rfl

theorem load (k : ℕ) (tail r : Bits) :
    Steps (code n) ⟨0,RowAccess.indexed k tail,r,[]⟩
      ⟨3,tail,List.replicate k true ++ r,[]⟩ (3*k+1) := by
  unfold RowAccess.indexed
  induction k generalizing r with
  | zero => exact step (i := .pop false 0 3 1) rfl rfl stop
  | succ k ih =>
    rw [show 3*(k+1)+1 = 3*k+1+3 by omega,
      show List.replicate (k+1) true ++ r = List.replicate k true ++ true::r by
        rw [List.replicate_succ',List.append_assoc,List.singleton_append],List.replicate_succ]
    refine step (i := .pop false 0 3 1) rfl rfl ?_
    refine step (i := .pop false 0 0 2) rfl rfl ?_
    exact step (i := .push true true 0) rfl rfl (ih _)

theorem skipFrame {a b c : ℕ}
    (h : (code n)[a]? = some (.pop false 0 c b))
    (g : (code n)[b]? = some (.pop false 0 a a)) (x tail r : Bits) :
    Steps (code n) ⟨a,frame x ++ tail,r,[]⟩ ⟨c,tail,r,[]⟩ (frame x).length := by
  induction x with
  | nil => exact step h rfl stop
  | cons d x ih =>
    rw [frame,List.length_cons,List.length_cons]
    refine step h rfl ?_
    cases d <;> exact step g rfl ih

theorem headers (m : ℕ) (tail r : Bits) :
    Steps (code n) ⟨3,natural m ++ natural n ++ tail,r,[]⟩
      ⟨addr n,tail,r,[]⟩ ((natural m).length+(natural n).length) := by
  rw [FramePair.natural_frame,FramePair.natural_frame,List.append_assoc]
  exact join (skipFrame n (a:=3) (b:=4) (c:=5) rfl rfl _ _ _)
    (skipFrame n (b:=6) rfl rfl _ _ _)

theorem field {j : ℕ} (hj : j < n) (q : ℚ) (tail r : Bits) :
    Steps (code n) ⟨addr j,rational q ++ tail,r,[]⟩
      ⟨addr (j+1),tail,r,[]⟩ (rational q).length := by
  have g := fetch n hj
  rw [rational,integer,FramePair.natural_frame,FramePair.natural_frame,
    List.length_append,List.length_cons,List.cons_append,List.cons_append,
    List.append_assoc,show addr (j+1) = addr j+5 by unfold addr; omega]
  rw [Nat.succ_add]
  have h := join (skipFrame n (a:=addr j+1) (b:=addr j+2) (c:=addr j+3)
    (g 1 (by decide)) (g 2 (by decide)) q.num.natAbs.bits (frame q.den.bits ++ tail) r)
    (skipFrame n (b:=addr j+4) (c:=addr j+5) (g 3 (by decide)) (g 4 (by decide))
      q.den.bits tail r)
  cases decide (q.num < 0) <;> exact step (g 0 (by decide)) rfl h

end FlatnessBits.SeekRow
