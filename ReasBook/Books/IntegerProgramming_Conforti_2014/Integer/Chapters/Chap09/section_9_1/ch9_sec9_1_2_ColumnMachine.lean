/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_TableInput

/-! Scan rows of framed, variable-length coefficients. The instruction
table depends on the dimension and the chosen columns only. Each row
uses one counter token. A separate switch controls the right-hand side. -/
namespace FlatnessBits.ColumnMachine
open Binary
open ProgramChain (Steps step stop join)

def addr (i : ℕ) := 8+6*i

def header (d : ℕ) : Program :=
  [.pop false 4 2 1, .push true true 0, .pop false 4 (addr d) 3, .pop false 4 2 2,
   .halt, .pop false 4 6 7, .emit false 5, .emit true 5]

def cell (keep : Bool) (a : ℕ) : ℕ → Instr
  | 0 => if keep then .pop false 4 (a+5) (a+1) else .pop false 4 (a+6) (a+2)
  | 1 => .emit true (a+2)
  | 2 => if keep then .pop false 4 (a+3) (a+4) else .pop false 4 a a
  | 3 => .emit false a
  | 4 => .emit true a
  | _ => .emit false (a+6)

def again (rhs : Bool) : Instr := .pop true (if rhs then 5 else 4) (addr 0) (addr 0)

def body (d : ℕ) (f : ℕ → Bool) : Program :=
  List.ofFn fun j : Fin (6*d) ↦ cell (f (j.val/6)) (addr (j.val/6)) (j.val%6)

def code (d : ℕ) (f : ℕ → Bool) (rhs : Bool) :=
  header d ++ (body d f ++ [again rhs])

variable (d : ℕ) (f : ℕ → Bool) (rhs : Bool)

theorem size : (code d f rhs).length = addr d + 1 := by
  simp only [code,body,List.length_append,List.length_ofFn,show (header d).length = 8 from rfl,
    List.length_singleton,addr,Nat.add_assoc]

theorem fetch {j : ℕ} (h : j < d) (k : ℕ) (hk : k < 6) :
    (code d f rhs)[addr j + k]? = some (cell (f j) (addr j) k) := by
  have hl : (header d).length = 8 := rfl
  have hd : (6*j+k)/6 = j := by omega
  have hm : (6*j+k)%6 = k := by omega
  rw [code,List.getElem?_append_right (by rw [hl]; unfold addr; omega),hl,
    show addr j+k-8 = 6*j+k by unfold addr; omega,body,
    List.getElem?_append_left (by rw [List.length_ofFn]; omega),
    List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega),List.getElem_ofFn,hd,hm]

theorem loop_fetch : (code d f rhs)[addr d]? = some (again rhs) := by
  rw [code,← List.append_assoc,List.getElem?_append_right
    (by rw [List.length_append,body,List.length_ofFn]; exact le_rfl)]
  rw [List.length_append,body,List.length_ofFn,show (header d).length = 8 from rfl,addr,
    Nat.sub_self]
  rfl

theorem tokens (m : ℕ) (r tail : Bits) :
    Steps (code d f rhs) ⟨0,List.replicate m true ++ false::tail,r,[]⟩
      ⟨2,tail,List.replicate m true ++ r,[]⟩ (2*m+1) := by
  induction m generalizing r with
  | zero => exact step (i := .pop false 4 2 1) rfl rfl stop
  | succ m ih =>
    rw [show 2*(m+1)+1 = 2*m+1+2 by omega,
      show List.replicate (m+1) true ++ r = List.replicate m true ++ true::r by
        rw [List.replicate_succ',List.append_assoc,List.singleton_append]]
    refine step (i := .pop false 4 2 1) rfl rfl ?_
    exact step (i := .push true true 0) rfl rfl (ih _)

theorem skip_header (x r tail : Bits) :
    Steps (code d f rhs) ⟨2,frame x ++ tail,r,[]⟩
      ⟨addr d,tail,r,[]⟩ (frame x).length := by
  induction x with
  | nil => exact step (i := .pop false 4 (addr d) 3) rfl rfl stop
  | cons b x ih =>
    rw [frame,List.length_cons,List.length_cons]
    refine step (i := .pop false 4 (addr d) 3) rfl rfl ?_
    cases b <;> exact step (i := .pop false 4 2 2) rfl rfl ih

theorem copy_tail (x acc : Bits) :
    execute (code d f rhs) (2*x.length+2) ⟨5,x,[],acc⟩ =
      some (acc.reverse ++ x,2*x.length+2) := by
  induction x generalizing acc with
  | nil => rw [List.append_nil]; rfl
  | cons b x ih =>
    have h : Steps (code d f rhs) ⟨5,b::x,[],acc⟩ ⟨5,x,[],b::acc⟩ 2 := by
      cases b <;> refine step (i := .pop false 4 6 7) rfl rfl ?_
      · exact step (i := .emit false 5) rfl rfl stop
      · exact step (i := .emit true 5) rfl rfl stop
    rw [List.length_cons,show 2*(x.length+1)+2 = 2*x.length+2+2 by omega]
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using h (ih _)

end FlatnessBits.ColumnMachine
