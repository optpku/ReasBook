/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ChainSolver
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordMagnitude
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_EmitNatural

/-! Branch on the high bit of a little-endian word, restore the argument,
emit the sign and execute the selected finite continuation. -/
namespace FlatnessBits.SignBranch
open ProgramChain Binary

def header (n : ℕ) : Program :=
  [.pop false 3 1 2, .push true false 0, .push true true 0,
   .pop true 4 5 6, .emit false 14, .push false false 7, .push false true 10,
   .pop true 4 8 9, .push false false 7, .push false true 7,
   .pop true 13 11 12, .push false false 10, .push false true 10,
   .emit true (14+n)]

def code (p q : Program) := header p.length ++ p.map (shift 14) ++ q.map (shift (14+p.length))

def prefixed (u : Bits) (s : Config) := {s with written := s.written ++ u}

theorem advance_prefix (u : Bits) (s : Config) (i : Instr) :
    advance (prefixed u s) i = (advance s i).map (prefixed u) := by
  cases i with
  | halt | emit => rfl
  | push side | pop side => cases side <;> rfl

theorem write_prefix {p : Program} (u : Bits) {f t : ℕ} {s : Config} {x : Bits}
    (h : execute p f s = some (x, t)) :
    execute p f (prefixed u s) = some (u.reverse ++ x,t) := by
  induction f generalizing s t x with
  | zero => contradiction
  | succ f ih =>
    cases hi : p[s.pc]? with
    | none => simp [execute,hi] at h
    | some i =>
      have hf : p[(prefixed u s).pc]? = some i := hi
      rw [execute,hf]
      simp only [execute,hi,Option.bind_eq_bind,Option.bind_some] at h
      simp only [Option.bind_eq_bind,Option.bind_some,advance_prefix]
      cases ha : advance s i with
      | none =>
        simp only [ha,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        simp [prefixed]
      | some v =>
        cases hv : execute p f v with
        | none => simp [ha,hv] at h
        | some z =>
          obtain ⟨y,k⟩ := z
          simp only [ha,hv,Option.bind_some,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
          obtain ⟨rfl,rfl⟩ := h
          simp [ih hv]

theorem append {p : Program} (q : Program) {f t : ℕ} {s : Config} {x : Bits}
    (h : execute p f s = some (x, t)) : execute (p ++ q) f s = some (x,t) := by
  induction f generalizing s t x with
  | zero => contradiction
  | succ f ih =>
    cases hi : p[s.pc]? with
    | none => simp [execute,hi] at h
    | some i =>
      have hf := List.getElem?_eq_some_iff.mp hi |>.choose
      rw [execute,List.getElem?_append_left hf,hi]
      cases ha : advance s i with
      | none => simpa [execute,hi,ha] using h
      | some v =>
        cases hv : execute p f v with
        | none => simp [execute,hi,ha,hv] at h
        | some z =>
          obtain ⟨y,k⟩ := z
          simpa [execute,hi,ha,hv,ih hv] using h

variable (p q : Program)

def dest (p : Program) (b : Bool) (l : Bits) : Config :=
  ⟨if b then 14+p.length else 14,l,[],[b]⟩

theorem gather (l r : Bits) : Steps (code p q) (state 0 l r)
    (state 3 [] (l.reverse ++ r)) (2*l.length+1) := by
  induction l generalizing r with
  | nil => exact step (i := .pop false 3 1 2) rfl rfl stop
  | cons b l ih =>
    rw [List.length_cons,show 2*(l.length+1)+1 = 2*l.length+1+2 by omega,
      List.reverse_cons,List.append_assoc,List.singleton_append]
    cases b
    · refine step (i := .pop false 3 1 2) rfl rfl ?_
      exact step (i := .push true false 0) rfl rfl (ih _)
    · refine step (i := .pop false 3 1 2) rfl rfl ?_
      exact step (i := .push true true 0) rfl rfl (ih _)

theorem restore (b : Bool) (r l : Bits) :
    Steps (code p q) (state (if b then 10 else 7) l r)
      (dest p b (r.reverse ++ l)) (2*r.length+2) := by
  induction r generalizing l with
  | nil =>
    cases b
    · refine step (i := .pop true 4 8 9) rfl rfl ?_
      exact step (i := .emit false 14) rfl rfl stop
    · refine step (i := .pop true 13 11 12) rfl rfl ?_
      exact step (i := .emit true (14+p.length)) rfl rfl stop
  | cons a r ih =>
    rw [List.length_cons,show 2*(r.length+1)+2 = 2*r.length+2+2 by omega,
      List.reverse_cons,List.append_assoc,List.singleton_append]
    cases b
    · cases a <;> refine step (i := .pop true 4 8 9) rfl rfl ?_
      · exact step (i := .push false false 7) rfl rfl (ih _)
      · exact step (i := .push false true 7) rfl rfl (ih _)
    · cases a <;> refine step (i := .pop true 13 11 12) rfl rfl ?_
      · exact step (i := .push false false 10) rfl rfl (ih _)
      · exact step (i := .push false true 10) rfl rfl (ih _)

theorem rewind (r : Bits) :
    Steps (code p q) (state 3 [] r) (dest p (r.headD false) r.reverse) (2*r.length+2) := by
  cases r with
  | nil =>
    refine step (i := .pop true 4 5 6) rfl rfl ?_
    exact step (i := .emit false 14) rfl rfl stop
  | cons b r =>
    rw [List.length_cons,show 2*(r.length+1)+2 = 2*r.length+2+2 by omega,List.reverse_cons]
    cases b <;> refine step (i := .pop true 4 5 6) rfl rfl ?_
    · exact step (i := .push false false 7) rfl rfl (restore p q false r [false])
    · exact step (i := .push false true 10) rfl rfl (restore p q true r [true])

theorem route (x : Bits) :
    Steps (code p q) (state 0 x []) (dest p (x.reverse.headD false) x) (4*x.length+3) := by
  have h := gather p q x []
  rw [List.append_nil] at h
  have g := join h (rewind p q x.reverse)
  rw [List.reverse_reverse,List.length_reverse] at g
  convert g using 1
  omega

end FlatnessBits.SignBranch
