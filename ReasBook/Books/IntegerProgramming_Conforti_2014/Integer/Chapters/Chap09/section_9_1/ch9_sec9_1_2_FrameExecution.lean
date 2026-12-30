/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FrameMachine

/-! Real execution through a halt, including removal of residual stack
contents. The cost is bounded by a linear function of source execution
time and field length. -/
namespace FlatnessBits.FrameMachine
open Binary
open ProgramChain (Steps step stop join space)
variable (many tag : Bool) (p : Program)

theorem start (x tail acc : Bits) :
    Steps (code many tag p) ⟨0,frame x ++ tail,[],acc⟩
      (embed tag tail acc {left := x}) 2 := by
  cases x with
  | nil =>
    refine step (i := .pop false 3 1 2) rfl rfl ?_
    exact step (i := .push false false 10) rfl rfl stop
  | cons b xs =>
    refine step (i := .pop false 3 1 2) rfl rfl ?_
    exact step (i := .push false true 10) rfl rfl stop

theorem skip (x tail r w : Bits) :
    Steps (code many tag p) ⟨4,frame x ++ tail,r,w⟩
      ⟨6,tail,r,w⟩ (2*x.length+1) := by
  induction x with
  | nil => exact step (i := .pop false 3 6 5) rfl rfl stop
  | cons b xs ih =>
    rw [List.length_cons,show 2*(xs.length+1)+1 = 2*xs.length+1+2 by omega]
    refine step (i := .pop false 3 6 5) rfl rfl ?_
    cases b <;> exact step (i := .pop false 3 4 4) rfl rfl ih

theorem clearRight (tail r w : Bits) :
    Steps (code many tag p) ⟨6,tail,r,w⟩
      ⟨resume many,tail,[],w⟩ (r.length+1) := by
  induction r with
  | nil => exact step (i := .pop true (resume many) 6 6) rfl rfl stop
  | cons b r ih => cases b <;> exact step (i := .pop true (resume many) 6 6) rfl rfl ih

theorem finish {s : Config} (tail acc : Bits) (hi : p[s.pc]? = some .halt) :
    ∃ t, Steps (code many tag p) (embed tag tail acc s)
      ⟨resume many,tail,[],(output tag s.written.reverse).reverse ++ acc⟩ t ∧
      t ≤ 2*space s+4 := by
  rw [stamp_spec]
  cases tag
  · let w := stamp false s.written ++ acc
    have g := join (skip many false p s.left tail (false::s.right) w)
      (clearRight many false p tail (false::s.right) w)
    refine ⟨_,step (fetch many false hi 0 (by decide)) rfl g,?_⟩
    simp only [List.length_cons,space]
    omega
  · let w := false :: (stamp true s.written ++ acc)
    have g := join (skip many true p s.left tail s.right w)
      (clearRight many true p tail s.right w)
    refine ⟨_,step (fetch many true hi 0 (by decide)) rfl g,?_⟩
    unfold space
    omega

theorem simulate (tail acc : Bits) {s : Config} {f c : ℕ} {y : Bits}
    (h : execute p f s = some (y, c)) :
    ∃ t, Steps (code many tag p) (embed tag tail acc s)
      ⟨resume many,tail,[],(output tag y).reverse ++ acc⟩ t ∧ t ≤ 2*space s+4*c := by
  induction f generalizing s c with
  | zero => contradiction
  | succ f ih =>
    cases hi : p[s.pc]? with
    | none => simp [execute,hi] at h
    | some i =>
      cases ha : advance s i with
      | none =>
        simp only [execute,hi,Option.bind_eq_bind,Option.bind_some,ha,Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        cases i with
        | halt => exact finish many tag p tail acc hi
        | push side => cases side <;> contradiction
        | pop side => cases side <;> contradiction
        | emit => contradiction
      | some u =>
        cases hu : execute p f u with
        | none => simp [execute,hi,ha,hu] at h
        | some z =>
          obtain ⟨v,d⟩ := z
          simp only [execute,hi,Option.bind_eq_bind,Option.bind_some,ha,hu,Option.pure_def,
            Option.some.injEq,Prod.mk.injEq] at h
          obtain ⟨rfl,rfl⟩ := h
          obtain ⟨n,hn,hb⟩ := ih hu
          refine ⟨_,join (instruction many tag tail acc hi ha) hn,?_⟩
          have hs := ProgramChain.progress ha
          have ht : count tag i ≤ 2 := by cases i <;> simp only [count] <;> (try split) <;> decide
          omega

theorem field (tail acc : Bits) {x y : Bits} {f c : ℕ} (h : run p x f = some (y, c)) :
    ∃ t, Steps (code many tag p) ⟨0,frame x ++ tail,[],acc⟩
      ⟨resume many,tail,[],(output tag y).reverse ++ acc⟩ t ∧ t ≤ 2*x.length+4*c+2 := by
  obtain ⟨t,ht,hb⟩ := simulate many tag p tail acc h
  refine ⟨_,join (start many tag p x tail acc) ht,?_⟩
  simp only [space,List.length_nil,add_zero] at hb
  omega

end FlatnessBits.FrameMachine
