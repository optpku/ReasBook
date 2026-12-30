/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FrameExecution

/-! Apply a program to the first field and pass through every remaining
bit. In repeated mode restart on each framed field, including empty ones. -/
namespace FlatnessBits.FrameMachine
open Binary Polynomial
open ProgramChain (Steps step stop join)

theorem done (tag : Bool) (p : Program) (acc : Bits) :
    execute (code true tag p) 2 ⟨0,[],[],acc⟩ = some (acc.reverse,2) := rfl

theorem copy (tag : Bool) (p : Program) (xs acc : Bits) :
    execute (code false tag p) (2*xs.length+2) ⟨7,xs,[],acc⟩ =
      some (acc.reverse ++ xs,2*xs.length+2) := by
  induction xs generalizing acc with
  | nil => rw [List.append_nil]; rfl
  | cons b xs ih =>
    have hs : Steps (code false tag p) ⟨7,b::xs,[],acc⟩ ⟨7,xs,[],b::acc⟩ 2 := by
      cases b <;> refine step (i := .pop false 3 8 9) rfl rfl ?_
      · exact step (i := .emit false 7) rfl rfl stop
      · exact step (i := .emit true 7) rfl rfl stop
    rw [List.length_cons,show 2*(xs.length+1)+2 = 2*xs.length+2+2 by omega]
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using hs (ih _)

theorem head_run (tag : Bool) {p : Program} {x y : Bits} (tail : Bits) {f c : ℕ}
    (h : run p x f = some (y, c)) :
    ∃ t, run (code false tag p) (frame x ++ tail) t = some (output tag y ++ tail,t) ∧
      t ≤ 2*x.length+4*c+2*tail.length+4 := by
  obtain ⟨t,ht,hb⟩ := field false tag p tail [] h
  rw [List.append_nil] at ht
  have he := ht (copy tag p tail (output tag y).reverse)
  rw [List.reverse_reverse] at he
  exact ⟨_,he,by omega⟩

noncomputable def headSolver (tag : Bool) (p : Solver) : Solver :=
  ⟨code false tag p.code,2*X+4*p.bound+4⟩

theorem head_spec (tag : Bool) {p : Solver} {x y : Bits} (tail : Bits)
    (h : p.Produces x y) :
    (headSolver tag p).Produces (frame x ++ tail) (output tag y ++ tail) := by
  obtain ⟨c,hc,_,hb⟩ := Solver.measured h
  obtain ⟨t,ht,hu⟩ := head_run tag tail hc
  refine ⟨t,run_mono ht ?_⟩
  simp only [headSolver,eval_add,eval_mul,eval_X,eval_ofNat,List.length_append,SignedSum.frame_size]
  have hh := evalMono p.bound (show x.length ≤ 2*x.length+1+tail.length by omega)
  omega

variable {α : Type} {p : Solver} (tag : Bool) (get put : α → Bits)

theorem traverse (xs : List α) (h : ∀ a, p.Produces (get a) (put a))
    (s : ℕ) (hs : (xs.flatMap (frame ∘ get)).length ≤ s) (acc : Bits) :
    ∃ t, execute (code true tag p.code) t
      ⟨0,xs.flatMap (frame ∘ get),[],acc⟩ =
      some (acc.reverse ++ xs.flatMap (output tag ∘ put),t) ∧
      t ≤ xs.length * (2*s+4*p.bound.eval s+2)+2 := by
  induction xs generalizing acc with
  | nil =>
    rw [List.flatMap_nil,List.flatMap_nil,List.length_nil,List.append_nil,Nat.zero_mul]
    exact ⟨2,done tag _ _,le_rfl⟩
  | cons a xs ih =>
    rw [List.flatMap_cons,List.length_append,Function.comp_apply,SignedSum.frame_size] at hs
    obtain ⟨c,hc,_,hb⟩ := Solver.measured (h a)
    obtain ⟨u,hu,hu'⟩ := field true tag p.code (xs.flatMap (frame ∘ get)) acc hc
    obtain ⟨t,ht,ht'⟩ := ih (by omega) ((output tag (put a)).reverse ++ acc)
    have he := hu ht
    rw [List.reverse_append,List.reverse_reverse,List.append_assoc] at he
    rw [List.flatMap_cons,List.flatMap_cons,Function.comp_apply,Function.comp_apply]
    refine ⟨_,he,?_⟩
    have hm := evalMono p.bound (show (get a).length ≤ s by omega)
    rw [List.length_cons,Nat.succ_mul]
    omega

theorem fields_le (xs : List α) :
    xs.length ≤ (xs.flatMap (frame ∘ get)).length := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    rw [List.length_cons,List.flatMap_cons,List.length_append,Function.comp_apply,SignedSum.frame_size]
    omega

noncomputable def listSolver (tag : Bool) (p : Solver) : Solver :=
  ⟨code true tag p.code, X*(2*X+4*p.bound+2)+2⟩

theorem list_spec (xs : List α) (h : ∀ a, p.Produces (get a) (put a)) :
    (listSolver tag p).Produces (xs.flatMap (frame ∘ get)) (xs.flatMap (output tag ∘ put)) := by
  obtain ⟨t,ht,hb⟩ := traverse tag get put xs h _ le_rfl []
  refine ⟨t,run_mono ht ?_⟩
  simp only [listSolver,eval_add,eval_mul,eval_X,eval_ofNat]
  exact hb.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (fields_le get xs)) 2)

end FlatnessBits.FrameMachine
