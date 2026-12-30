/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_GraphBits

/-! Dispatch on an emitted Boolean without a host-side branch. A zero
row returns the empty word. A nonzero row emits a whole graph system. -/
namespace FlatnessBits.GraphGuard
open Polynomial
open ProgramChain (Steps step stop relocated shift)
open BitRoutine (chain first second duplicate dup)
open RowAccess (indexed)

def entry : Program := [.pop false 1 1 2,.halt]

def guardCode (a : BitRoutine) : BitRoutine where
  code := entry ++ a.code.map (shift entry.length)
  fuel x := a.fuel x + 2
  polynomial := by
    obtain ⟨p,hp⟩ := a.polynomial
    exact ⟨p+2,fun x ↦ by rw [eval_add,eval_ofNat,hp]⟩

theorem stop_false (a : BitRoutine) (x : Bits) :
    (guardCode a).Emits (false::x) [] := by
  have he : run (guardCode a).code (false::x) 2 = some ([],2) := rfl
  exact ⟨_,run_mono he (Nat.le_add_left _ _)⟩

theorem go_true {a : BitRoutine} {x y : Bits} (h : a.Emits x y) :
    (guardCode a).Emits (true::x) y := by
  obtain ⟨t,ht⟩ := h
  have hs : Steps (guardCode a).code ⟨0,true::x,[],[]⟩ ⟨2,x,[],[]⟩ 1 :=
    step (i := .pop false 1 1 2) rfl rfl stop
  have he := hs ((relocated entry a.code {left:=x} (a.fuel x.length)).trans ht)
  obtain ⟨p,hp⟩ := a.polynomial
  refine ⟨_,run_mono (p:=(guardCode a).code) (x:=true::x) he ?_⟩
  change a.fuel x.length+1 ≤ a.fuel (x.length+1)+2
  rw [← hp,← hp]
  exact Nat.add_le_add (evalMono _ (Nat.le_succ _)) (by decide)

def routine (n : ℕ) :=
  duplicate.seq ((BitRoutine.head false (GraphJoin.nonzero n)).seq
    (guardCode (GraphBits.routine n)))

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (i : Fin m)

def output := if A i = 0 then ([] : Bits) else GraphBits.encoded A b i

theorem emits : (routine n).Emits (indexed i.val (system A b)) (output A b i) := by
  refine chain (dup _) (chain (first false _ (GraphJoin.nz_spec A b i)) ?_)
  change (guardCode (GraphBits.routine n)).Emits
    (decide (A i ≠ 0)::indexed i.val (system A b)) _
  by_cases h : A i = 0
  · rw [decide_eq_false (not_not.mpr h),output,if_pos h]
    exact stop_false _ _
  · rw [decide_eq_true h,output,if_neg h]
    exact go_true (GraphBits.emits A b i)

theorem nonempty : (GraphBits.encoded A b i).isEmpty = false := by
  cases h : GraphBits.encoded A b i with
  | cons => rfl
  | nil =>
    have hl := congrArg List.length h
    simp only [GraphBits.encoded,system,List.length_append,natural_length,List.length_nil] at hl
    omega

theorem measured (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (U : Matrix (Fin m) (Fin n) ℚ) (v : Fin m → ℚ) (j : Fin m), ∃ t,
    IndexedCode.compute (routine n) (indexed j.val (system U v)) = some (output U v j,t) ∧
      t ≤ p.eval (system U v).length := by
  obtain ⟨p,hp⟩ := GraphJoin.address (routine n)
  refine ⟨p,?_⟩
  intro m U v j
  obtain ⟨t,ht,_,hb⟩ := IndexedCode.measured (emits U v j)
  exact ⟨t,ht,hb.trans (hp U v j)⟩

end FlatnessBits.GraphGuard
