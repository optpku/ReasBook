/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_UpdateBudget

namespace FlatnessBits.UpdateSize
open scoped Matrix
open ReducedSize Central Rounded
open Projection (height_mul height_sub)
open BallSpace BallGain BallBox Columns FlatnessSupport Polynomial
variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

open Binary AxisCost
attribute [local irreducible] UpdateCode.program

def numbering (r : ℕ) : Fin (dim r) ≃ Index r :=
  finProdFinEquiv.symm.trans ((Equiv.refl (Fin r)).prodCongr (finSuccEquiv r))

def rawInput (S : State (Index n)) := UpdateCode.data (numbering n) S (normalAt A b S.2)
def rawOutput (S : State (Index n)) := UpdateCode.output (numbering n) S (normalAt A b S.2)
def rawCalls (xs : List (State (Index n))) :=
  xs.mapM fun S => IndexedCode.compute UpdateCode.program (rawInput A b S)
def RawTrace (S : State (Index n)) (r : Bits × ℕ) :=
  r.1 = rawOutput A b S ∧ Trace UpdateCode.program (rawInput A b S) r.1 r.2

theorem raw_batch (xs : List (State (Index n))) (l : ℕ)
    (h : ∀ S ∈ xs, ∃ t, Trace UpdateCode.program (rawInput A b S) (rawOutput A b S) t ∧
      (rawInput A b S).length + t ≤ l) :
    ∃ rs, rawCalls A b xs = some rs ∧ List.Forall₂ (RawTrace A b) xs rs ∧
      rs.map Prod.fst = xs.map (rawOutput A b) ∧
      (xs.map (fun S => (rawInput A b S).length)).sum + (rs.map Prod.snd).sum ≤ xs.length * l := by
  induction xs with
  | nil => exact ⟨[],rfl,.nil,rfl,by simp⟩
  | cons S xs ih =>
    obtain ⟨rs,hr,hc,ho,hb⟩ := ih (fun T ht => h T (List.mem_cons_of_mem _ ht))
    obtain ⟨t,ht,hu⟩ := h S List.mem_cons_self
    refine ⟨(rawOutput A b S,t) :: rs,?_,.cons ⟨rfl,ht⟩ hc,?_,?_⟩
    · unfold rawCalls at hr ⊢
      rw [List.mapM_cons, ht.1]
      simp [hr]
    · simp only [List.map_cons, ho]
    · simp only [List.map_cons, List.sum_cons, List.length_cons, add_mul, one_mul]
      omega

end FlatnessBits.UpdateSize
