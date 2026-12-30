/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_UpdateStepCost

namespace FlatnessBits.UpdateSize
open scoped Matrix
open ReducedSize Central Rounded
open Projection (height_mul height_sub)
open BallSpace BallGain BallBox Columns FlatnessSupport Polynomial
variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

open Binary AxisCost
attribute [local irreducible] UpdateCode.writeState

def fusedInput (S : State (Index n)) := UpdateCode.source (rawInput A b S) (digits A b)
def fusedOutput (S : State (Index n)) :=
  UpdateCode.encode (numbering n) (Rounded.step (depth A b) S (normalAt A b S.2))

def fusedCalls (xs : List (State (Index n))) :=
  xs.mapM fun S => IndexedCode.compute UpdateCode.writeState (fusedInput A b S)
def FusedTrace (S : State (Index n)) (r : Bits × ℕ) :=
  r.1 = fusedOutput A b S ∧ Trace UpdateCode.writeState (fusedInput A b S) r.1 r.2

theorem fused_batch (xs : List (State (Index n))) (l : ℕ)
    (h : ∀ S ∈ xs, ∃ t, Trace UpdateCode.writeState (fusedInput A b S) (fusedOutput A b S) t ∧
      (fusedInput A b S).length + t ≤ l) :
    ∃ rs, fusedCalls A b xs = some rs ∧ List.Forall₂ (FusedTrace A b) xs rs ∧
      rs.map Prod.fst = xs.map (fusedOutput A b) ∧
      (xs.map (fun S => (fusedInput A b S).length)).sum + (rs.map Prod.snd).sum ≤ xs.length * l := by
  induction xs with
  | nil => exact ⟨[],rfl,.nil,rfl,by simp⟩
  | cons S xs ih =>
    obtain ⟨rs,hr,hc,ho,hb⟩ := ih (fun T ht => h T (List.mem_cons_of_mem _ ht))
    obtain ⟨t,ht,hu⟩ := h S List.mem_cons_self
    refine ⟨(fusedOutput A b S,t) :: rs,?_,.cons ⟨rfl,ht⟩ hc,?_,?_⟩
    · unfold fusedCalls at hr ⊢
      rw [List.mapM_cons, ht.1]
      simp [hr]
    · simp only [List.map_cons, ho]
    · simp only [List.map_cons, List.sum_cons, List.length_cons, add_mul, one_mul]
      omega

end FlatnessBits.UpdateSize
