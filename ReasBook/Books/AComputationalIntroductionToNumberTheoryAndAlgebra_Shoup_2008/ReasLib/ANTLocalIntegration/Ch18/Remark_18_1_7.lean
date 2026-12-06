/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Definition_18_6_4
@[expose] public section
open Polynomial
namespace ANTLocal.Ch18
def shift {F V : Type*} [Field F] [AddCommGroup V] [Module F V] :
    Module.End F (ℕ → V) where
  toFun s n := s (n+1)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
noncomputable def sequenceMinpoly {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (s : ℕ → V) : F[X] := vectorMinpoly (shift (F := F)) s
def generates {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (p : F[X]) (s : ℕ → V) : Prop :=
  ∀ n : ℕ, ∑ i ∈ Finset.range (p.natDegree+1), p.coeff i • s (n+i) = 0
theorem sequenceMinpoly_generators {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (s : ℕ → V) (p : F[X]) : generates p s ↔ sequenceMinpoly (F := F) s ∣ p := by sorry
theorem initial_segment_determines_minpoly {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] (s t : ℕ → V) (M : ℕ)
    (hs : sequenceMinpoly (F := F) s ≠ 0) (ht : sequenceMinpoly (F := F) t ≠ 0)
    (hsM : (sequenceMinpoly (F := F) s).natDegree ≤ M)
    (htM : (sequenceMinpoly (F := F) t).natDegree ≤ M)
    (heq : ∀ i : ℕ, i < 2*M → s i=t i) :
    s=t ∧ sequenceMinpoly (F := F) s=sequenceMinpoly (F := F) t := by sorry
end ANTLocal.Ch18
