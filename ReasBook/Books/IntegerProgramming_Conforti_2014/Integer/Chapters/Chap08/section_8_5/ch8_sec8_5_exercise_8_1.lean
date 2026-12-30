/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_1.ch8_sec8_1_proposition_8_1

section Exercise81

variable {m₁ n : ℕ}

/-- Exercise 8.1. A branch-and-bound node with feasible region `Q` may be fathomed using a
nonnegative Lagrangian bound `z_LR(λ)` in place of the usual LP bound once the incumbent value
already dominates that Lagrangian upper bound. -/
def branch_and_bound_lagrangian_fathoms_node
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (c : Fin n → ℝ)
    (Q : Set (Fin n → ℝ))
    (lam : Fin m₁ → ℝ)
    (incumbent : ℝ) : Prop :=
  lagrangian_relaxation_value A₁ b₁ c Q lam ≤ (incumbent : EReal)

/-- If the incumbent dominates the chosen nonnegative Lagrangian bound at a node, then it also
dominates the true integer-program value of that node, so fathoming is sound. -/
theorem branch_and_bound_lagrangian_fathoms_node_spec
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (c : Fin n → ℝ)
    (Q : Set (Fin n → ℝ))
    (lam : Fin m₁ → ℝ)
    (incumbent : ℝ)
    (hlam : ∀ i, 0 ≤ lam i)
    (hfathom : branch_and_bound_lagrangian_fathoms_node A₁ b₁ c Q lam incumbent) :
    integer_program_value A₁ b₁ c Q ≤ (incumbent : EReal) :=
  le_trans (lagrangian_relaxation_value_ge_integer_program_value A₁ b₁ c Q lam hlam) hfathom

end Exercise81

namespace LagrangianTree
open scoped Matrix

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
  (Q : Set (Fin n → ℝ))

/-- An incumbent is always feasible for the original problem, including the
relaxed rows. Initially there is none. -/
abbrev Incumbent := Option {x // x ∈ lagrangian_integer_feasible_set A b Q}
abbrev State := List (Set (Fin n → ℝ)) × Incumbent A b Q

noncomputable def score : Incumbent A b Q → EReal
  | none => ⊥
  | some x => ↑(c ⬝ᵥ x.val)

noncomputable def update (old candidate : Incumbent A b Q) : Incumbent A b Q :=
  if score A b c Q old < score A b c Q candidate then candidate else old

/-- The pending list covers every point that still improves the incumbent. -/
def invariant (s : State A b Q) : Prop :=
  ∀ x ∈ lagrangian_integer_feasible_set A b Q, score A b c Q s.2 < ↑(c ⬝ᵥ x) →
    ∃ R ∈ s.1, x ∈ R

/-- One step permits any node selection, any nonnegative multiplier, and
any feasible heuristic candidate (or none). Only a certified bound prunes.
A branch need only cover the selected node's still relevant feasible points. -/
inductive Step : State A b Q → State A b Q → Prop where
  | visit (pending rest children : List (Set (Fin n → ℝ))) (R : Set (Fin n → ℝ))
      (old candidate : Incumbent A b Q) (l : Fin m → ℝ) (hl : 0 ≤ l)
      (select : pending.Perm (R :: rest))
      (cover : score A b c Q (update A b c Q old candidate) <
          lagrangian_relaxation_value A b c R l →
        ∀ x ∈ lagrangian_integer_feasible_set A b R,
          score A b c Q (update A b c Q old candidate) < ↑(c ⬝ᵥ x) →
          ∃ T ∈ children, x ∈ T) :
      Step (pending,old)
        ((if lagrangian_relaxation_value A b c R l ≤
            score A b c Q (update A b c Q old candidate)
          then rest else children ++ rest), update A b c Q old candidate)

theorem preserve {s t : State A b Q} (h : Step A b c Q s t) (hs : invariant A b c Q s) :
    invariant A b c Q t := by
  cases h with
  | visit pending rest children R old candidate l hl select cover =>
    intro x hx himprove
    have hle : score A b c Q old ≤ score A b c Q (update A b c Q old candidate) := by
      unfold update
      split
      · exact le_of_lt (by assumption)
      · exact le_rfl
    obtain ⟨T,hT,hxT⟩ := hs x hx (hle.trans_lt himprove)
    change T ∈ pending at hT
    rw [select.mem_iff,List.mem_cons] at hT
    dsimp only
    rcases hT with rfl|ht
    · have hmem : x ∈ lagrangian_integer_feasible_set A b T := ⟨hxT,hx.2⟩
      have hv : ((c ⬝ᵥ x : ℝ) : EReal) ≤ integer_program_value A b c T :=
        le_sSup ⟨x,hmem,rfl⟩
      have hlt := himprove.trans_le (hv.trans
        (lagrangian_relaxation_value_ge_integer_program_value A b c T l hl))
      rw [if_neg (not_le_of_gt hlt)]
      obtain ⟨U,hu,hxu⟩ := cover hlt x hmem himprove
      exact ⟨U,List.mem_append_left _ hu,hxu⟩
    · refine ⟨T,?_,hxT⟩
      split
      · exact ht
      · exact List.mem_append_right _ ht

/-- For any terminating run, the returned feasible point is optimal.
An empty incumbent at termination certifies infeasibility. -/
theorem terminal {z : Incumbent A b Q}
    (run : Relation.ReflTransGen (Step A b c Q) ([Q],none) ([],z)) :
    integer_program_value A b c Q = score A b c Q z := by
  have init : invariant A b c Q ([Q],none) := fun x hx _ => ⟨Q,by simp,hx.1⟩
  have valid {s t} (run : Relation.ReflTransGen (Step A b c Q) s t)
      (hs : invariant A b c Q s) : invariant A b c Q t := by
    induction run with
    | refl => exact hs
    | tail _ step ih => exact preserve A b c Q step ih
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨x,hx,rfl⟩
    exact le_of_not_gt fun h => by simpa using valid run init x hx h
  · cases z with
    | none => exact bot_le
    | some x => exact le_sSup ⟨x.val,x.property,rfl⟩

end LagrangianTree
