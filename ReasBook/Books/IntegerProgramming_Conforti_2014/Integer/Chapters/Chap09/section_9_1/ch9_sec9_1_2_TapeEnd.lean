/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_TapeCost
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PointCharge

/-! A complete sequence can end by exhausting the queue, finding a leaf
or supplying a point of the first residual. The last case replays the
entire affine path. A missing point on an open queue is a failed replay. -/
namespace FlatnessBits.TapeEnd
open LiftPath BranchTape Polynomial
open BranchSearch (points)
variable {k m : ℕ}

abbrev Answer (k : ℕ) := Option (Fin k → ℤ)

def valid (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ) : Answer k → Prop
  | none => ¬ contains_integral_point (rational_matrix_polyhedron A b)
  | some x => x ∈ points A b

def output (a : Answer k) := a.elim 0 EncodingSize.integerVector

def extra (z : Option Direction) := z.elim 0 (fun d ↦ EncodingSize.integerVector d.2)

def finish : BranchStep.Result k → Option Direction → Option (Answer k × ℕ)
  | .found x, none => some (some x, 0)
  | .next [], none => some (none, 0)
  | .next (r :: _), some z => do
    let v ← read r.s.n z
    let w ← r.path.replay v
    return (some w.point, w.ticks)
  | _, _ => none

inductive Legal : BranchStep.Result k → Option Direction → Prop
  | found (x) : Legal (.found x) none
  | empty : Legal (.next []) none
  | point (r : Residual k) (rs : Queue k)
      (z : IntegralPointCertificate (rational_matrix_polyhedron r.s.A r.s.b)) :
      Legal (.next (r :: rs)) (some ⟨r.s.n, z.1⟩)

theorem certified (k : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ) {y z},
    Correct A b y → Legal y z → ∃ a t,
      finish y z = some (a, t) ∧ valid A b a ∧
      t + output a + extra z ≤ p.eval (BranchStep.payload y) := by
  obtain ⟨p, hp⟩ := PointCharge.local_cost k
  refine ⟨X + p, ?_⟩
  intro m A b y z hc h
  rw [eval_add, eval_X]
  cases h with
  | found x =>
    refine ⟨some x, 0, rfl, hc, ?_⟩
    simp [output, extra, BranchStep.payload]
  | empty =>
    exact ⟨none, 0, rfl, PendingBranch.infeasible A b hc.1, Nat.zero_le _⟩
  | point r rs z =>
    obtain ⟨w, hw, hz, hb⟩ := hp r (hc.2 r List.mem_cons_self).1 z
    refine ⟨some w.point, w.ticks, ?_, ?_, ?_⟩
    · rw [finish, read_same]
      simp only [Option.bind_eq_bind, Option.bind_some, hw, Option.pure_def]
    · exact hc.1.1 (Set.mem_iUnion₂.mpr ⟨r, List.mem_cons_self, hz⟩)
    · have hs : r.costSize ≤ storage (r :: rs) := by rw [cons]; omega
      exact (hb.trans (evalMono p hs)).trans (Nat.le_add_left _ _)

/-- Existence of a complete sequence in Prop, without extracting a solver
from a geometric existence result. -/
theorem exists_trace (rs : Queue k) (hl : live rs) :
    ∃ xs y t z, Trace rs xs y t ∧ Legal y z := by
  cases hqueue : rs with
  | nil => exact ⟨[], .next [], 0, none, .stop [], .empty⟩
  | cons r rs =>
    rw [hqueue] at hl
    have hv := hl r List.mem_cons_self
    obtain ⟨c⟩ := existsCertifiedOutput_of_fullDimensionalCompactRationalPolyhedron
      r.s.A r.s.b hv.1.2.1 hv.1.1
    cases c with
    | inl z => exact ⟨[], _, 0, _, .stop (r :: rs), .point r rs z⟩
    | inr d =>
      obtain ⟨_, hp⟩ := BranchStep.certified k
      obtain ⟨y, t, ht, _, _⟩ := hp r hv.1.1 hv.2 d
      cases y with
      | found x => exact ⟨_, _, _, none, .found rs d ht, .found x⟩
      | next ts =>
        obtain ⟨hl', _, hw⟩ := BranchTape.advance hl d ht
        obtain ⟨xs, e, u, z, he, hz⟩ := exists_trace (ts ++ rs) hl'
        exact ⟨_, e, t + u, z, .step d ht he, hz⟩
termination_by FrontierWeight.total rs
decreasing_by rw [hqueue]; exact hw

end FlatnessBits.TapeEnd
