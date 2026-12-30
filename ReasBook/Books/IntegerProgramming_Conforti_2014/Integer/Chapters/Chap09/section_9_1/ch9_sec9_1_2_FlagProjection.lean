/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ProjectionFlags
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReducedProjection

/-! The selected bits control the actual normalized projection. The
selector is a single finite program. The subtotal below also includes
the reduced arithmetic on the selected rows, but excludes host indexing,
filtering, table assembly, re-encoding and recursive control. -/
namespace FlatnessBits.FlagProjection
open ProjectionPairs Binary
variable {m n : ℕ} (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)

def selectRows (n : ℕ) (xs : Bits) :=
  let p := ProjectionFlags.program n
  run p.code xs (p.fuel xs.length)

theorem selector :
    ∃ t, selectRows n (system A b) = some (bits A,t) ∧ m*m+m < t ∧
      t ≤ (ProjectionFlags.program n).fuel (system A b).length :=
  ProjectionFlags.measured A b

theorem geometric {flags : Bits} {t : ℕ}
    (h : selectRows n (system A b) = some (flags, t)) (x : Fin n → ℝ) :
    (∀ i ∈ keep flags (candidates m), Projection.holds A b x i) ↔
      ∃ y : ℝ, Fin.snoc x y ∈ rational_matrix_polyhedron A b := by
  obtain ⟨u,hu,_⟩ := selector A b
  rw [hu,Option.some.injEq,Prod.mk.injEq] at h
  rw [← h.1,bits,execution,← Projection.step_rows,Projection.step_spec]

def retained (n : ℕ) : BitRoutine :=
  BitRoutine.duplicate.seq (BitRoutine.head true (ProjectionFlags.program n))

theorem retains : (retained n).Emits (system A b) (frame (bits A) ++ system A b) :=
  BitRoutine.chain (BitRoutine.dup _) (BitRoutine.first true _ (ProjectionFlags.produces A b))

theorem textbook (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (U : Matrix (Fin m) (Fin (n + 1)) ℚ) (v : Fin m → ℚ), ∃ t,
    selectRows n (system U v) = some (bits U,t) ∧ m*m+m < t ∧
    t ≤ p.eval (rational_linear_system_encoding_size U v) := by
  obtain ⟨p,hp⟩ := BitRoutine.textbook (ProjectionFlags.program n) (n+1)
  refine ⟨p,?_⟩
  intro m U v
  simpa only [bits_length,selectRows] using hp U v _ (ProjectionFlags.produces U v)

def step (s : Projection.System (n + 1)) : Option (Projection.System n × ℕ) := do
  let (flags,t) ← selectRows n (system s.A s.b)
  let (z,u) ← ReducedTable.run s.A s.b (keep flags (candidates s.m))
  return (z,t+u)

theorem step_spec (s : Projection.System (n + 1)) : ∃ t,
    step s = some (Projection.step s.A s.b,t) ∧
    t ≤ ReducedProjection.stepCost s +
      (ProjectionFlags.program n).fuel (system s.A s.b).length := by
  obtain ⟨t,ht,_,hb⟩ := selector s.A s.b
  refine ⟨t + ReducedTable.cost s.A s.b (Projection.rows s.A),?_,?_⟩
  · simp only [step,ht,Option.bind_eq_bind,Option.bind_some,bits,execution,
      ReducedTable.execution,Option.pure_def]
  · unfold ReducedProjection.stepCost
    omega

def first : {n : ℕ} → Projection.System (n + 1) → Option (Projection.System 1 × ℕ)
  | 0,s => some (s,0)
  | _+1,s => do
    let (z,t) ← step s
    let (v,u) ← first z
    return (v,t+u)

def extra : {n : ℕ} → Projection.System (n + 1) → ℕ
  | 0,_ => 0
  | n+1,s => (ProjectionFlags.program (n+1)).fuel (system s.A s.b).length +
      extra (Projection.step s.A s.b)

theorem first_spec (s : Projection.System (n + 1)) :
    ∃ t, first s = some (Projection.first s,t) ∧ t ≤ ReducedProjection.cost s + extra s := by
  induction n with
  | zero => exact ⟨0,rfl,le_rfl⟩
  | succ n ih =>
    obtain ⟨t,ht,hb⟩ := step_spec s
    obtain ⟨u,hu,hc⟩ := ih (Projection.step s.A s.b)
    refine ⟨t+u,by simp [first,ht,hu,Projection.first],?_⟩
    rw [ReducedProjection.cost,extra]
    omega

end FlatnessBits.FlagProjection
