/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LevelSerial

namespace FlatnessBits.LevelJobs
open Binary BranchSearch Polynomial
open DescentControl (Eligible)
open ProjectionPolynomial (size)
variable {m n : ℕ}

open DescentWriter (put)
open DescentShared (share raw)
open DescentJobs (jobs)

theorem shared (p : Bits) (ps : List PortBatch.Pair) :
    ∃ t, LevelSerial.run (share p ps) = some (put p ps,t) ∧
      (put p ps).length < t ∧ t ≤ LevelSerial.budget.eval (share p ps).length := by
  cases ps with
  | nil => exact LevelSerial.written [] []
  | cons a ps => exact LevelSerial.written p (a::ps)

theorem serialized (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ)
    (d : Fin (n+1) → ℤ) :
    ∃ t, LevelSerial.run (raw A b d) = some (jobs A b d,t) ∧
      (jobs A b d).length < t ∧ t ≤ LevelSerial.budget.eval (raw A b d).length := by
  unfold raw jobs
  cases Projection.extrema A b d with
  | none => exact shared [] []
  | some lu =>
    obtain ⟨l,u⟩ := lu
    let c := makeCut d l u
    have h := shared (ResidualPath.rows c.D)
      ((LayerSlices.allowed c c.levels).map (DescentShared.pair c A b))
    rw [put,List.flatMap_map] at h
    exact h

def chain (a : Option (Bits × ℕ)) (f : Bits → Option (Bits × ℕ)) := do
  let (x,t) ← a
  let (y,u) ← f x
  return (y,t+u)

theorem combined {a : Option (Bits × ℕ)} {f : Bits → Option (Bits × ℕ)}
    {x y : Bits} {t u : ℕ} (h : a = some (x,t)) (g : f x = some (y,u)) :
    chain a f = some (y,t+u) := by
  simp only [chain,h,g,Option.bind_eq_bind,Option.bind_some,Option.pure_def]

def prepare (n : ℕ) (xs : Bits) := chain (LevelInput.read n xs) LevelSerial.run

theorem prepared (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ),
    IsCompact (rational_matrix_polyhedron A b) → ∀ d, Eligible A b d →
    ∃ t, prepare n (DirectionBits.input A b d) = some (jobs A b d,t) ∧
      LayerWireCover.Cover A b d (jobs A b d) ∧ (jobs A b d).length < t ∧
      t ≤ p.eval (size A b d) := by
  obtain ⟨p,hp⟩ := LevelInput.certified n
  refine ⟨p + LevelSerial.budget.comp p,?_⟩
  intro m A b hc d hd
  obtain ⟨t,ht,lt,bt⟩ := hp A b hc d hd
  obtain ⟨u,hu,lu,bu⟩ := serialized A b d
  refine ⟨_,combined ht hu,LayerWireCover.covered A b hc d hd,
    lu.trans_le (Nat.le_add_left _ _),?_⟩
  rw [eval_add,eval_comp]
  exact Nat.add_le_add bt (bu.trans (evalMono _ (lt.le.trans bt)))

end FlatnessBits.LevelJobs
