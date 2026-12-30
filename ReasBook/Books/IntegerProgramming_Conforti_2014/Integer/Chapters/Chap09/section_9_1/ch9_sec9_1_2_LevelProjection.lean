/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LevelRows

namespace FlatnessBits.LevelProjection
open Binary BranchSearch Polynomial
open DescentControl (Eligible)
open ProjectionPolynomial (size)
variable {m n : ℕ}

open DescentShared (raw)
open ProjectedLayers (envelope)

/-- Projection uses the original combined word. If no extrema exist,
emit the empty frame with the ordinary frame writer. -/
def evaluate (F : ℚ → ℚ → Option (Bits × ℕ)) (ext : Option (Option (ℚ × ℚ) × ℕ)) := do
  let (a,t) ← ext
  match a with
  | none =>
    let (w,u) := QueueFields.framed []
    return (w,t+u)
  | some (l,u) =>
    let (w,v) ← F l u
    return (w,t+v)

def run (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ)
    (d : Fin (n+1) → ℤ) (xs : Bits) :=
  evaluate (LevelRows.run A b d) (DirectionExtrema.run n xs)

theorem found (F : ℚ → ℚ → Option (Bits × ℕ)) {l u : ℚ} {ys : Bits} {t v : ℕ}
    (h : F l u = some (ys,v)) : evaluate F (some (some (l,u),t)) = some (ys,t+v) := by
  simp only [evaluate,h,Option.bind_eq_bind,Option.bind_some,Option.pure_def]

theorem exact (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ),
    IsCompact (rational_matrix_polyhedron A b) → ∀ d, Eligible A b d →
    ∃ t, run A b d (DirectionBits.input A b d) = some (raw A b d,t) ∧
      (raw A b d).length < t ∧ t ≤ p.eval (size A b d) := by
  obtain ⟨p,hp⟩ := DirectionExtrema.certified n
  obtain ⟨q,hq⟩ := LevelRows.certified n
  refine ⟨p + (q.comp (envelope n) + 3),?_⟩
  intro m A b hc d hd
  obtain ⟨t,ht,bt⟩ := hp A b d
  rw [run,ht,raw,eval_add,eval_add,eval_ofNat,eval_comp]
  cases he : Projection.extrema A b d with
  | none =>
    refine ⟨t+3,?_,show 1 < t+3 by omega,Nat.add_le_add bt (Nat.le_add_left _ _)⟩
    simp [evaluate,QueueFields.framed_spec]
  | some r =>
    obtain ⟨l,u⟩ := r
    obtain ⟨v,hv,bv,cv⟩ := hq A b d l u (DescentVolume.count A b hc d hd he)
    exact ⟨t+v,found _ hv,bv.trans_le (Nat.le_add_left _ _),
      Nat.add_le_add bt ((cv.trans (evalMono q (ProjectedLayers.length A b d he))).trans
        (Nat.le_add_right _ _))⟩

end FlatnessBits.LevelProjection
