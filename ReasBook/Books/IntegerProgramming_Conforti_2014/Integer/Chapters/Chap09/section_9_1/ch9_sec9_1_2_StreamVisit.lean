/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RowFront

/-! Pair the two executions on the same certificate, including failures.
Only directions pay for row tests. The final event alone does not select
which charge identity holds. -/
namespace FlatnessBits.StreamVisit
open LiftPath QueueLocate BranchResponse
open QueueDispatch (Event event answer)
variable {k n : ℕ}

inductive Aligned {α : Type} (m n : ℕ) : Option (α × ℕ) → Option (α × ℕ) → Prop
  | failed : Aligned m n none none
  | same (x : α) (t : ℕ) : Aligned m n (some (x, t)) (some (x, t))
  | rows (x : α) (p t : ℕ) (he : t + m.size + n.size = p + 4 * m + 3)
      (hb : 2 * t ≤ 3 * p) : Aligned m n (some (x, p)) (some (x, t))

def add {α : Type} (d : ℕ) (x : Option (α × ℕ)) := do
  let (a, j) ← x
  return (a, d + j)

theorem increase {α : Type} {m n : ℕ} {x y : Option (α × ℕ)}
    (h : Aligned m n x y) (d : ℕ) : Aligned m n (add d x) (add d y) := by
  cases h with
  | failed => exact .failed
  | same a t => exact .same a (d + t)
  | rows a p t he hb => exact .rows a (d + p) (d + t) (by omega) (by omega)

def dispatch (ticks z tail : Bits) (path : LiftPath.Path n k) (e : Option Bits) :
    Data n → Option (Event k × ℕ)
  | .inl x => do
    let w ← path.replay x
    return (.found w.point, w.ticks)
  | .inr d => do
    let (ys, ⟨m, A, b⟩, u) ← RowFront.unpack n ticks z
    let (y, t) ← BranchStep.run (k := k) ⟨⟨m, n, A, b⟩, e, path⟩ d
    return (event ys tail y, u + t)

def visit (ticks z tail : Bits) (v : View k) : Option (Event k × ℕ) := do
  let (bs, t) ← answer v.2.2
  let (a, i) ← CertificateReader.read v.1 bs
  add (t + i) (dispatch ticks z tail v.2.1 v.2.2 a)

open QueueLayout
variable {ticks ys : Bits}

theorem paired (hw : ys.length = ticks.length) (r : Residual k) (tail : Bits)
    (a : Data r.s.n) :
    let z := output ys r.s (suffixOf r tail)
    Aligned r.s.m r.s.n (CursorVisit.dispatch ticks z tail r.path r.ellipsoid a)
      (dispatch ticks z tail r.path r.ellipsoid a) := by
  intro z
  cases a with
  | inl x =>
    rw [dispatch, CursorVisit.dispatch]
    cases r.path.replay x with
    | none => exact .failed
    | some w => exact .same (Event.found w.point) w.ticks
  | inr d =>
    obtain ⟨p, t, he, hb, h⟩ := RowFront.measured hw r.s
    obtain ⟨hp, ht⟩ := h (suffixOf r tail)
    unfold z
    rw [dispatch, CursorVisit.dispatch, hp, ht]
    simp only [QueuePrefix.matrix, Option.bind_eq_bind, Option.bind_some]
    cases hstep : BranchStep.run r d with
    | none => exact .failed
    | some v =>
      obtain ⟨y, j⟩ := v
      exact .rows (event ys tail y) (p + j) (t + j) (by omega) (by omega)

theorem agreement (hw : ys.length = ticks.length) (r : Residual k) (tail : Bits) :
    let z := output ys r.s (suffixOf r tail)
    Aligned r.s.m r.s.n (CursorVisit.visit ticks z tail (view r))
      (visit ticks z tail (view r)) := by
  intro z
  simp only [CursorVisit.visit, visit, view, Option.bind_eq_bind]
  cases ha : answer r.ellipsoid with
  | none => exact .failed
  | some v =>
    obtain ⟨bs, t⟩ := v
    simp only [Option.bind_some]
    cases hi : CertificateReader.read r.s.n bs with
    | none => exact .failed
    | some b =>
      obtain ⟨a, i⟩ := b
      exact increase (paired hw r tail a) (t + i)

end FlatnessBits.StreamVisit
