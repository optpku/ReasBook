/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueuePrefix

/-! The dimension, substitution path and ellipsoid come from the first read.
On the direction branch the second read stops after the right hand side. -/
namespace FlatnessBits.CursorVisit
open LiftPath QueueLocate BranchResponse
open QueueDispatch (Event event answer extra)
variable {k n : ℕ}

def dispatch (ticks z tail : Bits) (path : LiftPath.Path n k) (e : Option Bits) :
    Data n → Option (Event k × ℕ)
  | .inl x => do
    let w ← path.replay x
    return (.found w.point, w.ticks)
  | .inr d => do
    let (ys, ⟨m, A, b⟩, u) ← QueuePrefix.read n ticks z
    let (y, t) ← BranchStep.run (k := k) ⟨⟨m, n, A, b⟩, e, path⟩ d
    return (event ys tail y, u + t)

def visit (ticks z tail : Bits) (v : View k) : Option (Event k × ℕ) := do
  let (bs, t) ← answer v.2.2
  let (a, i) ← CertificateReader.read v.1 bs
  let (y, j) ← dispatch ticks z tail v.2.1 v.2.2 a
  return (y, t + i + j)

variable {ticks ys z tail : Bits} {r : Residual k} {p u : ℕ}

theorem agrees
    (hp : QueuePrefix.read r.s.n ticks z = some (ys, QueuePrefix.matrix r.s, p))
    (a : Data r.s.n) :
    dispatch ticks z tail r.path r.ellipsoid a =
      (BranchResponse.dispatch r a).map (fun v ↦ (event ys tail v.1, extra p a + v.2)) := by
  cases a with
  | inl x =>
    rw [dispatch, BranchResponse.dispatch]
    cases r.path.replay x <;> simp [event, extra]
  | inr d =>
    rw [dispatch, hp, BranchResponse.dispatch]
    simp only [Option.bind_eq_bind, Option.bind_some, QueuePrefix.matrix, extra]
    cases BranchStep.run r d <;> rfl

theorem measured (hp : QueuePrefix.read r.s.n ticks z = some (ys, QueuePrefix.matrix r.s, p))
    {a : Data r.s.n} {bs : Bits} {y : BranchStep.Result k} {t i j : ℕ}
    (ha : ResidualAnswer.answer r = some (bs, t))
    (hi : CertificateReader.read r.s.n bs = some (a, i))
    (hj : BranchResponse.dispatch r a = some (y, j)) :
    visit ticks z tail (view r) = some (event ys tail y, t + i + j + extra p a) := by
  change answer r.ellipsoid = _ at ha
  simp only [visit, view, ha, Option.bind_eq_bind, Option.bind_some, hi, agrees hp, hj,
    Option.map_some, Option.pure_def]
  rw [Nat.add_comm (extra p a) j, ← Nat.add_assoc]

/-- The additional charge is paired with the actual certificate, not the
final event, since a direction can also give an immediate witness. -/
theorem paired (hp : QueuePrefix.read r.s.n ticks z = some (ys, QueuePrefix.matrix r.s, p))
    (hu : QueueUnpack.read k ticks z = some (some (ys, r, tail), u))
    {y : BranchStep.Result k} {v : ℕ} (hv : ResidualAnswer.visit r = some (y, v)) :
    ∃ a : Data r.s.n,
      QueueDispatch.visit ticks z (view r) = some (event ys tail y, v + extra u a) ∧
      visit ticks z tail (view r) = some (event ys tail y, v + extra p a) := by
  unfold ResidualAnswer.visit at hv
  obtain ⟨⟨bs, t⟩, ha, h⟩ := Option.bind_eq_some_iff.mp hv
  obtain ⟨⟨a, i⟩, hi, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨b, j⟩, hj, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨a, QueueDispatch.measured hu ha hi hj, measured hp ha hi hj⟩

theorem failure (hp : QueuePrefix.read r.s.n ticks z = some (ys, QueuePrefix.matrix r.s, p))
    (hv : ResidualAnswer.visit r = none) : visit ticks z tail (view r) = none := by
  unfold ResidualAnswer.visit at hv
  cases ha : ResidualAnswer.answer r with
  | none =>
    change answer r.ellipsoid = _ at ha
    simp [visit, view, ha]
  | some v =>
    obtain ⟨bs, t⟩ := v
    rw [ha] at hv
    change answer r.ellipsoid = _ at ha
    cases hi : CertificateReader.read r.s.n bs with
    | none => simp [visit, view, ha, hi]
    | some a =>
      obtain ⟨a, i⟩ := a
      cases hj : BranchResponse.dispatch r a with
      | none => simp [visit, view, ha, hi, agrees hp, hj]
      | some v => simp [hi, hj] at hv

end FlatnessBits.CursorVisit
