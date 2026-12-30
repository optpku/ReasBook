/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueueLocate

/-! Delay reconstruction of the system until the geometric routine returns a
direction. A point only needs the stored substitutions. A direction can lead
either to a witness or to a fresh queue, so the final tag alone does not
determine the charge for reading the system. -/
namespace FlatnessBits.QueueDispatch
open BranchTape LiftPath QueueLocate BranchResponse
variable {k n : ℕ}

inductive Event (k : ℕ) where
  | stop
  | found (z : Fin k → ℤ)
  | next (ys : Bits) (ts : Queue k) (tail : Bits)

def event (ys tail : Bits) : BranchStep.Result k → Event k
  | .found z => .found z
  | .next ts => .next ys ts tail

def answer (e : Option Bits) : Option (Bits × ℕ) := do
  let xs ← e
  let (ys, u) := RoutineRun.attach [] xs
  let (zs, t) ← WordEllipsoidInput.run ys
  let (bs, v) := RoutineRun.attach [] zs
  return (bs, u + t + v)

def dispatch (ticks z : Bits) (path : LiftPath.Path n k) :
    Data n → Option (Event k × ℕ)
  | .inl x => do
    let w ← path.replay x
    return (.found w.point, w.ticks)
  | .inr d => do
    let (some (ys, r, tail), u) ← QueueUnpack.read k ticks z | none
    if h : n = r.s.n then
      let (y, t) ← BranchStep.run r (h ▸ d)
      return (event ys tail y, u + t)
    else none

def visit (ticks z : Bits) (v : View k) : Option (Event k × ℕ) := do
  let (bs, t) ← answer v.2.2
  let (a, i) ← CertificateReader.read v.1 bs
  let (y, j) ← dispatch ticks z v.2.1 a
  return (y, t + i + j)

def inspect (k : ℕ) (ticks z : Bits) : Option (Event k × ℕ) := do
  let (v, q) ← probe k z
  match v with
  | none => return (.stop, q)
  | some a =>
    let (y, t) ← visit ticks z a
    return (y, q + t)

def extra (u : ℕ) : Data n → ℕ
  | .inl _ => 0
  | .inr _ => u

variable {ticks ys z tail : Bits} {r : Residual k} {u : ℕ}

theorem point (ticks z : Bits) (path : LiftPath.Path n k) (x : Fin n → ℤ) :
    dispatch ticks z path (.inl x) =
      (path.replay x).map (fun w ↦ (Event.found w.point, w.ticks)) := by
  rw [dispatch]
  cases path.replay x <;> rfl

theorem agrees
    (hr : QueueUnpack.read k ticks z = some (some (ys, r, tail), u)) (a : Data r.s.n) :
    dispatch ticks z r.path a =
      (BranchResponse.dispatch r a).map (fun v ↦ (event ys tail v.1, extra u a + v.2)) := by
  cases a with
  | inl x =>
    rw [point, BranchResponse.dispatch]
    cases r.path.replay x <;> simp [event, extra]
  | inr d =>
    rw [dispatch, hr, BranchResponse.dispatch]
    simp only [Option.bind_eq_bind, Option.bind_some, extra]
    cases BranchStep.run r d <;> rfl

theorem measured (hr : QueueUnpack.read k ticks z = some (some (ys, r, tail), u))
    {a : Data r.s.n} {bs : Bits} {y : BranchStep.Result k} {t i j : ℕ}
    (ha : ResidualAnswer.answer r = some (bs, t))
    (hi : CertificateReader.read r.s.n bs = some (a, i))
    (hj : BranchResponse.dispatch r a = some (y, j)) :
    visit ticks z (view r) = some (event ys tail y, t + i + j + extra u a) := by
  change answer r.ellipsoid = _ at ha
  simp only [visit, view, ha, Option.bind_eq_bind, Option.bind_some, hi, agrees hr, hj,
    Option.map_some, Option.pure_def]
  rw [Nat.add_comm (extra u a) j, ← Nat.add_assoc]

theorem replay (hr : QueueUnpack.read k ticks z = some (some (ys, r, tail), u))
    {y : BranchStep.Result k} {t : ℕ} (hv : ResidualAnswer.visit r = some (y, t)) :
    ∃ f, (f = 0 ∨ f = u) ∧ visit ticks z (view r) = some (event ys tail y, t + f) := by
  unfold ResidualAnswer.visit at hv
  obtain ⟨⟨bs, t⟩, ha, h⟩ := Option.bind_eq_some_iff.mp hv
  obtain ⟨⟨a, i⟩, hi, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨b, j⟩, hj, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨_, by cases a <;> simp [extra], measured hr ha hi hj⟩

theorem failure (hr : QueueUnpack.read k ticks z = some (some (ys, r, tail), u))
    (hv : ResidualAnswer.visit r = none) : visit ticks z (view r) = none := by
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
      | none => simp [visit, view, ha, hi, agrees hr, hj]
      | some v => simp [hi, hj] at hv

end FlatnessBits.QueueDispatch
