/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CertificateBound
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_TapeEnd
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_remark_9_9.Algorithm

/-! The geometric answer at the head of the queue. Execute the point
recovery or the full branch step using the actual vector that was returned. -/
namespace FlatnessBits.BranchResponse
open LiftPath Polynomial FlatnessGeometry
variable {k : ℕ}

abbrev Certificate (r : Residual k) :=
  Sum (IntegralPointCertificate (rational_matrix_polyhedron r.s.A r.s.b))
    (FlatDirectionCertificate (rational_matrix_polyhedron r.s.A r.s.b))

abbrev Data (n : ℕ) := Sum (Fin n → ℤ) (Fin n → ℤ)

def data {r : Residual k} (c : Certificate r) : Data r.s.n :=
  c.map (fun z ↦ z.1) (fun d ↦ d.1)

def dispatch (r : Residual k) : Data r.s.n → Option (BranchStep.Result k × ℕ)
  | .inl z => do
    let w ← r.path.replay z
    return (.found w.point, w.ticks)
  | .inr d => BranchStep.run r d

theorem response (k : ℕ) : ∃ p : Polynomial ℕ, ∀ r : Residual k,
    r.ready → 0 < r.s.n → ∀ c : Certificate r,
    ∃ y t, dispatch r (data (r := r) c) = some (y, t) ∧ BranchStep.sound r y ∧
      t + BranchStep.payload y ≤ p.eval r.costSize := by
  obtain ⟨p, hp⟩ := PointCharge.local_cost k
  obtain ⟨q, hq⟩ := DirectionCharge.local_cost k
  refine ⟨p + q, ?_⟩
  intro r hr hn c
  rw [eval_add]
  cases c with
  | inl z =>
    obtain ⟨w, hw, hz, hb⟩ := hp r hr z
    refine ⟨.found w.point, w.ticks, ?_, hz, ?_⟩
    · change dispatch r (.inl z.1) = _
      rw [dispatch, hw]
      rfl
    · rw [BranchStep.payload]
      exact ((Nat.le_add_right _ _).trans hb).trans (Nat.le_add_right _ _)
  | inr d =>
    obtain ⟨_, he⟩ := BranchStep.certified k
    obtain ⟨y, t, ht, hy, _⟩ := he r hr.1 hn d
    exact ⟨y, t, ht, hy, ((Nat.le_add_right _ _).trans (hq r hr hn d ht)).trans
      (Nat.le_add_left _ _)⟩

theorem emitted (r : Residual k) (hr : r.ready) (hn : 0 < r.s.n) :
    ∃ xs, r.ellipsoid = some xs ∧ FrameRounding.Valid r.s.A r.s.b xs := by
  have h := hr.2.2
  cases he : r.ellipsoid with
  | none =>
    rw [he] at h
    exact (Nat.ne_of_gt hn h).elim
  | some xs =>
    rw [he] at h
    exact ⟨xs, rfl, h⟩

theorem transport (r : Residual k) (hr : r.ready) (hn : 0 < r.s.n)
    (s : Solver) (he : EllipsoidCorrect s r.s.n) :
    ∃ xs, ∃ c : Certificate r, ∃ t, r.ellipsoid = some xs ∧
      FlatnessBits.run s.code xs (s.bound.eval xs.length) = some (encodeCertificate c, t) ∧
      t ≤ s.bound.eval r.costSize := by
  obtain ⟨xs, hx, C, a, hC, hin, hout, hy, _⟩ := emitted r hr hn
  obtain ⟨z, hz⟩ := he (innerMatrix C) a (innerMatrix_nonsingular hC)
  obtain ⟨t, ht, _, hb⟩ := Solver.measured hz
  refine ⟨xs, liftCertificate hC hin hout z, t, hx, ?_, ?_⟩
  · rw [hy, encodeCertificate, liftCertificate_preserves_data]
    exact ht
  · refine hb.trans (evalMono _ ?_)
    rw [← hy, Residual.costSize, hx]
    exact (Nat.le_add_left _ _).trans (Nat.le_add_left _ _)

end FlatnessBits.BranchResponse
