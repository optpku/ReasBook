/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerArchive

namespace FlatnessBits.LayerInvoice
open BranchTape LiftPath PathCursor LayerMove LayerTrail
open ResidualStorage (encode)
variable {k : ℕ}
local instance : ReturnControl.Driver := LayerFeed.driver

/-- The ellipsoid call consumed the stored payload. The two surrounding
copies are distinct from the subsequent tag and direction readers. -/
theorem copies (r : Residual k) (tail : Bits) (hr : MarkerResidual.Active r)
    (h : Active k (view r tail)) {ys : Bits} {t : ℕ}
    (he : answer k (view r tail) h = some (ys, t)) :
    ∃ xs u, r.ellipsoid = some xs ∧
      (∃ hx : MarkerHeader.Encoded k xs, HaltEllipsoid.onTape k false xs hx = some (ys, u)) ∧
      t = 2 * xs.length + 2 + u + (2 * ys.length + 2) := by
  obtain ⟨xs, hx, _⟩ := BranchResponse.emitted r hr.1 hr.2
  have hv := MarkerResidual.legal r hr hx
  rw [RoutineRun.attached, List.nil_append] at hv
  rw [answer_eq r _ _ hr, HaltResidual.answer_eq, MarkerResidual.emitted _ hr hx hv,
    ← HaltEllipsoid.onTape_eq] at he
  obtain ⟨⟨_, u⟩, hu, eq⟩ := Option.map_eq_some_iff.mp he
  cases eq
  exact ⟨xs, u, hx, ⟨hv, hu⟩, rfl⟩

def Booked : (s : SystemReader.Input) → (Fin s.n → ℤ) → Queue s.n → ℕ → Prop
  | ⟨_, 0, _, _⟩, _, _, _ => False
  | ⟨_, _ + 1, A, b⟩, d, rs, w => LayerBill.bill A b d rs w

theorem projection (s : SystemReader.Input)
    (hp : IsCompact (rational_matrix_polyhedron s.A s.b))
    (d : Fin s.n → ℤ) (hd : d ≠ 0) (rs : Queue s.n) (w : ℕ)
    (he : ReturnControl.expand s d = some (rs, w)) : Booked s d rs w := by
  obtain ⟨m, _|n, A, b⟩ := s
  · exact False.elim (hd (Subsingleton.elim (α := Fin 0 → ℤ) _ _))
  exact LayerBill.complete A b d hp hd he

structure Parts where
  input : ℕ
  ellipsoid : ℕ
  output : ℕ
  parse : ℕ
  project : ℕ
  batch : ℕ

def Parts.sum (p : Parts) :=
  2 * p.input + p.ellipsoid + 2 * p.output + p.parse + p.project + p.batch + 7

def Details (r : Residual k) (rs : Queue k) (ys : Bits) (p : Parts) :=
  ∃ d : FlatDirectionCertificate (rational_matrix_polyhedron r.s.A r.s.b),
    ∃ xs : Bits, ∃ vs : Queue r.s.n,
    r.ellipsoid = some xs ∧ xs.length = p.input ∧
    (true :: vector d.val).length = p.output ∧
    (∃ hx : MarkerHeader.Encoded k xs,
      HaltEllipsoid.onTape k false xs hx = some (true :: vector d.val, p.ellipsoid)) ∧
    ReadSystem.many CompactSigned.int r.s.n (vector d.val) = some (d.val, [], p.parse) ∧
    ReturnControl.expand r.s d.val = some (vs, p.project) ∧
    Booked r.s d.val vs p.project ∧
    ReturnControl.batch k r.s (Retained.left r (encode rs))
      ⟨r.path, ResidualFrame.pack r.ellipsoid ++ encode rs, rfl⟩ vs = some (.inr ys, p.batch)

theorem charged (r : Residual k) (rs : Queue k) (hl : live (r :: rs))
    {ys : Bits} {t : ℕ} (hv : serve r rs hl = some (.inr ys, t)) :
    ∃ p, Details r rs ys p ∧ t = p.sum := by
  have hr : MarkerResidual.Active r := hl _ List.mem_cons_self
  have h : Active k (view r (encode rs)) := ⟨r, _, rfl, hr⟩
  obtain ⟨d, a, u, ha, _, hu, ht⟩ := LayerVisit.continuing r _ hr h hv
  obtain ⟨xs, w, hx, hw, hcost⟩ := copies r _ hr h ha
  obtain ⟨i, hi, _⟩ := CertificateReader.body d.val
  rw [← CompactSigned.int_eq] at hi
  simp only [ReturnControl.direction, hi, Option.bind_eq_bind, Option.bind_some,
    TagReader.end_test, ↓reduceIte] at hu
  rcases he : ReturnControl.expand r.s d.val with _ | ⟨vs, j⟩
  · rw [he] at hu; cases hu
  rw [he, Option.bind_some] at hu
  dsimp only at hu
  rcases hb : ReturnControl.batch k r.s (Retained.left r (encode rs))
      ⟨r.path, ResidualFrame.pack r.ellipsoid ++ encode rs, rfl⟩ vs with _ | ⟨y, l⟩
  · rw [hb] at hu; cases hu
  rw [hb] at hu
  cases hu
  refine ⟨⟨xs.length, w, (true :: vector d.val).length, i, j, l⟩,
    ⟨d, xs, vs, hx, rfl, rfl, hw, hi, he, projection _ hr.1.1 _ d.2.1 vs j he, hb⟩, ?_⟩
  simp only [Parts.sum]
  omega

end FlatnessBits.LayerInvoice
