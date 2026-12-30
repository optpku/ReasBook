/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DescentInput

/-! Replaying a residual witness. The polynomial is in the original
system length plus the supplied point length. It counts the descent
subroutines and the affine bit arithmetic, not a residual search. -/
namespace FlatnessBits.DescentReplay
open Polynomial LiftPath DescentResult DescentInput
open BranchSearch (points)
open Binary (pathPolynomial)
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

theorem cost (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (U : Matrix (Fin m) (Fin n) ℚ) (v : Fin m → ℚ) (a : Result n) (t : ℕ),
    DescentInput.run (system U v) = some (⟨n, a⟩, t) →
    t + payload a ≤ p.eval (rational_linear_system_encoding_size U v) := by
  obtain ⟨p, hp⟩ := DescentInput.textbook n
  refine ⟨p, ?_⟩
  intro m U v a t h
  obtain ⟨z, w, hz, _, hb⟩ := hp U v
  obtain ⟨e, rfl⟩ := Prod.mk.inj (Option.some.inj (hz.symm.trans h))
  have : z = a := eq_of_heq (Sigma.mk.inj e).2
  exact this ▸ hb

theorem witness (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (U : Matrix (Fin m) (Fin n) ℚ) (v : Fin m → ℚ) (r : Residual n) (t : ℕ),
    DescentInput.run (system U v) = some (⟨n, .pending r⟩, t) →
    ∀ z ∈ points r.s.A r.s.b, ∃ w, r.path.replay z = some w ∧ w.point ∈ points U v ∧
      w.trace.length + r.s.n = n ∧
      t + w.ticks + EncodingSize.integerVector w.point ≤
        p.eval (rational_linear_system_encoding_size U v + EncodingSize.integerVector z) := by
  obtain ⟨p, hp⟩ := cost n
  refine ⟨p + (pathPolynomial n).comp (p+X) + C n.factorial * (p+X), ?_⟩
  intro m U v r t ht z hz
  have h := hp U v (.pending r) t ht
  have hr := (DescentInput.valid U v ht).2.2.1
  obtain ⟨w, hw, hm, hb, hs, hd⟩ := DescentResult.recover U v r hr z hz
  let x := rational_linear_system_encoding_size U v
  let y := EncodingSize.integerVector z
  have hu : t + r.path.size ≤ p.eval (x+y) :=
    (Nat.add_le_add_left (Nat.le_add_right _ _) _).trans
      (h.trans (evalMono p (Nat.le_add_right x y)))
  have hsize : w.dataSize ≤ (p+X).eval (x+y) := by
    rw [hs, eval_add, eval_X]
    exact Nat.add_le_add ((Nat.le_add_left _ _).trans hu) (Nat.le_add_left _ _)
  refine ⟨w, hw, hm, hd, ?_⟩
  rw [eval_add, eval_add, eval_comp, eval_mul, eval_C]
  refine Nat.add_le_add (Nat.add_le_add ((Nat.le_add_right _ _).trans hu) ?_)
    (hb.size.trans (Nat.mul_le_mul_left _ hsize))
  have hx := hb.total
  rw [← Binary.eval_pathPolynomial] at hx
  exact hx.trans (evalMono _ hsize)

theorem rejected {t : ℕ}
    (h : DescentInput.run (system A b) = some (⟨n, .infeasible⟩, t)) :
    ¬ contains_integral_point (rational_matrix_polyhedron A b) :=
  DescentInput.valid A b h

theorem found {z : Fin n → ℤ} {t : ℕ}
    (h : DescentInput.run (system A b) = some (⟨n, .found z⟩, t)) :
    z ∈ points A b :=
  DescentInput.valid A b h

end FlatnessBits.DescentReplay
