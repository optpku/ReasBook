/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PointEncoding
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DirectionCharge

/-! Given an integral point of the remaining system, account for its
encoding, the arithmetic of replaying every substitution and the size
of the resulting witness in the original coordinates. -/
namespace FlatnessBits.PointCharge
open LiftPath Polynomial

theorem local_cost (k : ℕ) : ∃ p : Polynomial ℕ, ∀ (r : Residual k),
    r.ready → ∀ z : IntegralPointCertificate (rational_matrix_polyhedron r.s.A r.s.b),
    ∃ w, r.path.replay z.1 = some w ∧ w.point ∈ r.image ∧
      w.ticks + EncodingSize.integerVector w.point + EncodingSize.integerVector z.1 ≤
        p.eval r.costSize := by
  obtain ⟨p, hp⟩ := PointEncoding.uniform
  let q := p.comp (X + X)
  let data := X + q
  refine ⟨(Binary.pathPolynomial k).comp data + C k.factorial * data + q, ?_⟩
  intro r hr z
  have hd := DirectionCharge.dimension r.s.A r.s.b hr.1
  have hv : VertexBudget.size r.s.A r.s.b ≤ r.costSize + r.costSize := by
    unfold VertexBudget.size Residual.costSize
    omega
  have hz : EncodingSize.integerVector z.1 ≤ q.eval r.costSize := by
    unfold q
    rw [eval_comp, eval_add, eval_X]
    exact (hp r.s.A r.s.b hr.1 z).trans (evalMono _ hv)
  obtain ⟨w, hw, hpoint, hb, hs, _⟩ := r.path.exact z.1
  have hs' : w.dataSize ≤ data.eval r.costSize := by
    unfold data
    rw [hs, eval_add, eval_X]
    exact Nat.add_le_add (Nat.le_add_right _ _) hz
  refine ⟨w, hw, ⟨z.1, z.2, hpoint.symm⟩, ?_⟩
  rw [eval_add, eval_add, eval_comp, eval_mul, eval_C]
  have ht := hb.total
  rw [← Binary.eval_pathPolynomial] at ht
  exact Nat.add_le_add (Nat.add_le_add (ht.trans (evalMono _ hs'))
    (hb.size.trans (Nat.mul_le_mul_left _ hs'))) hz

end FlatnessBits.PointCharge
