/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DescentShared

namespace FlatnessBits.DescentCost
open DescentJobs DescentSplice BranchSearch LayerSlices Binary Polynomial
open LayerBatch (record mass expected)
variable {m n : ℕ}
open DescentShared (raw)
open ProjectionPolynomial (size)

/-- The length of the shared input, all bit steps of serialization, and
the measured arithmetic subtotal. Forming the shared input from the
arithmetic result is still a separate operation. -/
theorem certified (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ),
    IsCompact (rational_matrix_polyhedron A b) → ∀ d, DescentControl.Eligible A b d →
    ∃ r t u, ProjectedLayers.run A b d (system A b) = some (r,t) ∧
      DescentBudget.write r = jobs A b d ∧
      run (DescentShared.machine n).code (raw A b d) ((DescentShared.machine n).fuel (raw A b d).length) =
        some (jobs A b d,u) ∧ (jobs A b d).length < u ∧
      t + (raw A b d).length + u ≤ p.eval (size A b d) := by
  obtain ⟨p,hp⟩ := DescentBudget.certified n
  obtain ⟨q,hq⟩ := (DescentShared.machine n).polynomial
  let h := 2*p+1
  refine ⟨p+h+q.comp h,?_⟩
  intro m A b hc d hd
  obtain ⟨r,t,ht,hr,hb⟩ := hp A b hc d hd
  obtain ⟨he,hl⟩ := DescentShared.ready A b hc d hd
  obtain ⟨u,hu,ho,hf⟩ := BitRoutine.measured he
  have hx : (raw A b d).length ≤ h.eval (size A b d) := by
    simp only [h,eval_add,eval_mul,eval_ofNat,eval_one]
    omega
  refine ⟨r,t,u,ht,hr,hu,ho,?_⟩
  rw [eval_add,eval_add,eval_comp]
  rw [← hq] at hf
  exact Nat.add_le_add (Nat.add_le_add (by omega) hx) (hf.trans (evalMono _ hx))

def bottom := (DescentShared.machine 0).seq (runner DescentExit.leaf)

/-- At the last positive dimension the entire processing of a shared
batch, including rejecting infeasible children, needs no arithmetic oracle. -/
theorem bottom_ok (A : Matrix (Fin m) (Fin 1) ℚ) (b : Fin m → ℚ)
    (hc : IsCompact (rational_matrix_polyhedron A b))
    (d : FlatDirectionCertificate (rational_matrix_polyhedron A b))
    {vs : BranchTape.Queue 1} {w : ℕ}
    (he : @ReturnControl.expand LayerFeed.driver ⟨m,1,A,b⟩ d.val = some (vs,w)) :
    bottom.Emits (raw A b d.val) (PortProject.packets vs) :=
  BitRoutine.chain (DescentShared.ready A b hc d.val (.inr ⟨d,rfl⟩)).1
    (DescentProjection.projected DescentExit.leaf_ok A b d.val
      (LayerInvoice.projection ⟨m,1,A,b⟩ hc d.val d.2.1 vs w he))

end FlatnessBits.DescentCost
