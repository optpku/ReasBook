/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerWireRoute

namespace FlatnessBits.LayerWireLimit
open Binary BranchSearch Polynomial
open DescentControl (Eligible)
open ProjectionPolynomial (size)
variable {m n : ℕ}

open FixedProjection (direction)
open LayerWireRoute LayerWireFixed

theorem certified (n : ℕ) (f : Handler) (missing : Bits) (q : Polynomial ℕ) :
    ∃ p : Polynomial ℕ, ∀ {m : ℕ} (A : Matrix (Fin m) (Fin (n+1)) ℚ)
    (b : Fin m → ℚ) (P : Bits → Prop),
    IsCompact (rational_matrix_polyhedron A b) →
    interior (rational_matrix_polyhedron A b) = ∅ →
    (rational_matrix_polyhedron A b = ∅ → P missing) →
    (∀ i, scan A b = some i → ∃ y v,
      f (DirectionBits.input A b (direction A i)) = some (y,v) ∧ P y ∧
        v ≤ q.eval (size A b (direction A i))) →
    ∃ y w, route f missing (system A b) = some (y,w) ∧ P y ∧
      w ≤ p.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨a,ha⟩ := CanonicalInput.encoded
  obtain ⟨r,hr⟩ := RowClassification.detailed n
  let len : Polynomial ℕ := 5*X + C (2*(n+1).size+2)
  refine ⟨(5*len+3+a.comp len)+(r+C (2*missing.length+2)+budget n+q.comp (width n)),?_⟩
  intro m A b P hc hi hz hf
  obtain ⟨u,hu,bu⟩ := ha ⟨m,n+1,A,b⟩
  obtain ⟨k,t,ht,bt,hk⟩ := hr A b
  obtain ⟨y,v,hv,hy,bv⟩ := classified f missing P A b hc hi hz q hf ht hk
  refine ⟨y,_,routed f missing A b hu hv,hy,?_⟩
  have h : (system A b).length ≤ len.eval (rational_linear_system_encoding_size A b) := by
    simp only [len,eval_add,eval_mul,eval_ofNat,eval_X,eval_C]
    exact (size_bounds A b).2
  rw [eval_add]
  apply Nat.add_le_add
  · rw [eval_add,eval_add,eval_mul,eval_ofNat,eval_ofNat,eval_comp]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ h) le_rfl) (bu.trans (evalMono _ h))
  · simp only [eval_add,eval_comp,eval_C]
    exact bv.trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add bt le_rfl) le_rfl) le_rfl)

end FlatnessBits.LayerWireLimit
