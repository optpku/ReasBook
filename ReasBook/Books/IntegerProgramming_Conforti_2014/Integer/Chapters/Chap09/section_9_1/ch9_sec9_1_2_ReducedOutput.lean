/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FrameInput
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReducedSearch
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_EmitExpression
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReducedInverse

/-! Preserve the actual rounding result and number of inspected candidates.
The inverse uses reduced expressions. Each final entry goes straight from
its expression to the self-delimiting bit stream. -/
namespace FlatnessBits.ReducedOutput
open Polynomial FlatnessGeometry FrameRounding
open Columns (Shape)
open scoped Matrix
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def run : Option (Bits × ℕ × ℕ) := do
  let ((B,u),(D,a),c,t) ← ReducedSearch.run A b
  let (W,r) ← ReducedInverse.run B
  let (y,s) ← EmitExpression.back B W u D a
  return (y,c,t+r+s)

theorem polynomial (d : ℕ) : ∃ (p : Polynomial ℕ) (k : ℕ), ∀ {r : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ),
    (interior (rational_matrix_polyhedron U v)).Nonempty →
    IsCompact (rational_matrix_polyhedron U v) →
    ∃ y c t, run U v = some (y,c,t) ∧ Valid U v y ∧ c ≤ k ∧
      t + y.length ≤ p.eval (VertexBudget.size U v) ∧
      ∃ s, FrameRounding.solve U v = some (y,c,s) := by
  obtain ⟨f₀,k,hf⟩ := FrameSearch.polynomial d
  obtain ⟨g,hg⟩ := ReducedInverse.polynomial d
  obtain ⟨q,hq⟩ := EmitExpression.polynomial d
  let f := ReductionBudget.transform f₀
  let l := f + g.comp f
  refine ⟨l + q.comp l,k,?_⟩
  intro r U v hi hc
  obtain ⟨B,u,C,a,c,t₀,he₀,hd,hcheck,hc',ht₀⟩ := hf U v hi hc
  obtain ⟨t,he,hh⟩ := ReducedSearch.simulate U v _ _ _ _ _ he₀
  have ht : t + rational_matrix_encoding_size B + EncodingSize.rationalVector u +
      rational_linear_system_encoding_size (innerMatrix C) a ≤ f.eval (VertexBudget.size U v) := by
    simp only [add_assoc] at ht₀ ⊢
    exact ReductionBudget.transfer hh ht₀
  let W := Checked.shapeInverse B
  let s := VertexBudget.size U v
  let D := innerMatrix C
  obtain ⟨r',hr,hr'⟩ := hq B W u D a
  refine ⟨system (D * W) (u + B *ᵥ a),c,t+ReducedInverse.cost B+r',?_,
    transported U v B u C a hd hcheck,hc',?_,?_⟩
  · unfold W D at hr
    simp only [run,he,Option.bind_eq_bind,Option.bind_some,ReducedInverse.execution B hd,hr]
    rfl
  · have hb : rational_matrix_encoding_size B ≤ f.eval s := by unfold s; omega
    have hw : ReducedInverse.cost B + rational_matrix_encoding_size W ≤ g.eval (f.eval s) :=
      (hg B hd).trans (evalMono _ hb)
    have hz : t + ReducedInverse.cost B + (rational_matrix_encoding_size B +
        rational_matrix_encoding_size W + EncodingSize.rationalVector u +
        rational_linear_system_encoding_size D a) ≤ l.eval s := by
      simp only [l,eval_add,eval_comp]
      change t + _ + _ + rational_linear_system_encoding_size D a ≤ f.eval s at ht
      omega
    have hs := hr'.trans (evalMono q ((Nat.le_add_left _ _).trans hz))
    rw [eval_add,eval_comp]
    change _ ≤ l.eval s + q.eval (l.eval s)
    omega
  · refine ⟨t₀+WordShapeInverse.cost B+WordBackMap.cost B W u D a,?_⟩
    simp only [FrameRounding.solve,he₀,Option.bind_eq_bind,Option.bind_some,
      WordShapeInverse.execution B hd,WordBackMap.execution]
    rfl

end FlatnessBits.ReducedOutput
