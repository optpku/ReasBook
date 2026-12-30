/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FrameStart
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_NormalOutput

/-! Rounding in simplex coordinates. The same program handles all
dimensions. Only the proof of the arithmetic bound uses a dimension-specific
constant for the number of inspected ellipsoids. -/
namespace FlatnessBits.FrameSearch
open FrameDet FrameBody Polynomial RationalGrid FlatnessGeometry
open Columns (Shape)
open scoped Matrix
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def run : Option (Data n × Data n × ℕ × ℕ) := do
  let (f,(U,v),t) ← FrameStart.run A b
  let (ans,s) := ScaledSearch.run U v
  let (p,c) ← ans
  return (f,p,c,t+s)

theorem polynomial (d : ℕ) : ∃ (p : Polynomial ℕ) (k : ℕ), ∀ {r : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ),
    (interior (rational_matrix_polyhedron U v)).Nonempty →
    IsCompact (rational_matrix_polyhedron U v) →
    ∃ (B : Shape d) (u : Point d) (C : Shape d) (a : Point d) (c t : ℕ),
      run U v = some ((B,u),(innerMatrix C,a),c,t) ∧ IsUnit B.det ∧
      ExactRounding.check (U * B) (v - U *ᵥ u) C a = true ∧ c ≤ k ∧
      t + rational_matrix_encoding_size B + EncodingSize.rationalVector u +
        rational_linear_system_encoding_size (innerMatrix C) a ≤
        p.eval (VertexBudget.size U v) := by
  obtain ⟨f,hf⟩ := FrameStart.polynomial d
  obtain ⟨q,hq⟩ := UniformGrid.polynomial d
  obtain ⟨k,hk⟩ := UniformGrid.count d
  obtain ⟨l,hl⟩ := NormalOutput.bounded d
  refine ⟨f + q.comp (5*f+C (2*d.size+2)) + C l,k,?_⟩
  intro r U v hi hc
  obtain ⟨B,u,t,he,hd,hn,ht⟩ := hf U v hi hc
  let M := U * B
  let b' := v - U *ᵥ u
  let g := UniformGrid.full hn
  let h := UniformGrid.compact M b' hn
  let y := RoundingSearch.generate M b' g h
  let c := ScaledBound.attempts M b' g h
  let s := (ScaledSearch.run M b').2
  refine ⟨B,u,y.1,y.2,c,t+s,?_,hd,?_,hk M b' hn,?_⟩
  · rw [run,he]
    have e : (ScaledSearch.run M b').1 = some (ScaledInspect.scaled y,c) := by
      rw [ScaledSearch.success M b' g h]
    change ((ScaledSearch.run M b').1.bind fun z ↦ some ((B,u),z.1,z.2,t+s)) = _
    rw [e]
    rfl
  · exact (ExactRounding.check_iff _ _ _ _).mpr (RoundingSearch.correct M b' g h)
  · have hlen : (system M b').length ≤ 5 * f.eval (VertexBudget.size U v) +
        (2*d.size+2) := by
      have ht' : rational_linear_system_encoding_size M b' ≤ f.eval (VertexBudget.size U v) :=
        (Nat.le_add_left _ _).trans ht
      have := (size_bounds M b').2
      omega
    have hs : s ≤ q.eval (5*f.eval (VertexBudget.size U v)+(2*d.size+2)) :=
      (hq M b' hn).trans (evalMono _ hlen)
    have ho : rational_linear_system_encoding_size (innerMatrix y.1) y.2 ≤ l := hl M b' hn
    simp only [eval_add,eval_comp,eval_mul,eval_ofNat,eval_C]
    omega

end FlatnessBits.FrameSearch
