/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_EmitFields
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_EmitBackMap

/-! Direct output from a rational expression. The unreduced words
are passed to the gcd routine and the quotient words to the emitters. -/
namespace FlatnessBits.EmitExpression
open Binary Polynomial FractionExpr
open Columns (Shape)
open scoped Matrix

def run (e : Expr) : Option (Bits × ℕ) := do
  let (x,y,t) ← FractionEval.eval (weight e) e
  let (f,u) ← WordReduce.run x y
  let (zs,v) ← EmitFields.run f
  return (zs,t+u+v)

def cost (e : Expr) :=
  FractionEval.charge (weight e) e + WordReduce.cost (weight e) (num e) (den e).natAbs +
    EmitFields.cost (weight e) (num e) (den e).natAbs

theorem execution (e : Expr) : run e = some (rational (val e),cost e) := by
  obtain ⟨ha,hb⟩ := fits e
  have hd : (den e).natAbs.size + 1 ≤ weight e := by rw [EncodingSize.integer_eq] at hb; omega
  have hp : (den e).natAbs ≠ 0 := mt Int.natAbs_eq_zero.mp (den_pos e).ne'
  have he : ((den e).natAbs : ℤ) = den e := Int.natAbs_of_nonneg (den_pos e).le
  have hr := WordReduce.execution _ _ _ ha hd hp
  have ho := EmitFields.execution _ _ _ ha hd hp
  rw [he] at hr
  rw [he,value] at ho
  simp only [run,FractionEval.execution e _ le_rfl,Option.bind_eq_bind,Option.bind_some,hr,ho]
  rfl

noncomputable def limit : Polynomial ℕ :=
  WordPolynomial.limit X + WordReduce.limit + (30*X+30)

theorem bound (e : Expr) : cost e ≤ limit.eval (weight e) := by
  obtain ⟨ha,hb⟩ := fits e
  have hd : (den e).natAbs.size + 1 ≤ weight e := by rw [EncodingSize.integer_eq] at hb; omega
  have hp : (den e).natAbs ≠ 0 := mt Int.natAbs_eq_zero.mp (den_pos e).ne'
  simp only [cost,limit,eval_add,eval_mul,eval_X,eval_ofNat,WordPolynomial.limit_eval]
  exact Nat.add_le_add (Nat.add_le_add (FractionValue.bound e) (WordReduce.bound _ _ _ hd))
    (EmitFields.bound _ _ _ ha hd hp)

def back {n : ℕ} (B W : Shape n) (u : Fin n → ℚ) (D : Shape n) (a : Fin n → ℚ) :=
  EmitBackMap.run run B W u D a

theorem polynomial (d : ℕ) : ∃ p : Polynomial ℕ,
    ∀ (B W : Shape d) (u : Fin d → ℚ) (D : Shape d) (a : Fin d → ℚ),
    ∃ t, back B W u D a = some (system (D * W) (u + B *ᵥ a),t) ∧
      t + (system (D * W) (u + B *ᵥ a)).length ≤
      p.eval (rational_matrix_encoding_size B + rational_matrix_encoding_size W +
        EncodingSize.rationalVector u + rational_linear_system_encoding_size D a) := by
  obtain ⟨p,hp⟩ := EmitBackMap.polynomial run limit (fun e ↦ ⟨_,execution e,bound e⟩) d
  obtain ⟨q,hq⟩ := WordBackMap.polynomial d
  refine ⟨p+q,?_⟩
  intro B W u D a
  obtain ⟨t,ht,hs⟩ := hp B W u D a
  refine ⟨t,ht,?_⟩
  rw [eval_add]
  exact Nat.add_le_add hs ((Nat.le_add_left _ _).trans (hq B W u D a))

end FlatnessBits.EmitExpression
