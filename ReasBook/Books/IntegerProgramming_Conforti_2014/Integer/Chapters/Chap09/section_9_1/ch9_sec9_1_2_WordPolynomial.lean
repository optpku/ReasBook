/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordSandwich
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_InnerLength
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_VertexLength

/-! For every fixed dimension, the metered arithmetic in the two
inclusions has a polynomial bound in the input and proposed rounding data.
This statement does not cover the production of those data. -/
namespace FlatnessBits.WordPolynomial
open Polynomial WordSandwich
open Columns (Shape)

noncomputable def limit (p : Polynomial ℕ) : Polynomial ℕ :=
  12*p^4 + 39*p^3 + 41*p^2 + 14*p + 3

theorem limit_eval (p : Polynomial ℕ) (s : ℕ) :
    (limit p).eval s = FractionCost.limit (p.eval s) := by
  simp only [limit,FractionCost.limit,eval_add,eval_mul,eval_pow,eval_ofNat]

noncomputable def envelope (n : ℕ) (p : Polynomial ℕ) : Polynomial ℕ :=
  let w := 2*(9*p+8) + 10 + p*(2*(9*p+8)+4)
  X * 2 * limit w +
    X^n * (p * limit (9*p+8) + limit (11+2*p+p*(12+26*p)))

theorem envelope_eval (n : ℕ) (p : Polynomial ℕ) (s : ℕ) :
    (envelope n p).eval s =
      s * 2 * FractionCost.limit (WordInner.width (p.eval s)) +
      s^n * WordOuter.rowLimit (p.eval s) := by
  simp only [envelope,WordInner.width,WordOuter.rowLimit,WordMembership.ballLimit,
    limit_eval,eval_X,eval_add,eval_mul,eval_pow,eval_ofNat]

theorem polynomial (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (C : Shape n) (a : Fin n → ℚ),
    subtotal A b C a ≤ p.eval (size A b C a) := by
  obtain ⟨u,hu⟩ := InnerLength.polynomial
  obtain ⟨v,hv⟩ := VertexLength.polynomial
  let p : Polynomial ℕ := X + u + v
  refine ⟨envelope n p,?_⟩
  intro m A b C a
  let s := size A b C a
  have hm := size_rows A b C a
  have he : p.eval s = s + u.eval s + v.eval s := by simp [p]
  have hi (hc : IsUnit C.det) :=
    (hu C hc).trans (evalMono u (show n + rational_matrix_encoding_size C ≤ s by
      unfold s size rational_linear_system_encoding_size
      omega))
  have ho (r : Fin n → Fin m) (hr : IsUnit (A.submatrix r id).det) :=
    (hv A b r hr).trans (evalMono v (show n + rational_linear_system_encoding_size A b ≤ s by
      unfold s size
      omega))
  rw [envelope_eval]
  refine (bound A b C a (p.eval s) ?_ ?_).trans ?_
  · intro hc
    have h := hi hc
    rw [he]
    unfold WordInner.size
    have : n + rational_linear_system_encoding_size A b + EncodingSize.rationalVector a ≤ s := by
      unfold s size rational_linear_system_encoding_size
      omega
    omega
  · intro r hr
    have h := ho r hr
    have h₁ : rational_linear_system_encoding_size A b ≤ s := by unfold s size; omega
    have h₂ : rational_linear_system_encoding_size C a ≤ s := by unfold s size; omega
    rw [he]
    unfold WordMembership.size
    constructor <;> omega
  · exact Nat.add_le_add
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm))
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm n))

theorem certified (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (C : Shape n) (a : Fin n → ℚ),
    ∃ t, test A b C a = some (ExactRounding.check A b C a, t) ∧
      t ≤ p.eval ((system A b).length + (system C a).length) := by
  obtain ⟨p,hp⟩ := polynomial n
  refine ⟨p,?_⟩
  intro m A b C a
  refine ⟨_,execution A b C a,(hp A b C a).trans (evalMono p ?_)⟩
  have hn := vector_size_ge a
  rw [size,system_length,system_length]
  unfold rational_linear_system_encoding_size
  omega

end FlatnessBits.WordPolynomial
