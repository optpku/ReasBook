/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DetSandwich
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DetRowSize
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordPolynomial

/-! Fixed-dimension polynomial bound for the instruction receipts used
to check the two inclusions with determinant expressions. Excludes
projection, construction of input words and expressions, and control. -/
namespace FlatnessBits.DetPolynomial
open Polynomial FlatnessGeometry FractionExpr
open Columns (Shape)
open WordSandwich (size)

noncomputable def scaled : Polynomial ℕ := 3*X + X*(X*(2*(X+1)+1))

theorem scale_bound {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (C : Shape n) (a : Fin n → ℚ) :
    n + rational_linear_system_encoding_size A b +
      rational_linear_system_encoding_size (innerMatrix C) a ≤ scaled.eval (size A b C a) := by
  have h := InnerLength.scaled C
  have hn := WordSandwich.size_dim A b C a
  simp only [scaled,eval_X,eval_add,eval_mul,eval_one,eval_ofNat]
  have hmul : n * (n * (2 * (n+1) + 1)) ≤ size A b C a *
      (size A b C a * (2 * (size A b C a + 1) + 1)) := by gcongr
  unfold size rational_linear_system_encoding_size at *
  omega

theorem weights (n : ℕ) :
    ∃ p : Polynomial ℕ, ∀ {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (C : Shape n) (a : Fin n → ℚ),
    let w := p.eval (size A b C a)
    weight (DetExpr.expr C) ≤ w ∧
    (∀ e ∈ DetSandwich.innerRows A b C a, weight e ≤ w) ∧
    (∀ r, weight (DetRows.denom A r) ≤ w ∧
      (∀ e ∈ DetRows.rows A b r, weight e ≤ w) ∧ weight (DetRows.gap A b C a r) ≤ w) := by
  obtain ⟨p,hp⟩ := DetExpr.polynomial n
  obtain ⟨q,hq⟩ := DetInner.polynomial n
  obtain ⟨u,hu⟩ := DetRowSize.polynomial n
  refine ⟨p + q.comp scaled + u,?_⟩
  intro m A b C a
  dsimp only
  rw [eval_add,eval_add,eval_comp]
  refine ⟨?_,?_,?_⟩
  · have h := (hp C).trans (evalMono p
      (show rational_matrix_encoding_size C ≤ size A b C a by
        unfold size rational_linear_system_encoding_size
        omega))
    omega
  · intro e he
    have h := (hq A b (innerMatrix C) a e he).trans (evalMono q (scale_bound A b C a))
    omega
  · intro r
    obtain ⟨hd,hr,hg⟩ := hu A b C a r
    exact ⟨hd.trans (Nat.le_add_left _ _),fun e he ↦ (hr e he).trans (Nat.le_add_left _ _),
      hg.trans (Nat.le_add_left _ _)⟩

noncomputable def envelope (n : ℕ) (w : Polynomial ℕ) : Polynomial ℕ :=
  let base := 2 * WordPolynomial.limit (w + 6)
  let cost := WordPolynomial.limit w
  base + X*2*cost + X^n*(base + X*cost + cost)

theorem envelope_eval (n : ℕ) (p : Polynomial ℕ) (s : ℕ) :
    (envelope n p).eval s = DetSandwich.budget s n (p.eval s) := by
  simp only [envelope, WordPolynomial.limit_eval, eval_add, eval_mul, eval_pow,
    eval_X, eval_ofNat, DetSandwich.budget, DetOuter.rowLimit]

theorem polynomial (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (C : Shape n) (a : Fin n → ℚ),
    DetSandwich.subtotal A b C a ≤ p.eval (size A b C a) := by
  obtain ⟨w,hw⟩ := weights n
  refine ⟨envelope n w,?_⟩
  intro m A b C a
  obtain ⟨hd,hi,ho⟩ := hw A b C a
  rw [envelope_eval]
  apply (DetSandwich.bound A b C a _ hd hi ho).trans
  have hm := WordSandwich.size_rows A b C a
  unfold DetSandwich.budget DetOuter.rowLimit
  gcongr

theorem certified (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (C : Shape n) (a : Fin n → ℚ),
    ∃ t, DetSandwich.test A b C a = some (ExactRounding.check A b C a, t) ∧
      t ≤ p.eval ((system A b).length + (system C a).length) := by
  obtain ⟨p,hp⟩ := polynomial n
  refine ⟨p,?_⟩
  intro m A b C a
  refine ⟨_,DetSandwich.execution A b C a,(hp A b C a).trans (evalMono p ?_)⟩
  have hn := vector_size_ge a
  rw [size,system_length,system_length]
  unfold rational_linear_system_encoding_size
  omega

end FlatnessBits.DetPolynomial
