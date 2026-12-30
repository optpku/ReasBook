/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap04.section_4_8_2.ch4_sec4_8_2_theorem_4_36.Check

/-! Uniform witness length in the external input encoding. The supplied
vertex bound counts integral x coordinates in integer encoding. Storing
them in rational fields adds one denominator bit per coordinate. -/
namespace MILP436
open ChapterOneCheck EncodingSize Polynomial Finset

lemma compact_bits (s : Input) : bits (compact s) ≤ bits s := by
  unfold compact
  split
  · simp only [bits,rationalMatrix,rationalVector,univ_eq_empty,sum_empty,Nat.size_zero]
    omega
  · exact le_rfl

lemma dimensions (s : Input) : (compact s).n + (compact s).p ≤ bits s := by
  unfold compact
  split
  · exact Nat.zero_le _
  next hm =>
    let i : Fin s.m := ⟨0,Nat.pos_of_ne_zero hm⟩
    have h := (dimension (s.A i)).trans (row s.A i)
    have g := (dimension (s.G i)).trans (row s.G i)
    unfold bits; omega

lemma coeff (s : Input) :
    (∀ i j, rational (s.A i j) ≤ bits s) ∧
    (∀ i j, rational (s.G i j) ≤ bits s) ∧
    (∀ i, rational (s.b i) ≤ bits s) :=
  ⟨fun i j => (entry _ _).trans ((row _ _).trans (by unfold bits; omega)),
   fun i j => (entry _ _).trans ((row _ _).trans (by unfold bits; omega)),
   fun i => (entry _ _).trans (by unfold bits; omega)⟩

def encode (s : Input) (x : Fin s.n → ℤ) (y : Fin s.p → ℚ) : Table s :=
  ⟨fun i => (x i : ℚ),y⟩

lemma encode_length (s : Input) (x : Fin s.n → ℤ) (y : Fin s.p → ℚ) :
    length (encode s x y) = integerVector x + rationalVector y + s.n := by
  have h (i : Fin s.n) : rational (x i : ℚ) = integer (x i) + 1 := by
    rw [LP.IntegerSystem.rat_size,integer]
  simp only [length,encode,rationalVector,integerVector,h,sum_add_distrib,
    sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  omega

lemma encode_point (s : Input) (x : Fin s.n → ℤ) (y : Fin s.p → ℚ) :
    point (encode s x y) = ((fun i => (x i : ℝ)),fun j => (y j : ℝ)) := by
  ext <;> simp [point,encode,LP.rv]

theorem complete :
    ∃ p : Polynomial ℕ, ∀ s : Input, feasible s →
      ∃ w : Table (compact s), length w ≤ p.eval (bits s) ∧ (verify s w).1 = true := by
  obtain ⟨q,hq⟩ := mixed_integer_linear_feasibility_has_polynomially_bounded_certificate
  refine ⟨q.comp (2*X) + X,?_⟩
  intro s hs
  let a := compact s
  obtain ⟨ha,hg,hb⟩ := coeff a
  obtain ⟨x,y,hxy,hl⟩ := hq a.A a.G a.b (bits a) ha hg hb ((compact_iff s).mp hs)
  refine ⟨encode a x y,?_,(check_iff a _).mpr ?_⟩
  · rw [encode_length,eval_add,eval_comp,eval_mul,eval_ofNat,eval_X]
    have h1 : a.n+a.p ≤ bits s := dimensions s
    have h2 : bits a ≤ bits s := compact_bits s
    exact Nat.add_le_add (hl.trans (LP.poly_mono q (by omega))) ((Nat.le_add_right _ _).trans h1)
  · rw [encode_point]
    exact hxy

end MILP436
