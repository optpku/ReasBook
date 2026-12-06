/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Exercise_16_10_3_Cbrt

/-!
# The conjugate form of elements of `ℚ[√2]`

The explicit coordinate element `a + b√2` of `ℚ[√2]` from Example 16.9.3 (source Example 16.17),
together with the inverse `(a/c) - (b/c)√2`, where `c = a ^ 2 - 2 * b ^ 2`.
The printed plus sign (PDF p. 457) is a typo: for `a=0`, `b=1`, it would give
a product of `-1`. The negative coordinate gives the actual conjugate divided by the norm.
-/

@[expose] public section

namespace Ch16

/-- Membership in `ℚ[√2]` of `u + v * √2` for rational `u, v`, expressed directly from the
generating element. -/
public theorem sqrtTwo_mem_add (u v : ℚ) :
    (algebraMap ℚ ℝ u + algebraMap ℚ ℝ v * Real.sqrt 2) ∈
      Algebra.adjoin ℚ ({Real.sqrt 2} : Set ℝ) := by
  let A := Algebra.adjoin ℚ ({Real.sqrt 2} : Set ℝ)
  have rootMem : Real.sqrt 2 ∈ A := Algebra.subset_adjoin (Set.mem_singleton _)
  exact A.add_mem (A.algebraMap_mem u) (A.mul_mem (A.algebraMap_mem v) rootMem)

/-- The element `a + b√2` of `ℚ[√2]`. -/
public noncomputable def sqrtTwoAdd (a b : ℚ) : Algebra.adjoin ℚ ({Real.sqrt 2} : Set ℝ) :=
  ⟨algebraMap ℚ ℝ a + algebraMap ℚ ℝ b * Real.sqrt 2, sqrtTwo_mem_add a b⟩

/-- `sqrtTwoAdd a b` is the source's element `a + b√2`. -/
public theorem sqrtTwoAdd_coe (a b : ℚ) :
    ((sqrtTwoAdd a b : Algebra.adjoin ℚ ({Real.sqrt 2} : Set ℝ)) : ℝ) =
      (a : ℝ) + (b : ℝ) * Real.sqrt 2 := rfl

/-- For `a, b : ℚ` with `c = a ^ 2 - 2 * b ^ 2`, the element
`(a/c) - (b/c)√2` of `ℚ[√2]`, which is the inverse of `a + b√2` when `c ≠ 0`. -/
public noncomputable def sqrtTwoConj (a b : ℚ) : Algebra.adjoin ℚ ({Real.sqrt 2} : Set ℝ) :=
  sqrtTwoAdd (a / (a ^ 2 - 2 * b ^ 2)) (-(b / (a ^ 2 - 2 * b ^ 2)))

/-- The explicit formula for `sqrtTwoConj`: with `c = a ^ 2 - 2 * b ^ 2`, the conjugate element
`(a/c) - (b/c)√2` has the indicated real value. -/
public theorem sqrtTwoConj_coe (a b : ℚ) :
    ((sqrtTwoConj a b : Algebra.adjoin ℚ ({Real.sqrt 2} : Set ℝ)) : ℝ) =
      ((a / (a ^ 2 - 2 * b ^ 2) : ℚ) : ℝ) - ((b / (a ^ 2 - 2 * b ^ 2) : ℚ) : ℝ) * Real.sqrt 2 := by
  rw [sqrtTwoConj, sqrtTwoAdd_coe]
  push_cast
  ring

/-- The specification of `sqrtTwoConj`: for `c = a ^ 2 - 2 * b ^ 2 ≠ 0`, the element
`sqrtTwoAdd a b` has inverse `sqrtTwoConj a b`. -/
public theorem sqrtTwoConj_spec (a b : ℚ) (h : a ^ 2 - 2 * b ^ 2 ≠ 0) :
    sqrtTwoAdd a b * sqrtTwoConj a b = 1 := by
  apply Subtype.ext
  change (sqrtTwoAdd a b : ℝ) * (sqrtTwoConj a b : ℝ) = 1
  rw [sqrtTwoAdd_coe, sqrtTwoConj_coe]
  push_cast
  have denom : (a : ℝ) ^ 2 - 2 * (b : ℝ) ^ 2 ≠ 0 := by exact_mod_cast h
  calc
    _ = ((a : ℝ) ^ 2 - (b : ℝ) ^ 2 * (Real.sqrt 2) ^ 2) /
        ((a : ℝ) ^ 2 - 2 * (b : ℝ) ^ 2) := by ring
    _ = 1 := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), mul_comm ((b : ℝ) ^ 2) 2, div_self denom]

/-- The inverse relation is symmetric: under `c = a ^ 2 - 2 * b ^ 2 ≠ 0`, also
`sqrtTwoConj a b * sqrtTwoAdd a b = 1`. -/
public theorem sqrtTwoAdd_mul_conj_comm (a b : ℚ) (h : a ^ 2 - 2 * b ^ 2 ≠ 0) :
    sqrtTwoConj a b * sqrtTwoAdd a b = 1 := by
  rw [mul_comm]
  exact sqrtTwoConj_spec a b h

/-- The source's condition "`a, b` not both zero" for `a, b : ℚ` implies
`a ^ 2 - 2 * b ^ 2 ≠ 0`, because `√2` is irrational. -/
public theorem sqrtTwoConj_denom_ne_zero {a b : ℚ} (hab : ¬ (a = 0 ∧ b = 0)) :
    a ^ 2 - 2 * b ^ 2 ≠ 0 := by
  intro h
  by_cases hb : b = 0
  · have ha : a ^ 2 = 0 := by simpa [hb] using h
    exact hab ⟨by by_contra hne; exact pow_ne_zero 2 hne ha, hb⟩
  have hbReal : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have hReal : (a : ℝ) ^ 2 - 2 * (b : ℝ) ^ 2 = 0 := by exact_mod_cast h
  have hSquare : (a : ℝ) ^ 2 = ((b : ℝ) * Real.sqrt 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hSquare with hPositive | hNegative
  · apply irrational_sqrt_two.ne_rat (a / b)
    push_cast
    apply (eq_div_iff hbReal).2
    linarith
  · apply irrational_sqrt_two.ne_rat (-a / b)
    push_cast
    apply (eq_div_iff hbReal).2
    linarith

/-- Membership in `ℚ[∛2]` of `u + v * ∛2 + w * ∛4` for rational `u, v, w`, expressed
directly from the generating element. -/
public theorem cbrtTwo_mem_add (u v w : ℚ) :
    (algebraMap ℚ ℝ u + algebraMap ℚ ℝ v * Exercise_16_10_3.realCbrt 2 +
        algebraMap ℚ ℝ w * Exercise_16_10_3.realCbrt 2 ^ 2) ∈
      Algebra.adjoin ℚ ({Exercise_16_10_3.realCbrt 2} : Set ℝ) := by
  let A := Algebra.adjoin ℚ ({Exercise_16_10_3.realCbrt 2} : Set ℝ)
  have rootMem : Exercise_16_10_3.realCbrt 2 ∈ A :=
    Algebra.subset_adjoin (Set.mem_singleton _)
  exact A.add_mem
    (A.add_mem (A.algebraMap_mem u) (A.mul_mem (A.algebraMap_mem v) rootMem))
    (A.mul_mem (A.algebraMap_mem w) (A.pow_mem rootMem 2))

/-- The element `a + b∛2 + c∛4` of `ℚ[∛2]`, with `∛4 = (∛2) ^ 2`. -/
public noncomputable def cbrtTwoAdd (a b c : ℚ) :
    Algebra.adjoin ℚ ({Exercise_16_10_3.realCbrt 2} : Set ℝ) :=
  ⟨algebraMap ℚ ℝ a + algebraMap ℚ ℝ b * Exercise_16_10_3.realCbrt 2 +
      algebraMap ℚ ℝ c * Exercise_16_10_3.realCbrt 2 ^ 2, cbrtTwo_mem_add a b c⟩

/-- `cbrtTwoAdd a b c` is the source's element `a + b∛2 + c∛4`. -/
public theorem cbrtTwoAdd_coe (a b c : ℚ) :
    ((cbrtTwoAdd a b c :
        Algebra.adjoin ℚ ({Exercise_16_10_3.realCbrt 2} : Set ℝ)) : ℝ) =
      (a : ℝ) + (b : ℝ) * Exercise_16_10_3.realCbrt 2 +
        (c : ℝ) * Exercise_16_10_3.realCbrt 2 ^ 2 := rfl

end Ch16
