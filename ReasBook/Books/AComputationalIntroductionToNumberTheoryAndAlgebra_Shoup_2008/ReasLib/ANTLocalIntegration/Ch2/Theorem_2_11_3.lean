/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_11_2_Dirichlet
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_11_3_SpecialFunctions
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.ArithmeticFunction.Zeta
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_11_1_Arithmetic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Proposition_2_11_2

/-!
# Theorem 2.11.3: the Möbius inversion formula (Shoup, printed Theorem 2.39)

The source (§2.9 "Summations over divisors") states: let `f` and `F` be arithmetic functions.
Then `F = 1 ⋆ f` if and only if `f = μ ⋆ F`, where `⋆` is the Dirichlet product, `1` is the
constant function taking the value `1` everywhere, and `μ` is the Möbius function.

Here `ArithmeticFunction R` is mathlib's carrier, `*` is the Dirichlet product, `ζ` is the
zero extension of the source constant function `1`, and `μ` is mathlib's Möbius function.
Arithmetic functions in the source are functions on positive integers; mathlib's carrier
extends them by zero at `0`, which does not affect any statement about positive values.
The source fixes real values "(more generally complex)"; the statement below is stated for
an arbitrary ring `R`.

`ArithmeticFunction.moebiusInversion` is the canonical reading and
`Shoup.ArithmeticFunction.moebiusInversion` the literal source-carrier reading with `⋆`;
`moebiusInversion_divisorSum_apply` and the `toZeroHom_*` lemmas are unlabeled bridge companions.
-/

public section

open Finset
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- Theorem 2.11.3 (1) (Shoup Theorem 2.39, Möbius inversion formula): for arithmetic functions
`f` and `F`, `F = ζ * f` (i.e. `F = 1 ⋆ f`) if and only if `f = μ * F`
(i.e. `f = μ ⋆ F`). -/
theorem ArithmeticFunction.moebiusInversion {R : Type u} [Ring R]
    (f F : ArithmeticFunction R) :
    F = ζ * f ↔ f = μ * F := by
  constructor <;> intro h
  · rw [h, ← mul_assoc, coe_moebius_mul_coe_zeta, one_mul]
  · rw [h, ← mul_assoc, coe_zeta_mul_coe_moebius, one_mul]

/-- Möbius inversion in the divisor-sum form with both equations quantified over all positive indices. -/
theorem ArithmeticFunction.moebiusInversion_divisorSum_apply {R : Type u} [Ring R]
    (f F : ArithmeticFunction R) :
    (∀ n : ℕ, 0 < n → F n = ∑ d ∈ n.divisors, f d) ↔
      (∀ n : ℕ, 0 < n → f n = ∑ d ∈ n.divisors, (μ d : R) * F (n / d)) := by
  have eq_iff_pos (g h : ArithmeticFunction R) :
      g = h ↔ ∀ n : ℕ, 0 < n → g n = h n := by
    constructor
    · rintro rfl n hn
      rfl
    · intro heq
      apply ArithmeticFunction.ext
      intro n
      by_cases hn : 0 < n
      · exact heq n hn
      · simp [Nat.eq_zero_of_not_pos hn]
  have moebius_mul_apply (n : ℕ) :
      ((μ : ArithmeticFunction R) * F) n = ∑ d ∈ n.divisors, (μ d : R) * F (n / d) := by
    rw [ArithmeticFunction.mul_apply]
    simpa only [ArithmeticFunction.intCoe_apply] using
      (Nat.sum_divisorsAntidiagonal (fun d k ↦ (μ d : R) * F k) (n := n))
  simpa only [eq_iff_pos, coe_zeta_mul_apply, moebius_mul_apply] using moebiusInversion f F

namespace Shoup.ArithmeticFunction

/-- Theorem 2.11.3 (2): the Möbius inversion formula on the source carrier
`Shoup.ArithmeticFunction R`, stated with the textbook Dirichlet product `⋆`: for arithmetic
functions `f` and `F` on the positive integers, `F = 1 ⋆ f` if and only if `f = μ ⋆ F`, where `1`
is `constOne` and `μ` is the concrete source Möbius function `muFun R` (whose zero extension is
mathlib's `μ`). -/
theorem moebiusInversion {R : Type u} [CommRing R] [Algebra ℤ R]
    (f F : Shoup.ArithmeticFunction R) :
    F = dirichletProduct (constOne : Shoup.ArithmeticFunction R) f ↔
      f = dirichletProduct (muFun R) F := by
  have hConst :
      toZeroHom (constOne : Shoup.ArithmeticFunction R) = (ζ : _root_.ArithmeticFunction R) := by
    apply _root_.ArithmeticFunction.ext
    intro n
    simp only [toZeroHom_constOne_apply, _root_.ArithmeticFunction.natCoe_apply,
      _root_.ArithmeticFunction.zeta_apply]
    split <;> simp
  calc
    F = dirichletProduct constOne f ↔ toZeroHom F = ζ * toZeroHom f := by
      rw [← hConst, ← toZeroHom_dirichletProduct, toZeroHom_injective.eq_iff]
    _ ↔ toZeroHom f = μ * toZeroHom F :=
      _root_.ArithmeticFunction.moebiusInversion (toZeroHom f) (toZeroHom F)
    _ ↔ f = dirichletProduct (muFun R) F := by
      rw [← toZeroHom_muFun, ← toZeroHom_dirichletProduct, toZeroHom_injective.eq_iff]

/-- Companion bridging the zero extension of the concrete `muFun`: at a positive index, the source
product `muFun R ⋆ F` agrees with pointwise evaluation of mathlib's `μ * toZeroHom F`. -/
theorem toZeroHom_dirichletProduct_moebius_apply {R : Type u} [CommRing R] [Algebra ℤ R]
    (F : Shoup.ArithmeticFunction R) (k : ℕ) (hk : 0 < k) :
    toZeroHom (dirichletProduct (muFun R) F) k =
      ((μ : _root_.ArithmeticFunction R) * toZeroHom F) k := by
  rw [toZeroHom_dirichletProduct, toZeroHom_muFun]

/-- The canonical zero-extension `toZeroHom` carries the canonical mathlib Möbius inversion iff
`toZeroHom F = ζ * toZeroHom f ↔ toZeroHom f = μ * toZeroHom F` of the source-carrier theorem's
images. -/
theorem toZeroHom_moebiusInversion {R : Type u} [Ring R]
    (f F : Shoup.ArithmeticFunction R) :
    toZeroHom F = ζ * toZeroHom f ↔ toZeroHom f = μ * toZeroHom F :=
  _root_.ArithmeticFunction.moebiusInversion (toZeroHom f) (toZeroHom F)

end Shoup.ArithmeticFunction

end
