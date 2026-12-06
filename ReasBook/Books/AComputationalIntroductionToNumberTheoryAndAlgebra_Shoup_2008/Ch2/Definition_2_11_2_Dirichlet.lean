/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_11_1_Arithmetic
public import Mathlib.NumberTheory.Divisors

/-!
# The Dirichlet product on the positive-integer carrier

Reusable foundation for Definition 2.11.2 (Shoup, §2.9 "Summations over divisors"): the Dirichlet
product `dirichletProduct f g` of two source arithmetic functions
`f g : Shoup.ArithmeticFunction R`, defined pointwise by the divisor sum

  `(f ⋆ g)(n) = ∑_{d ∈ n.divisors} f d * g (n / d)`,

together with its value lemma and the bridge to mathlib's multiplication on `ArithmeticFunction R`.
-/

public section

open Finset

namespace Shoup

namespace ArithmeticFunction

/-- The Dirichlet product of two arithmetic functions, defined pointwise by
`(f ⋆ g)(n) = ∑_{d ∈ n.divisors} f d * g (n / d)`, the sum being over all positive divisors `d`
of the positive integer `n`. -/
noncomputable def dirichletProduct {R : Type u} [Semiring R]
    (f g : Shoup.ArithmeticFunction R) : Shoup.ArithmeticFunction R :=
  fun n ↦
    ∑ d ∈ n.1.divisors,
      if hd : d ∈ n.1.divisors then
        f ⟨d, Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 n.2⟩ *
          g ⟨n.1 / d,
            Nat.div_pos (Nat.le_of_dvd n.2 (Nat.mem_divisors.mp hd).1)
              (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 n.2)⟩
      else 0

/-- Value formula for the Dirichlet product: at the positive index `n` it is the sum
`∑_{d ∈ n.divisors} f d * g (n / d)`. -/
theorem dirichletProduct_apply {R : Type u} [Semiring R]
    (f g : Shoup.ArithmeticFunction R) (n : ℕ) (hn : 0 < n) :
    dirichletProduct f g ⟨n, hn⟩ =
      ∑ d ∈ n.divisors,
        if hd : d ∈ n.divisors then
          f ⟨d, Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hn⟩ *
            g ⟨n / d,
              Nat.div_pos (Nat.le_of_dvd hn (Nat.mem_divisors.mp hd).1)
                (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hn)⟩
        else 0 := by
  unfold dirichletProduct
  rfl

/-- Transport bridge: the zero-extension of the Dirichlet product is mathlib's multiplication of
the zero-extensions, `toZeroHom (f ⋆ g) = toZeroHom f * toZeroHom g`. -/
theorem toZeroHom_dirichletProduct {R : Type u} [Semiring R]
    (f g : Shoup.ArithmeticFunction R) :
    toZeroHom (dirichletProduct f g) = toZeroHom f * toZeroHom g := by
  apply _root_.ArithmeticFunction.ext
  intro n
  by_cases hn : 0 < n
  · rw [toZeroHom_apply, dif_pos hn, dirichletProduct_apply,
      _root_.ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal
        (fun d k ↦ toZeroHom f d * toZeroHom g k)]
    refine sum_congr rfl fun d hd ↦ ?_
    have hdpos := Nat.pos_of_mem_divisors hd
    have hqpos := Nat.div_pos (Nat.le_of_dvd hn (Nat.mem_divisors.mp hd).1) hdpos
    simp only [dif_pos hd, toZeroHom_apply, dif_pos hdpos, dif_pos hqpos]
  · simp [Nat.eq_zero_of_not_pos hn]

end ArithmeticFunction

end Shoup

end
