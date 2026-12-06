/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Polynomial.Quotient
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Remark_21_3_2_AksCongruence
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Remark_21_3_2_AksCongruence

/-!
# Reduction of the AKS congruences to a prime divisor (Shoup Remark 21.3.2)

Shoup (Remark 21.3.2) fixes a prime divisor `p` of the composite input `n`. Since `p ∣ n`, the
reduction of coefficients `ZMod n →+* ZMod p` induces a ring homomorphism of polynomial rings
`(ZMod n)[X] →+* (ZMod p)[X]` sending `X ↦ X`, hence a ring homomorphism of the quotients by
`X^r − 1`. Consequently the step-5 congruences `(21.2)`, which hold in `(ZMod n)[X] ⧸ (X^r − 1)`,
hold in `(ZMod p)[X] ⧸ (X^r − 1)` as well; the rest of the correctness proof then works
exclusively over `ZMod p`. The choice of prime divisor does not matter: the statement holds for
every prime `p` with `p ∣ n`.
-/

public section

namespace AKS

/-- Remark 21.3.2: the reduction `ZMod n →+* ZMod p` along a divisibility `p ∣ n` of a prime `p`
carries the step-5 congruence `(X + j)^n ≡ X^n + j (mod X^r − 1)` from `(ZMod n)[X]` to
`(ZMod p)[X]`. -/
theorem primeCongruenceCast (p n r j : ℕ) (hp : p.Prime) (hdiv : p ∣ n)
    (h : Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ r - 1} : Set (Polynomial (ZMod n))))
          ((Polynomial.X + Polynomial.C (j : ZMod n)) ^ n) =
        Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ r - 1} : Set (Polynomial (ZMod n))))
          (Polynomial.X ^ n + Polynomial.C (j : ZMod n))) :
    Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ r - 1} : Set (Polynomial (ZMod p))))
        ((Polynomial.X + Polynomial.C (j : ZMod p)) ^ n) =
      Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ r - 1} : Set (Polynomial (ZMod p))))
        (Polynomial.X ^ n + Polynomial.C (j : ZMod p)) := by
  let I := Ideal.span ({Polynomial.X ^ r - 1} : Set (Polynomial (ZMod n)))
  let J := Ideal.span ({Polynomial.X ^ r - 1} : Set (Polynomial (ZMod p)))
  let f := (Ideal.Quotient.mk J).comp (Polynomial.mapRingHom (ZMod.castHom hdiv (ZMod p)))
  have hker : I ≤ RingHom.ker f := by
    apply Ideal.span_le.mpr
    intro a ha
    rcases Set.mem_singleton_iff.mp ha with rfl
    change (Polynomial.X ^ r - 1) ∈ RingHom.ker f
    apply RingHom.mem_ker.mpr
    change (Ideal.Quotient.mk J)
      ((Polynomial.X ^ r - 1 : Polynomial (ZMod n)).map (ZMod.castHom hdiv (ZMod p))) = 0
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  let g := Ideal.Quotient.lift I f fun _ hx ↦ RingHom.mem_ker.mp (hker hx)
  have he := congrArg g h
  simp only [g, Ideal.Quotient.lift_mk] at he
  change (Ideal.Quotient.mk J)
      (((Polynomial.X + Polynomial.C (j : ZMod n)) ^ n).map (ZMod.castHom hdiv (ZMod p))) =
    (Ideal.Quotient.mk J)
      ((Polynomial.X ^ n + Polynomial.C (j : ZMod n)).map (ZMod.castHom hdiv (ZMod p))) at he
  simpa using he

/-- Remark 21.3.2, in the vocabulary of Algorithm AKS: the step-5 congruence
`AKS.aksCongruence n r j` in `(ZMod n)[X] ⧸ (X^r − 1)` implies the corresponding congruence in
`(ZMod p)[X] ⧸ (X^r − 1)` for every prime `p ∣ n`. -/
theorem aksCongruence_cast (p n r j : ℕ) (hp : p.Prime) (hdiv : p ∣ n) :
    AKS.aksCongruence n r j →
      Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ r - 1} : Set (Polynomial (ZMod p))))
          ((Polynomial.X + Polynomial.C (j : ZMod p)) ^ n) =
        Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ r - 1} : Set (Polynomial (ZMod p))))
          (Polynomial.X ^ n + Polynomial.C (j : ZMod p)) := by
  intro h
  exact primeCongruenceCast p n r j hp hdiv h

end AKS
