/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_11_2_Dirichlet

/-!
# The ring of arithmetic functions under the Dirichlet product

Reusable foundation for Example 7.1.5 (Shoup, §7.1): the source carrier
`Shoup.ArithmeticFunction R` of functions on the positive integers carries pointwise addition and
the Dirichlet product `dirichletProduct` as multiplication. The resulting commutative ring is
compared with the canonical ring on mathlib's `ArithmeticFunction R` through the zero-extension
`toZeroHom`.
-/

public section

open Finset

namespace Shoup

namespace ArithmeticFunction

/-- Pointwise addition of source arithmetic functions: `(f + g) n = f n + g n`. -/
instance instAdd {R : Type u} [Add R] : Add (Shoup.ArithmeticFunction R) :=
  ⟨fun f g n ↦ f n + g n⟩

/-- Pointwise negation of source arithmetic functions: `(-f) n = -f n`. -/
instance instNeg {R : Type u} [Neg R] : Neg (Shoup.ArithmeticFunction R) :=
  ⟨fun f n ↦ -f n⟩

/-- Pointwise subtraction of source arithmetic functions: `(f - g) n = f n - g n`. -/
instance instSub {R : Type u} [Sub R] : Sub (Shoup.ArithmeticFunction R) :=
  ⟨fun f g n ↦ f n - g n⟩

/-- The all-zero arithmetic function is zero: `0 n = 0` for every positive `n`. -/
instance instZero {R : Type u} [Zero R] : Zero (Shoup.ArithmeticFunction R) :=
  ⟨fun _ ↦ 0⟩

/-- Addition is pointwise: `(f + g) n = f n + g n`. -/
theorem add_apply {R : Type u} [Add R] (f g : Shoup.ArithmeticFunction R)
    (n : {n : ℕ // 0 < n}) : (f + g) n = f n + g n :=
  rfl

/-- Negation is pointwise: `(-f) n = -f n`. -/
theorem neg_apply' {R : Type u} [Neg R] (f : Shoup.ArithmeticFunction R)
    (n : {n : ℕ // 0 < n}) : (-f) n = -f n :=
  rfl

/-- Subtraction is pointwise: `(f - g) n = f n - g n`. -/
theorem sub_apply {R : Type u} [Sub R] (f g : Shoup.ArithmeticFunction R)
    (n : {n : ℕ // 0 < n}) : (f - g) n = f n - g n :=
  rfl

/-- The all-zero function is zero at every positive index: `0 n = 0`. -/
theorem zero_apply {R : Type u} [Zero R] (n : {n : ℕ // 0 < n}) :
    (0 : Shoup.ArithmeticFunction R) n = 0 :=
  rfl

/-- Pointwise `Smul` on the source carrier, inherited from the codomain. -/
instance instSMul {M R : Type u} [SMul M R] : SMul M (Shoup.ArithmeticFunction R) :=
  ⟨fun c f n ↦ c • f n⟩

/-- Pointwise `Nat.cast` on the source carrier, inherited from the codomain. -/
instance instNatCast {R : Type u} [NatCast R] : NatCast (Shoup.ArithmeticFunction R) :=
  ⟨fun k _ ↦ (k : R)⟩

/-- Pointwise `Int.cast` on the source carrier, inherited from the codomain. -/
instance instIntCast {R : Type u} [IntCast R] : IntCast (Shoup.ArithmeticFunction R) :=
  ⟨fun k _ ↦ (k : R)⟩

/-- Pointwise natural-number scalar multiplication: `(k • f) n = k • f n`. -/
instance instSMulNat {R : Type u} [AddMonoid R] : SMul ℕ (Shoup.ArithmeticFunction R) :=
  ⟨fun k f n ↦ k • f n⟩

/-- Pointwise integer scalar multiplication: `(k • f) n = k • f n`. -/
instance instSMulInt {R : Type u} [AddGroup R] : SMul ℤ (Shoup.ArithmeticFunction R) :=
  ⟨fun k f n ↦ k • f n⟩

/-- The abelian group structure under pointwise addition on the source carrier. Its additive
monoid part is the `AddCommMonoid` record below, so that any ring structure extending it agrees
definitionally with `instAddCommGroup`. -/
noncomputable instance instAddCommGroup {R : Type u} [AddCommGroup R] :
    AddCommGroup (Shoup.ArithmeticFunction R) where
  toAddCommMonoid :=
    { add := (· + ·)
      zero := 0
      nsmul := fun k f ↦ k • f
      add_assoc := sorry
      zero_add := sorry
      add_zero := sorry
      nsmul_zero := sorry
      nsmul_succ := sorry
      add_comm := sorry }
  neg := Neg.neg
  sub := (· - ·)
  zsmul := fun k f ↦ k • f
  sub_eq_add_neg := sorry
  neg_add_cancel := sorry
  zsmul_zero' := sorry
  zsmul_succ' := sorry
  zsmul_neg' := sorry

/-- The additive monoid underlying both `instAddCommGroup` and `instCommRing`: pointwise addition
with the all-zero function as `0`. -/
noncomputable instance instAddCommMonoid {R : Type u} [AddCommMonoid R] :
    AddCommMonoid (Shoup.ArithmeticFunction R) where
  add := (· + ·)
  zero := 0
  nsmul := fun k f ↦ k • f
  add_assoc := sorry
  zero_add := sorry
  add_zero := sorry
  nsmul_zero := sorry
  nsmul_succ := sorry
  add_comm := sorry

/-- Multiplication of source arithmetic functions is the Dirichlet product. -/
noncomputable instance instMul {R : Type u} [Semiring R] :
    Mul (Shoup.ArithmeticFunction R) :=
  ⟨dirichletProduct⟩

/-- Value formula for the source Dirichlet-product multiplication:
`(f * g) n = ∑ d ∈ n.divisors, f d * g (n / d)`. -/
theorem mul_apply {R : Type u} [Semiring R] (f g : Shoup.ArithmeticFunction R)
    (n : {n : ℕ // 0 < n}) :
    (f * g) n =
      ∑ d ∈ n.1.divisors,
        if hd : d ∈ n.1.divisors then
          f ⟨d, Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 n.2⟩ *
            g ⟨n.1 / d,
              Nat.div_pos (Nat.le_of_dvd n.2 (Nat.mem_divisors.mp hd).1)
                (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 n.2)⟩
        else 0 :=
  sorry

/-- The source identity `I` is the function with `I 1 = 1` and `I n = 0` for `n > 1`. -/
instance instOne {R : Type u} [Zero R] [One R] : One (Shoup.ArithmeticFunction R) :=
  ⟨ofNatFun fun n ↦ if n = 1 then 1 else 0⟩

/-- The source carrier of real-valued arithmetic functions is a commutative ring under pointwise
addition and the Dirichlet product. This generalizes over any commutative ring `R`. -/
noncomputable instance instCommRing {R : Type u} [CommRing R] :
    CommRing (Shoup.ArithmeticFunction R) where
  add := (· + ·)
  zero := 0
  neg := Neg.neg
  sub := (· - ·)
  mul := (· * ·)
  one := 1
  nsmul := fun k f n ↦ k • f n
  zsmul := fun k f n ↦ k • f n
  natCast := fun k _ ↦ (k : R)
  intCast := fun k _ ↦ (k : R)
  sub_eq_add_neg := sorry
  add_assoc := sorry
  zero_add := sorry
  add_zero := sorry
  nsmul_zero := sorry
  nsmul_succ := sorry
  neg_add_cancel := sorry
  add_comm := sorry
  zsmul_zero' := sorry
  zsmul_succ' := sorry
  zsmul_neg' := sorry
  mul_assoc := sorry
  one_mul := sorry
  mul_one := sorry
  natCast_zero := sorry
  natCast_succ := sorry
  intCast_ofNat := sorry
  intCast_negSucc := sorry
  left_distrib := sorry
  right_distrib := sorry
  zero_mul := sorry
  mul_zero := sorry
  mul_comm := sorry

/-- The multiplication on `Shoup.ArithmeticFunction R` is the source's explicit Dirichlet product
`f * g = f ⋆ g`. -/
theorem mul_def {R : Type u} [Semiring R] (f g : Shoup.ArithmeticFunction R) :
    f * g = dirichletProduct f g :=
  rfl

/-- The multiplicative identity is the source point-mass function `I`. -/
theorem one_def {R : Type u} [Zero R] [One R] :
    (1 : Shoup.ArithmeticFunction R) = ofNatFun fun n ↦ if n = 1 then 1 else 0 :=
  rfl

/-- Indexwise definition of the multiplicative identity: `I 1 = 1` and `I n = 0` for `n > 1`. -/
theorem one_apply {R : Type u} [Zero R] [One R] (n : {n : ℕ // 0 < n}) :
    (1 : Shoup.ArithmeticFunction R) n = if n.1 = 1 then 1 else 0 :=
  sorry

/-- The zero-extension `toZeroHom` carries the source addition to mathlib's pointwise addition. -/
theorem toZeroHom_add {R : Type u} [AddMonoid R] (f g : Shoup.ArithmeticFunction R) :
    toZeroHom (f + g) = toZeroHom f + toZeroHom g :=
  sorry

/-- The zero-extension `toZeroHom` carries the all-zero source function to zero. -/
theorem toZeroHom_zero {R : Type u} [Zero R] :
    toZeroHom (0 : Shoup.ArithmeticFunction R) = (0 : _root_.ArithmeticFunction R) :=
  sorry

/-- The zero-extension `toZeroHom` carries source negation to mathlib's negation. -/
theorem toZeroHom_neg {R : Type u} [AddGroup R] (f : Shoup.ArithmeticFunction R) :
    toZeroHom (-f) = -toZeroHom f :=
  sorry

/-- The zero-extension `toZeroHom` carries the source identity `I` to mathlib's identity. -/
theorem toZeroHom_one {R : Type u} [Zero R] [One R] :
    toZeroHom (1 : Shoup.ArithmeticFunction R) = (1 : _root_.ArithmeticFunction R) :=
  sorry

/-- The zero-extension `toZeroHom` carries the source Dirichlet product to mathlib's Dirichlet
convolution. -/
theorem toZeroHom_mul {R : Type u} [Semiring R] (f g : Shoup.ArithmeticFunction R) :
    toZeroHom (f * g) = toZeroHom f * toZeroHom g :=
  sorry

end ArithmeticFunction

end Shoup

end
