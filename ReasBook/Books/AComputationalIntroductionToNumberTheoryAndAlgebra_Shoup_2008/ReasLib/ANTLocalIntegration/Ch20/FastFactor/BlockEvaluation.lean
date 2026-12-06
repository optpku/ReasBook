/-
Authors: Yankun Wang
-/

module
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial
open scoped BigOperators

/-- A block of coefficients evaluated against the fixed baby powers. -/
noncomputable def digit {F A : Type*} [Field F] [CommRing A] [Algebra F A]
    (g : F[X]) (x : A) (h row : ℕ) : A :=
  ∑ j ∈ Finset.range h, algebraMap F A (g.coeff (row*h+j)) * x^j

/-- Multiplying each baby-power block by its giant power returns the actual
polynomial evaluation, including a final partial block padded with zeros. -/
theorem blocks_evaluate {F A : Type*} [Field F] [CommRing A] [Algebra F A]
    (g : F[X]) (x : A) (h rows : ℕ) (fit : g.natDegree < rows*h) :
    ∑ i ∈ Finset.range rows, digit g x h i * (x^h)^i = aeval x g := by
  have slices (n : ℕ) : ∑ i ∈ Finset.range n, digit g x h i*(x^h)^i =
      ∑ t ∈ Finset.range (n*h), algebraMap F A (g.coeff t)*x^t := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,ih,Nat.succ_mul,Finset.sum_range_add]
      congr 1
      unfold digit
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_add,←pow_mul,mul_comm h n]
      ring
  rw [slices,Polynomial.aeval_def,Polynomial.eval₂_eq_sum_range' (algebraMap F A) fit]

/-- Modular composition with a known iterate of the Frobenius image of X
applies that same iterate to any residue polynomial over the base field. -/
theorem frobenius_composition {F : Type*} [Field F] [Fintype F]
    (f a b : F[X]) (i : ℕ) (known : AdjoinRoot.mk f b=(AdjoinRoot.root f)^(Fintype.card F^i)) :
    AdjoinRoot.mk f ((a.comp b)%ₘf)=(AdjoinRoot.mk f a)^(Fintype.card F^i) := by
  let φ := FiniteField.frobeniusAlgHom F (AdjoinRoot f)
  have powers (n : ℕ) (x : AdjoinRoot f) : (φ^n) x=x^(Fintype.card F^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',AlgHom.mul_apply,ih]
      change (x^(Fintype.card F^n))^(Fintype.card F)=_
      rw [←pow_mul,pow_succ]
  rw [AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub _ _),←AdjoinRoot.aeval_eq,
    Polynomial.aeval_comp,AdjoinRoot.aeval_eq,known,←powers i,Polynomial.aeval_algHom_apply,AdjoinRoot.aeval_eq,powers]
end ANTLocal.Ch20.FastFactor
end
