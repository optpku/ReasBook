/-
Authors: Yankun Wang
-/

module
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section
namespace ANTLocal.Ch17.FFT
/-- The book's strong 2-power root condition; in a ring this is stronger than
merely having multiplicative order2^n. -/
def PrimitiveTwoPowerRoot {R : Type*} [CommRing R] (w : R) (n : ℕ) : Prop :=
  (n=0 ∧ w=1) ∨ (0 < n ∧ w^(2^(n-1)) = -1)
noncomputable def dft {R : Type*} [CommRing R] (n : ℕ) (w : R)
    (a : Fin (2^n) → R) : Fin (2^n) → R :=
  fun i ↦ ∑ j, a j*w^(i.val*j.val)
theorem two_power_root_and_transform_laws {R : Type*} [CommRing R] [Nontrivial R]
    (h2 : IsUnit (2:R)) (n : ℕ) (w : R) (hw : PrimitiveTwoPowerRoot w n) :
    ∃ u : Rˣ, (u:R)=w ∧
      (∀ k : ℤ, ∃ m : ℕ, m ≤ n ∧ k.natAbs.gcd (2^n)=2^m ∧
        PrimitiveTwoPowerRoot ((u^k:Rˣ):R) (n-m)) ∧
      (0 < n → IsUnit (w-1)) ∧
      (∀ k : ℤ, ¬ ((2^n:ℕ):ℤ) ∣ k → IsUnit (((u^k:Rˣ):R)-1)) ∧
      (∀ k : ℤ, (∑ i : Fin (2^n), ((u^(k*(i.val:ℤ)):Rˣ):R))=
        if ((2^n:ℕ):ℤ) ∣ k then (2:R)^n else 0) ∧
      (∀ a : Fin (2^n) → R,
        dft n w (dft n ((u⁻¹:Rˣ):R) a)=(2:R)^n • a ∧
        dft n ((u⁻¹:Rˣ):R) (dft n w a)=(2:R)^n • a) ∧
      Function.Bijective (dft n w) ∧
      ∀ a : Fin (2^n) → R,
        (Ring.inverse (2:R))^n • dft n ((u⁻¹:Rˣ):R) (dft n w a)=a ∧
        dft n w ((Ring.inverse (2:R))^n • dft n ((u⁻¹:Rˣ):R) a)=a := by sorry
end ANTLocal.Ch17.FFT
