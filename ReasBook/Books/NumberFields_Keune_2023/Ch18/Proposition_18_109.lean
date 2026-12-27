/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch8.Proposition_8_80
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import NumberFields_Keune_2023.Ch18.Remark_18_108
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

@[expose] public noncomputable section

open scoped NumberField

namespace NumberField

open IsDedekindDomain ArtinEuler

local notation "Primes" K => IsDedekindDomain.HeightOneSpectrum (𝓞 K)

/-- The comparison sum and product over the nonzero prime ideals of K. -/
theorem summable_and_multipliable_absNorm_majorant
    (K : Type*) [Field K] [NumberField K] (t : ℝ) (ht : 1 < t) :
    Summable (fun p : Primes K => 2 / (Ideal.absNorm p.asIdeal : ℝ) ^ t) ∧
      Multipliable (fun p : Primes K => 1 + 2 / (Ideal.absNorm p.asIdeal : ℝ) ^ t) := by
  have hi : Function.Injective (fun p : Primes K => p.asIdeal) := fun _ _ => HeightOneSpectrum.ext
  have h := ((summable_inverse_absNorm_rpow K ht).comp_injective hi).mul_left 2
  have hs : Summable (fun p : Primes K => 2 / (Ideal.absNorm p.asIdeal : ℝ) ^ t) := by
    refine h.congr fun p => ?_
    simp only [Function.comp_apply,Real.rpow_neg (Nat.cast_nonneg _),div_eq_mul_inv]
  exact ⟨hs,Real.multipliable_one_add_of_summable hs⟩

/-- The Artin determinant factors are absolutely multipliable for re s > 1.
The family W consists of the inertia-fixed spaces and F acts there as
Frobenius. Finite order and the dimension bound are the local inputs. -/
theorem artinDetLocalFactor_absolutely_multipliable
    (K : Type*) [Field K] [NumberField K]
    (W : (Primes K) → Type*) [∀ p : Primes K, AddCommGroup (W p)]
    [∀ p : Primes K, Module ℂ (W p)] [∀ p : Primes K, FiniteDimensional ℂ (W p)]
    (F : ∀ p : Primes K, Module.End ℂ (W p))
    (hF : ∀ p, ∃ m : ℕ, 0 < m ∧ F p ^ m = 1)
    (n : ℕ) (hW : ∀ p, Module.finrank ℂ (W p) ≤ n) (s : ℂ) (hs : 1 < s.re) :
    Summable (fun p : Primes K => ‖artinDetLocalFactor (F p) (Ideal.absNorm p.asIdeal) s - 1‖) ∧
      Multipliable (fun p : Primes K => artinDetLocalFactor (F p) (Ideal.absNorm p.asIdeal) s) := by
  have h := (summable_and_multipliable_absNorm_majorant K s.re hs).1
  have he : Summable (fun p : Primes K =>
      ‖artinDetLocalFactor (F p) (Ideal.absNorm p.asIdeal) s - 1‖) := by
    refine (h.mul_left ((2:ℝ)^n-1)).of_nonneg_of_le (fun _ => norm_nonneg _) fun p => ?_
    obtain ⟨m,hm,hd⟩ := hF p
    obtain ⟨_,_,_,hb⟩ := factor_bound (F p) m hm hd _ n (norm_two p) (hW p) s s.re hs le_rfl
    refine hb.trans (power_error _ (by positivity) ?_ n)
    have h2 : (2:ℝ) ≤ Ideal.absNorm p.asIdeal := by exact_mod_cast norm_two p
    have hh : 2 ≤ (Ideal.absNorm p.asIdeal:ℝ)^s.re :=
      h2.trans ((Real.rpow_one _).symm.le.trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith) hs.le))
    exact (div_le_one (by linarith)).mpr hh
  exact ⟨he,(multipliable_one_add_of_summable he).congr (fun p => by ring)⟩

end NumberField
