/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.SourceSEFCosets
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Exercise_15_3_1_InputModel
@[expose] public section

namespace Ch15
open AntStatements.Ch15

/-- The units with a positive canonical representative whose prime factors are at most y. -/
noncomputable abbrev smoothUnits (n y : ℕ) [NeZero n] : Finset (ZMod n)ˣ :=
  sourceSEFSmoothUnits n y

theorem mem_smoothUnits {n y : ℕ} [NeZero n] {u : (ZMod n)ˣ} :
    u ∈ smoothUnits n y ↔ sourceSEFSmooth y (u : ZMod n).val := by sorry

theorem smooth_coprime_of_not_prime_dvd {n y a : ℕ}
    (ha : sourceSEFSmooth y a)
    (hcop : ∀ p : ℕ, p.Prime → p ≤ y → ¬ p ∣ n) :
    Nat.Coprime a n := by sorry

theorem smoothUnits_unitOfCoprime_val {n y a : ℕ} [NeZero n]
    (ha : sourceSEFSmooth y a) (hanc : a < n)
    (hcop : ∀ p : ℕ, p.Prime → p ≤ y → ¬ p ∣ n) :
    (ZMod.unitOfCoprime a (smooth_coprime_of_not_prime_dvd ha hcop) : ZMod n).val = a :=
  by sorry

theorem smoothUnits_mem_unitOfCoprime_mem {n y a : ℕ} [NeZero n]
    (ha : sourceSEFSmooth y a) (hanc : a < n)
    (hcop : ∀ p : ℕ, p.Prime → p ≤ y → ¬ p ∣ n) :
    ZMod.unitOfCoprime a (smooth_coprime_of_not_prime_dvd ha hcop) ∈ smoothUnits n y :=
  by sorry

theorem smoothUnits_iff_coprimeUnit {n y : ℕ} [NeZero n] {u : (ZMod n)ˣ} :
    u ∈ smoothUnits n y ↔
      ∃ a < n, sourceSEFSmooth y a ∧ ∃ ha : Nat.Coprime a n, u = ZMod.unitOfCoprime a ha :=
  by sorry

theorem card_units_le (n : ℕ) [NeZero n] :
    (Finset.univ : Finset (ZMod n)ˣ).card ≤ n := by sorry

theorem prop_15_3_2_smoothUnit_card_eq (n y : ℕ) [NeZero n]
    (h : IsFactorInput n y) (hy : y < n) :
    (smoothUnits n y).card = sourceSEFSmoothCount y (n - 1) := by sorry

theorem prop_15_3_2_smoothUnit_card_eq_n (n y : ℕ) [NeZero n]
    (h : IsFactorInput n y) (hy : y < n) :
    (smoothUnits n y).card = sourceSEFSmoothCount y n := by sorry

/-- The smooth-unit probability is Ψ(y,n)/φ(n) and hence at least Ψ(y,n)/n. -/
theorem prop_15_3_2_sigma_ge (n y : ℕ) [NeZero n] (h : IsFactorInput n y) (hy : y < n) :
    (sourceSEFSmoothCount y n : ℝ) / n ≤ sourceSEFFraction (smoothUnits n y) := by sorry

theorem prop_15_3_2_sigma_eq (n y : ℕ) [NeZero n] (h : IsFactorInput n y) (hy : y < n) :
    sourceSEFFraction (smoothUnits n y) = (sourceSEFSmoothCount y n : ℝ) / n.totient :=
  by sorry
end Ch15
