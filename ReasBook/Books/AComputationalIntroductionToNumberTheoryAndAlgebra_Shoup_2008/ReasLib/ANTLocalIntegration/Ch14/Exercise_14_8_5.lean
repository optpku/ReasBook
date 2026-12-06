/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.MatrixEncoding
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
/-! Exercise 14.8.5 = printed Exercise 14.18. The three parts include
existence, uniqueness modulo p^e, actual polynomial-time lifting and rational
reconstruction. Numerators and positive reduced denominators are output
explicitly. Part (b) is polynomial in e, not in len(e), since its output has
e·len(p) bits. -/
@[expose] public section
namespace ANTLocal.Ch14.RationalLifting
open Matrix ANTLocal.MatrixEncoding ANTLocal.IntRAM
def SolvesMod {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) (w v : Fin m → ℤ)
    (N : ℕ) : Prop := ∀ j, (v ᵥ* A) j ≡ w j [ZMOD (N : ℤ)]

theorem unique_mod_prime_power {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ)
    (w : Fin m → ℤ) (p e : ℕ) (hp : p.Prime) (he : 0 < e)
    (hA : IsUnit (A.map (Int.castRingHom (ZMod p)))) :
    (∃ v, SolvesMod A w v (p^e)) ∧
    (∀ v v', SolvesMod A w v (p^e) → SolvesMod A w v' (p^e) →
      ∀ j, v j ≡ v' j [ZMOD ((p^e : ℕ) : ℤ)]) := by sorry

theorem solve_mod_p_polynomial :
    ∃ program : Program, ∃ C d storeC storeD : ℕ, 0 < C ∧
      ∀ m p : ℕ, ∀ hp : p.Prime,
        ∀ A : Matrix (Fin m) (Fin m) ℤ, ∀ w : Fin m → ℤ,
          IsUnit (A.map (Int.castRingHom (ZMod p))) →
          ∃ v : Fin m → ℤ, SolvesMod A w v p ∧
            let input := [(m : ℤ), (p : ℤ)] ++ entries A ++ vectorEntries w
            ComputesWithin program input (vectorEntries v)
              ((C * inputSize input ^ d : ℕ) : ℝ) storeC storeD := by sorry

theorem lift_polynomial :
    ∃ program : Program, ∃ C d storeC storeD : ℕ, 0 < C ∧
      ∀ m p e : ℕ, ∀ hp : p.Prime, 0 < e →
        ∀ A : Matrix (Fin m) (Fin m) ℤ, ∀ w v : Fin m → ℤ,
          IsUnit (A.map (Int.castRingHom (ZMod p))) → SolvesMod A w v p →
          ∃ v' : Fin m → ℤ, SolvesMod A w v' (p^e) ∧
            let input := [(m : ℤ), (p : ℤ), (e : ℤ)] ++ entries A ++
              vectorEntries w ++ vectorEntries v
            ComputesWithin program input (vectorEntries v')
              ((C * (inputSize input + e) ^ d : ℕ) : ℝ) storeC storeD := by sorry

theorem rational_reconstruction_polynomial :
    ∃ program : Program, ∃ C d storeC storeD : ℕ, 0 < C ∧
      ∀ m p H : ℕ, ∀ hp : p.Prime, 0 < H →
        ∀ A : Matrix (Fin m) (Fin m) ℤ, ∀ w : Fin m → ℤ,
          IsUnit (A.map (Int.castRingHom (ZMod p))) →
          ∀ v : Fin m → ℚ, v ᵥ* A.map (Int.castRingHom ℚ) = (fun i => (w i : ℚ)) →
            (∀ j, (v j).num.natAbs ≤ H ∧ (v j).den ≤ H) →
            let input := [(m : ℤ), (p : ℤ), (H : ℤ)] ++ entries A ++ vectorEntries w
            ComputesWithin program input (rationalVector v)
              ((C * inputSize input ^ d : ℕ) : ℝ) storeC storeD := by sorry

/-- The invertibility hypothesis forces denominators prime to p. Once
2H²<p^e, the modular solution therefore determines the bounded rational one. -/
theorem reconstruction_is_applicable {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ)
    (w : Fin m → ℤ) (p e H : ℕ) (hp : p.Prime)
    (hA : IsUnit (A.map (Int.castRingHom (ZMod p))))
    (v : Fin m → ℚ) (hv : v ᵥ* A.map (Int.castRingHom ℚ) = fun i => (w i : ℚ))
    (hH : ∀ j, (v j).num.natAbs ≤ H ∧ (v j).den ≤ H)
    (he : 2 * H^2 < p^e) :
    ∀ j, Nat.Coprime (v j).den p ∧
      ∀ a : ℤ, ∀ b : ℕ, 0 < b → a.natAbs ≤ H → b ≤ H →
        Nat.Coprime b p →
        (a * ((v j).den : ℤ) ≡ (v j).num * (b : ℤ) [ZMOD ((p^e : ℕ) : ℤ)]) →
        (a : ℚ) / (b : ℚ) = v j := by sorry
end ANTLocal.Ch14.RationalLifting
