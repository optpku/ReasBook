/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Theorem_4_6_2

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Euclid
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.List.OfFn

/-! # Algorithm 4 9 1: source-faithful local Statement stage.
Any conjectural or cost-model premises are explicit; proofs may remain sorry. -/

@[expose] public section

open ANTLocal ANTLocal.IntRAM

open scoped Matrix
namespace ANT.Ch4

/-- The announced modular-lifting/reconstruction method, without inventing a
numerical runtime bound (the source develops details later in Exercise14.18).
A nonsingular integer system has a unique rational solution; one prime power
avoiding det(A), sufficiently large for bounded rational reconstruction, encodes
that same solution. The final clause proves uniqueness of reconstruction. -/
theorem modular_linear_system_reconstruction {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℤ) (w : Fin m → ℤ) (hA : A.det ≠ 0) :
    ∃ p e R T : ℕ, Nat.Prime p ∧ ¬ (p : ℤ) ∣ A.det ∧ 0 < e ∧ 0 < T ∧
    2 * R * T < p ^ e ∧ ∃ v : Fin m → ℚ,
      v ᵥ* (A.map (Int.castRingHom ℚ)) = (fun i ↦ (w i : ℚ)) ∧
      (∀ v' : Fin m → ℚ, v' ᵥ* (A.map (Int.castRingHom ℚ)) = (fun i ↦ (w i : ℚ)) → v' = v) ∧
      ∃ u : Fin m → ZMod (p ^ e),
        u ᵥ* (A.map (Int.castRingHom (ZMod (p ^ e)))) = (fun i ↦ (w i : ZMod (p ^ e))) ∧
        (∀ i, ∃ r : ℤ, ∃ t : ℕ, 0 < t ∧ r.natAbs ≤ R ∧ t ≤ T ∧
          Nat.Coprime r.natAbs t ∧ Nat.Coprime t (p ^ e) ∧
          v i = (r : ℚ) / t ∧ (r : ZMod (p ^ e)) = u i * (t : ZMod (p ^ e))) ∧
        (∀ i, ∀ r : ℤ, ∀ t : ℕ, 0 < t → r.natAbs ≤ R → t ≤ T →
          Nat.Coprime r.natAbs t → (r : ZMod (p ^ e)) = u i * (t : ZMod (p ^ e)) →
          v i = (r : ℚ) / t) := by sorry

/-- The primitive modular operations mentioned in the paragraph keep their
stored operands below n and their unreduced product below n². Thus their bit
width is at most a constant multiple of len(n); no unsupported numerical total
running-time bound is inserted before the later Exercise14.18. -/
theorem modular_arithmetic_operand_bounds (n x y : ℤ) (hn : 0 < n)
    (hx : 0 ≤ x ∧ x < n) (hy : 0 ≤ y ∧ y < n) :
    0 ≤ x * y ∧ x * y < n ^ 2 ∧ 0 ≤ (x * y) % n ∧ (x * y) % n < n ∧
      0 ≤ x + y ∧ x + y < 2 * n ∧ -n < x - y ∧ x - y < n := by sorry

/-- The approach is computational: one finite program receives only A,w,
selects a suitable prime-power modulus and returns a common denominator and
integer numerators for the unique rational solution. No solution vector or
reconstruction certificate is part of the input. The paragraph leaves the
numerical total-time analysis to Exercise14.18, so no invented time estimate is
attached here. All executions still obey the source RAM word-size restriction. -/
theorem modular_linear_system_RAM_method :
    ∃ program : Program, ∃ C memDegree : ℕ, 0 < C ∧
    ∀ m : ℕ, ∀ A : Matrix (Fin m) (Fin m) ℤ, ∀ w : Fin m → ℤ, A.det ≠ 0 →
      ∃ p e den : ℕ, ∃ num : Fin m → ℤ, ∃ time : ℕ,
        Nat.Prime p ∧ ¬ (p : ℤ) ∣ A.det ∧ 0 < e ∧ 0 < den ∧
        Nat.Coprime den (p ^ e) ∧ (∀ i, 2 * (num i).natAbs * den < p ^ e) ∧
        (fun i ↦ (num i : ℚ) / den) ᵥ* (A.map (Int.castRingHom ℚ)) = (fun i ↦ (w i : ℚ)) ∧
        ANTLocal.IntRAM.Executes program
          ((m : ℤ) :: (List.ofFn (fun i ↦ List.ofFn (fun j ↦ A i j))).flatten ++ List.ofFn w)
          ([(p : ℤ), (e : ℤ), (den : ℤ)] ++ List.ofFn num) time C memDegree := by sorry


/-- Each modular coordinate is lifted using the actual finite EEA threshold. -/
theorem modular_row_coordinate_reconstruction {m n : ℕ} (hn : 0 < n)
    (R T : ℕ) (hT : 0 < T) (hSize : 2 * R * T < n) (u : Fin m → ZMod n)
    (v : Fin m → ℚ)
    (hBounds : ∀ i, ∃ (r : ℤ) (t : ℕ), r.natAbs ≤ R ∧ 0 < t ∧ t ≤ T ∧
      v i = (r : ℚ) / t ∧ (r : ZMod n) = u i * (t : ZMod n)) :
    ∀ i,
      let b := (u i).val
      let j := RationalReconstruction.sourceReconstructionIndex n b R
      let row := Euclid.row n b j
      row.t ≠ 0 ∧ v i = (row.r : ℚ) / row.t := by
  sorry

end ANT.Ch4

end
