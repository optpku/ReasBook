/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch12.Exercise_12_2_3

/-! Exercise 12.2.4: the two square cosets in the Jacobi kernel for a Blum
integer pq, and the unique two-bit square-coset coordinates of every unit. -/
@[expose] public section
open NumberTheorySymbols
namespace ANTLocal.Ch12

theorem blum_jacobi_kernel_two_cosets (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hp3 : p % 4 = 3) (hq3 : q % 4 = 3) :
    letI : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
    (-1 : (ZMod (p*q))ˣ) ∈ (jacobiSym.jacobiUnits (p*q)).ker ∧
    (-1 : (ZMod (p*q))ˣ) ∉ Subgroup.square (ZMod (p*q))ˣ ∧
    ((jacobiSym.jacobiUnits (p*q)).ker : Set (ZMod (p*q))ˣ) =
      {u | ∃ v ∈ Subgroup.square (ZMod (p*q))ˣ,
        u = v ∨ u = (-1 : (ZMod (p*q))ˣ) * v} := by
  sorry

theorem blum_unit_square_coordinates (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hp3 : p % 4 = 3) (hq3 : q % 4 = 3) :
    letI : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
    ∀ δ : (ZMod (p*q))ˣ, δ ∉ (jacobiSym.jacobiUnits (p*q)).ker →
      Function.Bijective
        (fun x : Fin 2 × Fin 2 × ↥(Subgroup.square (ZMod (p*q))ˣ) =>
          δ ^ (x.1 : ℕ) * (-1 : (ZMod (p*q))ˣ) ^ (x.2.1 : ℕ) *
            (x.2.2 : (ZMod (p*q))ˣ)) := by
  sorry
end ANTLocal.Ch12
