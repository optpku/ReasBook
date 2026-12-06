/-
Authors: Yankun Wang
-/

module
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.ZMod.ValMinAbs

/-! The printed Chapter 11 introduction uses residue classes as exponents.
Adding classes corresponds to multiplying the resulting powers. -/

@[expose] public section
namespace Ch10

variable {G : Type*} [Group G] {q : ℕ}

def powZMod (γ : G) (q : ℕ) (_h : orderOf γ ∣ q) (x : ZMod q) : G :=
  γ ^ x.valMinAbs

theorem powZMod_natCast (γ : G) (q : ℕ) (h : orderOf γ ∣ q) (a : ℕ) :
    powZMod γ q h (a : ZMod q) = γ ^ a := sorry

theorem powZMod_intCast (γ : G) (q : ℕ) (h : orderOf γ ∣ q) (a : ℤ) :
    powZMod γ q h (a : ZMod q) = γ ^ a := sorry

theorem powZMod_add (γ : G) (q : ℕ) (h : orderOf γ ∣ q) (a b : ZMod q) :
    powZMod γ q h (a + b) = powZMod γ q h a * powZMod γ q h b := sorry

theorem pow_eq_pow_iff_natCast_eq {γ : G} (h : orderOf γ = q) (a b : ℕ) :
    γ ^ a = γ ^ b ↔ (a : ZMod q) = (b : ZMod q) := sorry

end Ch10
