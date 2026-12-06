/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Theorem_2_4_1

/-!
# Exercise 2.4.2: the age-guessing game

The source (printed as Exercise 2.15, in the section on the Chinese remainder theorem) asks the
reader to play an age-guessing game: ask a fellow party-goer to divide his age by each of the
numbers `3`, `4`, and `5`, report the three remainders, and show how to use that information to
determine his age.

Mathematically this is the Chinese remainder theorem at the pairwise coprime moduli `3`, `4`, `5`,
whose product is `60`. Reporting the remainders is the concrete map
`ageTriple : Fin 60 → Fin 3 × Fin 4 × Fin 5`, and the closed-form answer is its inverse
`recover : (Fin 3 × Fin 4 × Fin 5) → Fin 60`, whose age coordinate is the canonical residue
`Nat.chineseRemainderOfFinset` below the product modulus. The labeled theorem records that every
reported triple is realized by exactly one age in the range `{0, …, 59}`.
-/

public section

namespace AgeGuessing

/-- The moduli of the game as one family `(3, 4, 5)` indexed by `Fin 3`. -/
def moduli : Fin 3 → ℕ := ![3, 4, 5]

/-- The reported remainders of a triple `(r3, r4, r5)` as one residue family `(r3, r4, r5)`
indexed by `Fin 3`. -/
def residues (r : Fin 3 × Fin 4 × Fin 5) : Fin 3 → ℕ := ![r.1.val, r.2.1.val, r.2.2.val]

/-- The moduli of the game are nonzero. -/
theorem moduli_ne_zero (i : Fin 3) (hi : i ∈ Finset.univ) : moduli i ≠ 0 := by
  fin_cases i <;> decide

/-- The moduli of the game are pairwise coprime. -/
theorem moduli_pairwiseCoprime :
    Set.Pairwise ((Finset.univ : Finset (Fin 3)) : Set (Fin 3))
      (Function.onFun Nat.Coprime moduli) := by
  intro i _ j _ hij
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

/-- The product of the moduli of the game is the size `60` of the age range. -/
theorem prod_moduli : (∏ i, moduli i) = 60 := by
  decide

/-- The recovery map of the age-guessing game: a reported triple of remainders is sent to the
canonical Chinese-remainder residue below `60`. -/
def recover (r : Fin 3 × Fin 4 × Fin 5) : Fin 60 :=
  ⟨(Nat.chineseRemainderOfFinset (residues r) moduli Finset.univ moduli_ne_zero
      moduli_pairwiseCoprime : ℕ), by
    have h := Nat.chineseRemainderOfFinset_lt_prod (residues r) moduli moduli_ne_zero
      moduli_pairwiseCoprime
    rw [prod_moduli] at h
    exact h⟩

/-- The concrete game query: divide an age in the range `{0, …, 59}` by `3`, `4`, and `5` and
report the three remainders. -/
def ageTriple (a : Fin 60) : Fin 3 × Fin 4 × Fin 5 :=
  (⟨a.val % 3, Nat.mod_lt a.val (by decide)⟩, ⟨a.val % 4, Nat.mod_lt a.val (by decide)⟩,
    ⟨a.val % 5, Nat.mod_lt a.val (by decide)⟩)

/-- The bundled bijection of the age-guessing game: the CRT residue `recover` on the forward side
and the remainder query `ageTriple` on the inverse side. -/
def recoverEquiv : (Fin 3 × Fin 4 × Fin 5) ≃ Fin 60 :=
  { toFun := recover
    invFun := ageTriple
    left_inv := sorry
    right_inv := sorry }

/-- The recovered age is exactly the canonical Chinese-remainder residue below `60`. -/
theorem recover_apply (r : Fin 3 × Fin 4 × Fin 5) :
    (recover r : Fin 60).val =
      (Nat.chineseRemainderOfFinset (residues r) moduli Finset.univ moduli_ne_zero
        moduli_pairwiseCoprime : ℕ) :=
  sorry

/-- The recovered age is congruent to the first reported remainder modulo `3`. -/
theorem recover_r3 (r : Fin 3 × Fin 4 × Fin 5) :
    (recover r : Fin 60).val ≡ r.1.val [MOD 3] :=
  sorry

/-- The recovered age is congruent to the second reported remainder modulo `4`. -/
theorem recover_r4 (r : Fin 3 × Fin 4 × Fin 5) :
    (recover r : Fin 60).val ≡ r.2.1.val [MOD 4] :=
  sorry

/-- The recovered age is congruent to the third reported remainder modulo `5`. -/
theorem recover_r5 (r : Fin 3 × Fin 4 × Fin 5) :
    (recover r : Fin 60).val ≡ r.2.2.val [MOD 5] :=
  sorry

/-- Uniqueness of the recovered age: two reported triples give the same age in `Fin 60` exactly
when they are the same triple. -/
theorem recover_eq_iff (r r' : Fin 3 × Fin 4 × Fin 5) :
    recover r = recover r' ↔ r = r' :=
  sorry

/-- Recovering the age from the reported remainders returns the original age in range. -/
theorem ageTriple_recover (r : Fin 3 × Fin 4 × Fin 5) : ageTriple (recover r) = r :=
  sorry

/-- Reporting the remainders of an age and then recovering gives the same age. -/
theorem recover_ageTriple (a : Fin 60) : recover (ageTriple a) = a :=
  sorry

/-- The reported remainders determine the age in range: `ageTriple` is injective on `Fin 60`. -/
theorem ageTriple_injective : Function.Injective ageTriple :=
  sorry

/-- The congruence bridge to the Chinese remainder theorem: congruence modulo `3`, `4`, and `5`
is congruence modulo the product `60`. -/
theorem modEq_iff (a a' : ℕ) :
    (a ≡ a' [MOD 3] ∧ a ≡ a' [MOD 4] ∧ a ≡ a' [MOD 5]) ↔ a ≡ a' [MOD 60] :=
  sorry

/-- Arbitrary natural ages with the reported triple are exactly the
congruence class of the recovered representative. -/
theorem reported_remainders_iff (r : Fin 3 × Fin 4 × Fin 5) (a : ℕ) :
    (a % 3 = r.1.val ∧ a % 4 = r.2.1.val ∧ a % 5 = r.2.2.val) ↔
      a ≡ (recover r).val [MOD 60] :=
  sorry

/-- The three remainders determine one age in any specified block of
60 consecutive natural ages. -/
theorem recover_in_interval (r : Fin 3 × Fin 4 × Fin 5) (lo : ℕ) :
    ∃! a : ℕ, lo ≤ a ∧ a < lo + 60 ∧
      a % 3 = r.1.val ∧ a % 4 = r.2.1.val ∧ a % 5 = r.2.2.val :=
  sorry

end AgeGuessing

/-- Exercise 2.4.2: the age-guessing game has an exact answer. Each reported triple of remainders
`r : Fin 3 × Fin 4 × Fin 5` is realized by exactly one age in the complete residue range
`{0, …, 59}`, namely `AgeGuessing.recover r`; the remainders are read off by
`AgeGuessing.ageTriple`. -/
theorem Exercise_2_4_2 (r : Fin 3 × Fin 4 × Fin 5) :
    ∃! a : Fin 60, AgeGuessing.ageTriple a = r :=
  sorry

-- Canonical owners underlying this item: the finite-family Chinese-remainder producer with its
-- range bound, the pairwise-coprimality dictionary, and the chapter's theorem surface.
#check Nat.chineseRemainderOfFinset
#check Nat.chineseRemainderOfFinset_lt_prod
#check Nat.modEq_and_modEq_iff_modEq_mul
#check AgeGuessing.recover
#check AgeGuessing.recoverEquiv
#check AgeGuessing.ageTriple
#check AgeGuessing.ageTriple_recover
#check AgeGuessing.recover_ageTriple
#check AgeGuessing.modEq_iff
#check CRT.IsCRTSolution
#check CRT.crtSolution_unique_modEq

end
