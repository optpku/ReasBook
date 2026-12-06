/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Int.ModEq
public import Mathlib.RingTheory.Idempotents
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Exercise_2_4_1_Congruence
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Theorem_2_4_1

/-!
# Exercise 2.4.1: the CRT idempotents for the moduli `3, 5, 7`

The source (printed as Exercise 2.14, in the proof of the Chinese remainder theorem,
Theorem 2.6) asks the reader to compute the values `e₁, e₂, e₃` of the proof in the case
`k = 3`, `n₁ = 3`, `n₂ = 5`, `n₃ = 7`, where `eⱼ = nⱼ* · tⱼ` with `nⱼ* = n / nⱼ` the product of
the other moduli and `tⱼ` an inverse of `nⱼ*` modulo `nⱼ`, and where (2.6) says `eⱼ ≡ 1 (mod nⱼ)`
and `eⱼ ≡ 0 (mod nᵢ)` for `i ≠ j`. With `n = 3 · 5 · 7 = 105` one has `n₁* = 35`, `n₂* = 21`,
`n₃* = 15` and `t₁ = 2`, `t₂ = 1`, `t₃ = 1`, hence `e₁ = 70`, `e₂ = 21`, `e₃ = 15`. The
source also asks for an integer `a` with `a ≡ 1 (mod 3)`, `a ≡ -1 (mod 5)` and
`a ≡ 5 (mod 7)`; the answer is `a = 124`, and the solution class is unique modulo `105`.

The index `j : Fin 3` stands for the source index `j + 1`. The moduli are natural numbers (as in
`CRT.IsCRTSolution`), the multipliers, inverses, idempotents and residues are integers. The generic
vocabulary — the multiplier `CRTDataset.t`, the congruence class (2.6)
`CRTDataset.congruenceClass` and the combination `CRTDataset.crtSolution` — lives in
`Ch2.Exercise_2_4_1_Congruence`; the system of congruences is `CRT.IsCRTSolution` from
`Ch2.Theorem_2_4_1`. This file owns the concrete data of the exercise.
-/

public section

open scoped Function

namespace CRTExercise

/-- The moduli `n₁, n₂, n₃` of the source: `moduli 0 = 3`, `moduli 1 = 5`, `moduli 2 = 7`. -/
def moduli : Fin 3 → ℕ :=
  ![3, 5, 7]

/-- The integer form `n₁ = 3`, `n₂ = 5`, `n₃ = 7` of the moduli, as consumed by (2.6) and by the
product construction of the proof. -/
def moduliInt : Fin 3 → ℤ :=
  ![3, 5, 7]

/-- The source's auxiliary integers `nⱼ* = n / nⱼ`, the product of the other moduli:
`n₁* = 35`, `n₂* = 21`, `n₃* = 15`. -/
def multipliers : Fin 3 → ℤ :=
  ![35, 21, 15]

/-- The source's inverses `t₁ = 2`, `t₂ = 1`, `t₃ = 1` of `nⱼ*` modulo `nⱼ`. -/
def inverses : Fin 3 → ℤ :=
  ![2, 1, 1]

/-- The source's idempotents `eⱼ = nⱼ* · tⱼ`, namely `e₁ = 70`, `e₂ = 21`, `e₃ = 15`. -/
def idempotent : Fin 3 → ℤ :=
  ![70, 21, 15]

/-- The source residues `a₁ = 1`, `a₂ = -1`, `a₃ = 5` of the system solved in the second part. -/
def residues : Fin 3 → ℤ :=
  ![1, -1, 5]

/-- The least nonnegative representatives `1, 4, 5` of the residues `1, -1, 5` modulo `3, 5, 7`,
the form consumed by `Nat.chineseRemainderOfFinset`. -/
def residuesNat : Fin 3 → ℕ :=
  ![1, 4, 5]

/-- The source's answer `a = 124` to the system `a ≡ 1 (mod 3)`, `a ≡ -1 (mod 5)`,
`a ≡ 5 (mod 7)`. -/
def solution : ℤ :=
  124

/-- The idempotent answer paired with the solution answer. -/
def answer : (Fin 3 → ℤ) × ℤ :=
  (idempotent, solution)

/-- Exercise 2.4.1: the idempotent values and the solution value computed in the case of the
moduli `3`, `5`, `7`, displayed as `e₁ = 70`, `e₂ = 21`, `e₃ = 15`, and `a = 124`. The printed
label in the source is Exercise 2.14. -/
theorem answer_spec :
    answer = (![70, 21, 15], (124 : ℤ)) :=
  sorry

/-- Unfolding of the answer: its first component is `idempotent` and its second component is
`solution`. -/
theorem answer_def : answer = (idempotent, solution) :=
  sorry

/-- Value of the moduli at every index. -/
theorem moduli_eq (j : Fin 3) : moduli j = ![3, 5, 7] j :=
  sorry

/-- Value of the integer moduli at every index. -/
theorem moduliInt_eq (j : Fin 3) : moduliInt j = ![3, 5, 7] j :=
  sorry

/-- The concrete moduli `3, 5, 7` are nonzero. -/
theorem moduli_ne_zero (j : Fin 3) : moduli j ≠ 0 :=
  sorry

/-- The moduli are pairwise coprime: `Nat.Coprime 3 5`, `Nat.Coprime 3 7` and
`Nat.Coprime 5 7`. This is the "relatively prime in pairs" hypothesis of Theorem 2.6 in the case
`k = 3`, `n₁ = 3`, `n₂ = 5`, `n₃ = 7`. -/
theorem moduli_pairwise_coprime :
    Set.Pairwise (Finset.univ : Finset (Fin 3)) (Function.onFun Nat.Coprime moduli) :=
  sorry

/-- The product of the moduli is `3 · 5 · 7 = 105`, the modulus of the solution class. -/
theorem prod_moduli : (∏ j : Fin 3, moduli j) = 105 :=
  sorry

/-- The multipliers are the products of the other moduli: they are the values of
`CRTDataset.t` on the integer moduli. -/
theorem multipliers_eq_t (j : Fin 3) : multipliers j = CRTDataset.t moduliInt j :=
  sorry

/-- The multipliers equal `n / nⱼ` for the product `n = 105`. -/
theorem multipliers_eq_prod_div (j : Fin 3) :
    CRTDataset.t moduliInt j = (∏ i : Fin 3, moduliInt i) / moduliInt j :=
  sorry

/-- The inverses satisfy `nⱼ* · tⱼ ≡ 1 (mod nⱼ)`, so `tⱼ` is a multiplicative inverse of `nⱼ*`
modulo `nⱼ`: `35 · 2 ≡ 1 (mod 3)`, `21 · 1 ≡ 1 (mod 5)`, `15 · 1 ≡ 1 (mod 7)`. -/
theorem inverses_spec (j : Fin 3) : multipliers j * inverses j ≡ 1 [ZMOD moduliInt j] :=
  sorry

/-- Componentwise value `e₁ = n₁* · t₁ = 35 · 2 = 70`. -/
theorem idempotent_zero : idempotent 0 = 70 :=
  sorry

/-- Componentwise value `e₂ = n₂* · t₂ = 21 · 1 = 21`. -/
theorem idempotent_one : idempotent 1 = 21 :=
  sorry

/-- Componentwise value `e₃ = n₃* · t₃ = 15 · 1 = 15`. -/
theorem idempotent_two : idempotent 2 = 15 :=
  sorry

/-- The computed idempotents are produced by the source formula `eⱼ = nⱼ* · tⱼ`. -/
theorem idempotent_eq_multiplier_mul_inverse (j : Fin 3) :
    idempotent j = multipliers j * inverses j :=
  sorry

/-- The computed idempotents satisfy (2.6): `eⱼ ≡ 1 (mod nⱼ)` and `eⱼ ≡ 0 (mod nᵢ)` for `i ≠ j`. -/
theorem idempotent_spec : CRTDataset.congruenceClass moduliInt idempotent :=
  sorry

/-- (2.6) characterizes the idempotents up to the product modulus `n = 105`: any integer family
satisfying `eⱼ ≡ 1 (mod nⱼ)` and `eⱼ ≡ 0 (mod nᵢ)` for `i ≠ j` is componentwise congruent to
`70, 21, 15` modulo `105`. -/
theorem idempotent_unique (e : Fin 3 → ℤ) (he : CRTDataset.congruenceClass moduliInt e) :
    ∀ j, e j ≡ idempotent j [ZMOD 105] :=
  sorry

/-- The ring-theoretic reading of (2.6): the reductions of `70, 21, 15` modulo `105` are
orthogonal idempotents in `ZMod 105`. -/
theorem idempotent_orthogonal :
    OrthogonalIdempotents (fun j : Fin 3 ↦ (idempotent j : ZMod 105)) :=
  sorry

/-- Existence clause: `a = 124` solves `a ≡ 1 (mod 3)`, `a ≡ -1 (mod 5)` and `a ≡ 5 (mod 7)`. -/
theorem solution_spec : CRT.IsCRTSolution moduli Finset.univ residues solution :=
  sorry

/-- Uniqueness clause: every integer solving the source's three congruences is congruent to
`solution = 124` modulo the product `3 · 5 · 7 = 105`. -/
theorem solution_unique (a : ℤ) (ha : CRT.IsCRTSolution moduli Finset.univ residues a) :
    a ≡ solution [ZMOD ∏ j : Fin 3, moduli j] :=
  sorry

/-- Solution-class clause: an integer `a` solves the three congruences if and only if
`a ≡ solution (mod 105)`. -/
theorem solution_class (a : ℤ) :
    CRT.IsCRTSolution moduli Finset.univ residues a ↔ a ≡ solution [ZMOD 105] :=
  sorry

/-- The answer `124` is the proof construction `∑ⱼ aⱼ eⱼ` for the source residues and
idempotents. -/
theorem solution_eq_crtSolution : CRTDataset.crtSolution residues idempotent = 124 :=
  sorry

/-- The canonical value produced by `Nat.chineseRemainderOfFinset` from the least nonnegative
residues `1, 4, 5` and the moduli `3, 5, 7` is `19`, the least nonnegative representative of the explicit answer `124`. -/
theorem chineseRemainder_value :
    ((Nat.chineseRemainderOfFinset residuesNat moduli Finset.univ
        (fun j _ ↦ moduli_ne_zero j) moduli_pairwise_coprime : ℕ) : ℤ) = solution % 105 :=
  sorry

end CRTExercise

end
