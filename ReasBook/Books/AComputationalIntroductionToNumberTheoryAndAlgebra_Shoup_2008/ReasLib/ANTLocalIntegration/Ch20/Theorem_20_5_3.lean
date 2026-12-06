/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Algorithm_20_3_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.Theorem_20_5_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.Theorem_20_5_4_OddSplitter
import Mathlib.Tactic.LinearCombination
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.CountedRandomFieldRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomFieldRAM
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.FieldTheory.Finite.Basic
@[expose] public section
open Polynomial ANTLocal.Computation
open scoped ENNReal

namespace ANTLocal.Ch20.Theorem_20_5_3
theorem equal_degree_factorization_char_two :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F],
        ringChar F = 2 →
      ∀ (f : F[X]) (k : ℕ), f.Monic → Squarefree f → 0 < f.natDegree → 0 < k →
        (∀ r : F[X], Irreducible r → r ∣ f → r.natDegree=k) →
        RandomFieldRAM.LasVegasWithin code (polynomialInput [k,Fintype.card F] [f])
          (fun out ↦ ∃ factors : List (F[X] × ℕ),
            ANTLocal.Ch20.factorizationOutput out factors ∧
            (∀ z ∈ factors, z.1.Monic ∧ Irreducible z.1 ∧ z.1.natDegree=k ∧ z.2=1) ∧
            factors.Pairwise (fun a b ↦ a.1 ≠ b.1) ∧ (factors.map Prod.fst).prod=f)
          (C*k*f.natDegree^2*Nat.size (Fintype.card F)) (C*(f.natDegree+1)^2) :=
  ANTLocal.Ch20.Theorem_20_5_2.equal_degree_factorization_char_two

/-- Includes the source charge of one field operation per random draw. -/
theorem equal_degree_factorization_char_two_counted :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F],
        ringChar F = 2 →
      ∀ (f : F[X]) (k : ℕ), f.Monic → Squarefree f → 0 < f.natDegree → 0 < k →
        (∀ r : F[X], Irreducible r → r ∣ f → r.natDegree=k) →
        CountedRandomFieldRAM.LasVegasWithin code (polynomialInput [k,Fintype.card F] [f])
          (fun out ↦ ∃ factors : List (F[X] × ℕ),
            ANTLocal.Ch20.factorizationOutput out factors ∧
            (∀ z ∈ factors, z.1.Monic ∧ Irreducible z.1 ∧ z.1.natDegree=k ∧ z.2=1) ∧
            factors.Pairwise (fun a b ↦ a.1 ≠ b.1) ∧ (factors.map Prod.fst).prod=f)
          (C*k*f.natDegree^2*Nat.size (Fintype.card F)) (C*(f.natDegree+1)^2) :=
  ANTLocal.Ch20.Theorem_20_5_2.equal_degree_factorization_char_two_counted
end ANTLocal.Ch20.Theorem_20_5_3

namespace ANTLocal.Ch20.Theorem_20_5_3
noncomputable def uniformProbability {E : Type*} [Fintype E] (P : E → Prop) : ℚ := by
  classical
  exact ((Finset.univ.filter P).card:ℚ)/(Fintype.card E)
theorem odd_split_distribution {E : Type*} [Field E] [Fintype E] (h2 : (2:E) ≠ 0) :
    (∀ a : E, a ≠ 0 → a^((Fintype.card E-1)/2)=1 ∨
      a^((Fintype.card E-1)/2) = -1) ∧
    uniformProbability (fun a : E ↦ a^((Fintype.card E-1)/2)-1=0)=
      ((Fintype.card E:ℚ)-1)/(2*(Fintype.card E:ℚ)) ∧
    uniformProbability (fun a : E ↦ a^((Fintype.card E-1)/2)-1 = -1)=
      1/(Fintype.card E:ℚ) ∧
    uniformProbability (fun a : E ↦ a^((Fintype.card E-1)/2)-1 = -2)=
      ((Fintype.card E:ℚ)-1)/(2*(Fintype.card E:ℚ)) := by
  classical
  let Q := Fintype.card E
  let n := (Q - 1)/2
  let T : E → E := OddCharacteristicRetry.oddSplitter
  have neTwo : ringChar E ≠ 2 := fun h => h2 (by
    letI : CharP E 2 := h ▸ ringChar.charP E
    exact CharP.cast_eq_zero E 2)
  have charP : 2 < ringChar E := (CharP.char_is_prime E (ringChar E)).two_le.lt_of_ne' neTwo
  have spec : ∀ a : E, a ≠ 0 → T a = 0 ∨ T a = -2 :=
    fun a h => OddCharacteristicRetry.oddSplitter_eq_zero_or_neg_two_of_ne_zero charP h
  have zero : T 0 = -1 := OddCharacteristicRetry.oddSplitter_at_zero charP
  have minusOne (a : E) : T a = -1 ↔ a = 0 := by
    refine ⟨fun h => ?_, fun h => h ▸ zero⟩
    by_contra nonzero
    rcases spec a nonzero with alt | alt
    · exact zero_ne_one (by linear_combination alt - h)
    · exact one_ne_zero (by linear_combination alt - h)
  have minusTwo (a : E) : T a ≠ 0 ↔ a = 0 ∨ T a = -2 := by
    constructor
    · intro h
      by_cases ha : a = 0
      · exact Or.inl ha
      · exact Or.inr ((spec a ha).resolve_left h)
    · rintro (rfl | h)
      · rw [zero]; exact neg_ne_zero.mpr one_ne_zero
      · rw [h]; exact neg_ne_zero.mpr h2
  have cardA : Nat.card {a : E // T a = 0} = n :=
    OddCharacteristicRetry.oddSplitter_zero_fiber_card charP
  have cardBC : Nat.card {a : E // T a ≠ 0} = n+1 :=
    OddCharacteristicRetry.oddSplitter_nonzero_fiber_card charP
  have cardB : Nat.card {a : E // T a = -1} = 1 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight minusOne), Nat.card_eq_fintype_card,
      Fintype.card_subtype_eq]
  have cardC : Nat.card {a : E // T a = -2} = n := by
    have disjoint : Disjoint (fun a : E => a = 0) (fun a => T a = -2) := by
      intro S hS₁ hS₂ a ha
      have h0 : a = 0 := hS₁ a ha
      have h2' : T a = -2 := hS₂ a ha
      rw [h0, zero] at h2'
      exact one_ne_zero (by linear_combination h2')
    rw [Nat.card_congr (Equiv.subtypeEquivRight minusTwo), Nat.card_eq_fintype_card,
      Fintype.card_subtype_or_disjoint _ _ disjoint, Fintype.card_subtype_eq] at cardBC
    rw [Nat.card_eq_fintype_card]
    omega
  have cardEq : Q = 2*n+1 := by
    have h := FiniteField.odd_card_of_char_ne_two (F:=E) neTwo
    have large : 1 < Q := Fintype.one_lt_card
    dsimp [n,Q] at *; omega
  have exactMass (P : E → Prop) : uniformProbability P = (Nat.card {a : E // P a} : ℚ) / Q := by
    unfold uniformProbability
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have Qpos : (0 : ℚ) < Q := by exact_mod_cast Fintype.card_pos (α:=E)
  have hcast : (Q : ℚ) = 2*(n : ℚ)+1 := by exact_mod_cast cardEq
  have half : (n : ℚ) / Q = ((Q:ℚ)-1)/(2*Q) := by
    field_simp
    linarith
  change (∀ a : E, a ≠ 0 → a^n=1 ∨ a^n= -1) ∧
    uniformProbability (fun a : E => T a=0) = ((Q:ℚ)-1)/(2*Q) ∧
    uniformProbability (fun a : E => T a= -1) = 1/(Q:ℚ) ∧
    uniformProbability (fun a : E => T a= -2) = ((Q:ℚ)-1)/(2*Q)
  refine ⟨?_,?_,?_,?_⟩
  · intro a ha
    rcases spec a ha with h | h
    · left
      exact sub_eq_zero.mp h
    · right
      change a^n-1= -2 at h
      linear_combination h
  · rwa [exactMass,cardA]
  · rw [exactMass,cardB, Nat.cast_one]
  · rwa [exactMass,cardC]
theorem worst_two_factor_failure (q : ℕ) (hq : 3 ≤ q) :
    (((q:ℚ)-1)/(2*q))^2+(((q:ℚ)+1)/(2*q))^2=
      (1/2:ℚ)*(1+1/(q:ℚ)^2) ∧
    (((q:ℚ)-1)/(2*q))^2+(((q:ℚ)+1)/(2*q))^2 ≤ (5/9:ℚ) := by
  obtain ⟨hEq, hBound⟩ := PrintedTheorem_20_8.two_factor_same_side_bound q hq
  constructor
  · rw [hEq, div_eq_mul_inv, mul_comm]
    norm_num
  · rwa [hEq]
theorem crt_polynomial_compatibility {F A B : Type*} [Field F] [CommRing A] [CommRing B]
    [Algebra F A] [Algebra F B] (e : A ≃ₐ[F] B) (p : F[X]) (a : A) :
    e (aeval a p)=aeval (e a) p :=
  (Polynomial.aeval_algHom_apply e a p).symm
end ANTLocal.Ch20.Theorem_20_5_3
