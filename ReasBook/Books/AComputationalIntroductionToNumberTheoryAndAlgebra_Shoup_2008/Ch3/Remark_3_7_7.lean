/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Fig3.1 normalized division with remainder.
All registers and digit loops are executable data. The while-correction is
unrolled twice, justified by its normalized-input correctness theorem. Source
line14's b_i is the printed indexing slip: the divisor digit is b_j.
-/

@[expose] public section

namespace ANT.Ch3

structure DivisionRegisters where
  remainder : ℕ → ℤ
  quotient : ℕ → ℤ

def mulSubLoop (B q : ℤ) (b : ℕ → ℤ) (i : ℕ) :
    ℕ → ℕ → (ℕ → ℤ) → ℤ → (ℕ → ℤ) × ℤ
  | 0, _, r, carry => (r, carry)
  | count + 1, j, r, carry =>
      let tmp := r (i + j) - q * b j + carry
      mulSubLoop B q b i count (j + 1) (Function.update r (i + j) (tmp % B)) (tmp / B)

/-- Figure 3.1 line 14 prints b_i. The surrounding prose adds back the whole divisor,
so the digit inside the j loop is b_j. At base four, 8 divided by 9 otherwise gives remainder 4. -/
def addBackLoop (B : ℤ) (b : ℕ → ℤ) (i : ℕ) :
    ℕ → ℕ → (ℕ → ℤ) → ℤ → (ℕ → ℤ) × ℤ
  | 0, _, r, carry => (r, carry)
  | count + 1, j, r, carry =>
      let tmp := r (i + j) + b j + carry
      addBackLoop B b i count (j + 1) (Function.update r (i + j) (tmp % B)) (tmp / B)

def mulSubPass (B : ℤ) (ell : ℕ) (q : ℤ) (b : ℕ → ℤ) (i : ℕ) (r : ℕ → ℤ) : ℕ → ℤ :=
  let out := mulSubLoop B q b i ell 0 r 0
  Function.update out.1 (i + ell) (r (i + ell) + out.2)

def addBackPass (B : ℤ) (ell : ℕ) (b : ℕ → ℤ) (i : ℕ) (r : ℕ → ℤ) : ℕ → ℤ :=
  let out := addBackLoop B b i ell 0 r 0
  Function.update out.1 (i + ell) (r (i + ell) + out.2)

/-- Return corrected registers, corrected q_i and actual add-back pass count. -/
def correctDivisionDigit (B : ℤ) (ell : ℕ) (b : ℕ → ℤ) (i : ℕ) :
    ℕ → (ℕ → ℤ) → ℤ → (ℕ → ℤ) × ℤ × ℕ
  | 0, r, q => (r, q, 0)
  | fuel + 1, r, q =>
      if r (i + ell) < 0 then
        let out := correctDivisionDigit B ell b i fuel (addBackPass B ell b i r) (q - 1)
        (out.1, out.2.1, out.2.2 + 1)
      else (r, q, 0)

def divisionOuter (B : ℤ) (ell : ℕ) (b : ℕ → ℤ) : ℕ → DivisionRegisters → DivisionRegisters
  | 0, state => state
  | remaining + 1, state =>
      let i := remaining
      let estimate := (state.remainder (i + ell) * B + state.remainder (i + ell - 1)) / b (ell - 1)
      let q := if B ≤ estimate then B - 1 else estimate
      let r := mulSubPass B ell q b i state.remainder
      let corrected := correctDivisionDigit B ell b i 2 r q
      divisionOuter B ell b remaining
        ⟨corrected.1, Function.update state.quotient i corrected.2.1⟩

def fig31Registers (B : ℕ) (as bs : List ℕ) : DivisionRegisters :=
  let initial : DivisionRegisters := ⟨fun i ↦ (as.getD i 0 : ℤ), fun _ ↦ 0⟩
  divisionOuter B bs.length (fun j ↦ (bs.getD j 0 : ℤ)) (as.length - bs.length + 1) initial

def fig31Outputs (B : ℕ) (as bs : List ℕ) : List ℕ × List ℕ :=
  let state := fig31Registers B as bs
  ((List.range (as.length - bs.length + 1)).map (fun i ↦ (state.quotient i).toNat),
    (List.range bs.length).map (fun i ↦ (state.remainder i).toNat))

/-- The normalized source input, including leading zeroes permitted in a.
The divisor's top digit is at least B/2; no false equal-length padding is imposed. -/
def NormalizedDivisionInput (B : ℕ) (as bs : List ℕ) : Prop :=
  1 < B ∧ 0 < bs.length ∧ bs.length ≤ as.length ∧
    (∀ d ∈ as, d < B) ∧ (∀ d ∈ bs, d < B) ∧
    B ≤ 2 * bs.getLastD 0

/-- Full quotient/remainder output, with source digit lengths and legal digits.
This also justifies the at-most-two-pass correction refinement above. -/
theorem normalized_division_algorithm (B : ℕ) (as bs : List ℕ)
    (h : NormalizedDivisionInput B as bs) :
    let out := fig31Outputs B as bs
    Nat.ofDigits B out.1 = Nat.ofDigits B as / Nat.ofDigits B bs ∧
    Nat.ofDigits B out.2 = Nat.ofDigits B as % Nat.ofDigits B bs ∧
    out.1.length = as.length - bs.length + 1 ∧ out.2.length = bs.length ∧
    (∀ d ∈ out.1, d < B) ∧ (∀ d ∈ out.2, d < B) := by sorry

theorem normalized_division_register_ranges (B : ℕ) (as bs : List ℕ)
    (h : NormalizedDivisionInput B as bs) :
    (∀ i : ℕ, i < as.length - bs.length + 1 →
      0 ≤ (fig31Registers B as bs).quotient i ∧ (fig31Registers B as bs).quotient i < B) ∧
    (∀ i : ℕ, i < bs.length →
      0 ≤ (fig31Registers B as bs).remainder i ∧ (fig31Registers B as bs).remainder i < B) := by sorry

end ANT.Ch3

end
