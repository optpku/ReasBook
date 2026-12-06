/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Theorem_4_1_1
public import Mathlib.Data.Int.GCD

/-!
# Extended Euclidean coefficient columns of Theorem 4.2.1

Source (Shoup, §4.2). Given the Euclidean remainder column `r 0 = a`, `r 1 = b`, … and the
quotient column `q 1, …, q λ` of Theorem 4.1.1, the extended Euclidean algorithm defines
integer coefficient columns by

`s 0 = 1`, `t 0 = 0`, `s 1 = 0`, `t 1 = 1`,
`s (i+2) = s i - s (i+1) * q (i+1)`, `t (i+2) = t i - t (i+1) * q (i+1)`.

The source PDF prints the equivalent `1`-indexed forms `s (i+1) = s (i-1) - s i * q i` and
`t (i+1) = t (i-1) - t i * q i`; the implemented `q (i+1)` shift is the same statement.

The concrete pair of columns is the computable recursion `coeffColumns`. The structure `Coeffs`
owns those columns for a fixed sequence `S : EuclidSequenceData a b hab`: the rows `r`, `q`
(the `ℤ` rows read off `S`), the concrete base values `s 0 = 1`, `t 0 = 0`, `s 1 = 0`,
`t 1 = 1` and the recurrence as definitional/rfl lemmas;
the Bézout identity, determinant identity and bounds are separate source theorems, not fields.
-/

@[expose] public section

namespace EuclidSequence

/-- The concrete coefficient columns `(s, t)` of the extended Euclidean algorithm attached to a
remainder column `r` and a quotient column `q` (with the source's shift `q (i+1)`): the computable
recursion `(s 0, t 0) = (1, 0)`, `(s 1, t 1) = (0, 1)`, and
`(s (i+2), t (i+2)) = (s i - s (i+1) * q (i+1), t i - t (i+1) * q (i+1))`. -/
def coeffColumns (q : ℕ → ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | 1 => (0, 1)
  | i + 2 => ((coeffColumns q i).1 - (coeffColumns q (i + 1)).1 * q (i + 1),
      (coeffColumns q i).2 - (coeffColumns q (i + 1)).2 * q (i + 1))

/-- The coefficient columns as a pair of sequences `(s, t)`; this is the source's `ℤ`-valued data
`(s i, t i)` for `i = 0, …, λ + 1`. -/
abbrev CoeffColumns (_q : ℕ → ℤ) : Type := ℕ → ℤ × ℤ

/-- The base value `s 0 = 1`. -/
theorem coeffColumns_s_zero (_q : ℕ → ℤ) : (coeffColumns _q 0).1 = 1 :=
  rfl

/-- The base value `t 0 = 0`. -/
theorem coeffColumns_t_zero (_q : ℕ → ℤ) : (coeffColumns _q 0).2 = 0 := rfl

/-- The base value `s 1 = 0`. -/
theorem coeffColumns_s_one (_q : ℕ → ℤ) : (coeffColumns _q 1).1 = 0 := rfl

/-- The base value `t 1 = 1`. -/
theorem coeffColumns_t_one (_q : ℕ → ℤ) : (coeffColumns _q 1).2 = 1 := rfl

/-- The source recurrence for both columns: `s (i+2) = s i - s (i+1) * q (i+1)` and
`t (i+2) = t i - t (i+1) * q (i+1)`. -/
theorem coeffColumns_recur (q : ℕ → ℤ) (i : ℕ) :
    (coeffColumns q (i + 2)).1 = (coeffColumns q i).1 - (coeffColumns q (i + 1)).1 * q (i + 1) ∧
      (coeffColumns q (i + 2)).2 = (coeffColumns q i).2 - (coeffColumns q (i + 1)).2 * q (i + 1) :=
  ⟨rfl, rfl⟩

/-- The extended Euclidean coefficient data for the sequence `S = EuclidSequenceData a b hab`:
the `ℤ` rows `r`, `q` read off `S` (with the quotient column shifted to the source indexing) and the concrete coefficient
columns `s`, `t` given by the recursion `coeffColumns q`. The structure carries only
construction data and the defining equations; the Bézout identity, the alternating determinant
identity and the bounds are stated separately as the numbered theorems of Theorem 4.2.1. -/
structure Coeffs {a b : ℕ} {hab : b ≤ a} (S : EuclidSequenceData a b hab) where
  /-- The remainder column as a `ℤ`-valued sequence. -/
  r : ℕ → ℤ
  /-- The source quotient column, with index zero reserved. -/
  q : ℕ → ℤ
  /-- The coefficient of `a`. -/
  s : ℕ → ℤ
  /-- The coefficient of `b`. -/
  t : ℕ → ℤ
  /-- The rows `r` are the remainders of `S`. -/
  r_eq : ∀ n, r n = (S.r n : ℤ)
  q_zero : q 0 = 0
  q_eq : ∀ n, q (n + 1) = (S.q n : ℤ)
  /-- The columns are the extended Euclidean recursion on the quotient column. -/
  columns_eq : ∀ n, (s n, t n) = coeffColumns q n

variable {a b : ℕ} {hab : b ≤ a}

/-- The coefficient columns of a fixed sequence `S`: the rows are the `ℤ`-casts of `S.r` and
`S.q`, and the columns are the concrete recursion `coeffColumns` on the quotient row. This is
the construction data only; no theorem conclusion is assumed. -/
def Coeffs.ofSequence {a b : ℕ} {hab : b ≤ a} (S : EuclidSequenceData a b hab) : Coeffs S where
  r := fun n => (S.r n : ℤ)
  q := fun | 0 => 0 | m + 1 => (S.q m : ℤ)
  s := fun n => (coeffColumns (fun | 0 => 0 | m + 1 => (S.q m : ℤ)) n).1
  t := fun n => (coeffColumns (fun | 0 => 0 | m + 1 => (S.q m : ℤ)) n).2
  r_eq := fun _ => rfl
  q_zero := rfl
  q_eq := fun _ => rfl
  columns_eq := fun _ => rfl

/-- The columns `s`, `t` of the coefficient data are exactly the computable recursion on `q`. -/
theorem Coeffs.s_eq_coeffColumns {S : EuclidSequenceData a b hab} (C : Coeffs S) (i : ℕ) :
    C.s i = (coeffColumns C.q i).1 :=
  congrArg Prod.fst (C.columns_eq i)

/-- The column `t` of the coefficient data is exactly the computable recursion on `q`. -/
theorem Coeffs.t_eq_coeffColumns {S : EuclidSequenceData a b hab} (C : Coeffs S) (i : ℕ) :
    C.t i = (coeffColumns C.q i).2 :=
  congrArg Prod.snd (C.columns_eq i)

/-- The base value `s 0 = 1` of the coefficient data. -/
theorem Coeffs.s_zero {S : EuclidSequenceData a b hab} (C : Coeffs S) : C.s 0 = 1 := by
  rw [C.s_eq_coeffColumns 0]
  exact coeffColumns_s_zero C.q

/-- The base value `t 0 = 0` of the coefficient data. -/
theorem Coeffs.t_zero {S : EuclidSequenceData a b hab} (C : Coeffs S) : C.t 0 = 0 := by
  rw [C.t_eq_coeffColumns 0]
  exact coeffColumns_t_zero C.q

/-- The base value `s 1 = 0` of the coefficient data. -/
theorem Coeffs.s_one {S : EuclidSequenceData a b hab} (C : Coeffs S) : C.s 1 = 0 := by
  rw [C.s_eq_coeffColumns 1]
  exact coeffColumns_s_one C.q

/-- The base value `t 1 = 1` of the coefficient data. -/
theorem Coeffs.t_one {S : EuclidSequenceData a b hab} (C : Coeffs S) : C.t 1 = 1 := by
  rw [C.t_eq_coeffColumns 1]
  exact coeffColumns_t_one C.q

/-- The source recurrence for `s` and `t`, read off the coefficient data. -/
theorem Coeffs.recur {S : EuclidSequenceData a b hab} (C : Coeffs S) (i : ℕ) :
    C.s (i + 2) = C.s i - C.s (i + 1) * C.q (i + 1) ∧
      C.t (i + 2) = C.t i - C.t (i + 1) * C.q (i + 1) := by
  have h := coeffColumns_recur C.q i
  rw [C.s_eq_coeffColumns, C.s_eq_coeffColumns, C.s_eq_coeffColumns,
    C.t_eq_coeffColumns, C.t_eq_coeffColumns, C.t_eq_coeffColumns]
  exact h

/-- The source recurrence for `s`, read off the coefficient data. -/
theorem Coeffs.s_recur {S : EuclidSequenceData a b hab} (C : Coeffs S) (i : ℕ) :
    C.s (i + 2) = C.s i - C.s (i + 1) * C.q (i + 1) :=
  (C.recur i).1

/-- The source recurrence for `t`, read off the coefficient data. -/
theorem Coeffs.t_recur {S : EuclidSequenceData a b hab} (C : Coeffs S) (i : ℕ) :
    C.t (i + 2) = C.t i - C.t (i + 1) * C.q (i + 1) :=
  (C.recur i).2

/-- The source conditions defining extended Euclidean coefficient data, in unbundled `Prop` form:
the rows read off `S`, the columns are the recursion on `q`, and the base values and recurrence
hold. The identities and bounds of Theorem 4.2.1 are not part of this predicate. -/
def Defining {a b : ℕ} {hab : b ≤ a} (S : EuclidSequenceData a b hab)
    (r q s t : ℕ → ℤ) : Prop :=
  (∀ n, r n = (S.r n : ℤ)) ∧ q 0 = 0 ∧ (∀ n, q (n + 1) = (S.q n : ℤ)) ∧
    (∀ n, (s n, t n) = coeffColumns q n)

/-- The unbundled predicate `Defining` holds for the projections of `Coeffs`. -/
theorem Defining.ofCoeffs {a b : ℕ} {hab : b ≤ a} {S : EuclidSequenceData a b hab}
    (C : Coeffs S) : Defining S C.r C.q C.s C.t :=
  ⟨C.r_eq, C.q_zero, C.q_eq, C.columns_eq⟩

/-- `Defining` characterizes exactly the construction data of `Coeffs`. -/
theorem defining_iff_exists_coeffs {a b : ℕ} {hab : b ≤ a} (S : EuclidSequenceData a b hab)
    (r q s t : ℕ → ℤ) :
    Defining S r q s t ↔ ∃ C : Coeffs S, C.r = r ∧ C.q = q ∧ C.s = s ∧ C.t = t :=
  sorry

/-- Canonical construction of the coefficient data from the positive-input Euclidean sequence
owner `seqOfPos hb h`. -/
noncomputable def coefficientsOfPos {a b : ℕ} (hb : 0 < b) (h : b ≤ a) :
    Coeffs (seqOfPos hb h) :=
  Coeffs.ofSequence _

end EuclidSequence
