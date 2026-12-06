/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_8_6_RowReduction

/-!
# Remark 14.8.6: standing hypotheses for the following exercises

Remark 14.8.6 fixes the standing setup for the three exercises that follow: `A` is an arbitrary
`m × n` matrix over a field `F`, `X` is an invertible `m × m` matrix, `B` is an `m × n` matrix in
reduced row echelon form, and `X A = B`.

The bundled setup is owned by the reusable record `Ch14.RowReductionSetup` in
`Ch14/Remark_14_8_6_RowReduction.lean`, with data fields `A`, `X`, `B` (all concrete matrices), the
invertibility field `IsUnit X`, the row equation `X * A = B`, and the reduced row echelon field
`IsReducedRowEchelon B`. This file owns the source-facing unbundled reading
`Ch14.IsRowReductionSetup` and its specification lemma. The remark asserts no theorem; the
conclusions of the following exercises, such as column null space invariance or uniqueness of `B`,
are separate items owned by their own files.
-/

public section

namespace Ch14

universe u

/-- Remark 14.8.6: the standing hypothesis for the following exercises. `A` is an arbitrary
`m × n` matrix over the field `F`, `X` is an invertible `m × m` matrix (`IsUnit X`), `B` is an
`m × n` matrix in reduced row echelon form, and `X * A = B`. -/
def IsRowReductionSetup {F : Type u} [Field F] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F) (X : Matrix (Fin m) (Fin m) F)
    (B : Matrix (Fin m) (Fin n) F) : Prop :=
  IsUnit X ∧ X * A = B ∧ IsReducedRowEchelon B

/-- Specification of `IsRowReductionSetup`: the unbundled standing hypotheses of Remark 14.8.6 hold
for `A`, `X`, `B` exactly when there is a bundled `RowReductionSetup` with those data. -/
theorem isRowReductionSetup_iff {F : Type u} [Field F] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F) (X : Matrix (Fin m) (Fin m) F)
    (B : Matrix (Fin m) (Fin n) F) :
    IsRowReductionSetup A X B ↔
      ∃ S : RowReductionSetup F m n, S.A = A ∧ S.X = X ∧ S.B = B := sorry

/-- Construction of the bundled setup from the unbundled standing hypotheses of Remark 14.8.6. -/
def isRowReductionSetup.toSetup {F : Type u} [Field F] {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) F} {X : Matrix (Fin m) (Fin m) F}
    {B : Matrix (Fin m) (Fin n) F} (h : IsRowReductionSetup A X B) :
    RowReductionSetup F m n :=
  RowReductionSetup.mkRowReductionSetup A X B h.1 h.2.1 h.2.2

/-- The bundled setup built from the standing hypotheses of Remark 14.8.6 recovers the same `A`. -/
@[simp] theorem isRowReductionSetup.toSetup_A {F : Type u} [Field F] {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) F} {X : Matrix (Fin m) (Fin m) F}
    {B : Matrix (Fin m) (Fin n) F} (h : IsRowReductionSetup A X B) :
    (isRowReductionSetup.toSetup h).A = A := sorry

/-- The bundled setup built from the standing hypotheses of Remark 14.8.6 recovers the same `X`. -/
@[simp] theorem isRowReductionSetup.toSetup_X {F : Type u} [Field F] {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) F} {X : Matrix (Fin m) (Fin m) F}
    {B : Matrix (Fin m) (Fin n) F} (h : IsRowReductionSetup A X B) :
    (isRowReductionSetup.toSetup h).X = X := sorry

/-- The bundled setup built from the standing hypotheses of Remark 14.8.6 recovers the same `B`. -/
@[simp] theorem isRowReductionSetup.toSetup_B {F : Type u} [Field F] {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) F} {X : Matrix (Fin m) (Fin m) F}
    {B : Matrix (Fin m) (Fin n) F} (h : IsRowReductionSetup A X B) :
    (isRowReductionSetup.toSetup h).B = B := sorry

end Ch14

end
