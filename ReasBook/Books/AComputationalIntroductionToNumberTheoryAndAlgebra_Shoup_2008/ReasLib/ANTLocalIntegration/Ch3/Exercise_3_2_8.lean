/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_2_8_Ordering

/-!
# Exercise 3.2.8 (textbook Exercise 3.8, p. 52)

Order the sixteen displayed functions by growth at positive infinity, and give the
requested comparison for every adjacent pair. The displayed family `sourceFamily`
is reused, but the answer below corrects the old auxiliary ordering: logarithmic
factors grow more slowly than every positive power of x, the two logarithms have
different constant factors, and x + √x is asymptotic to x.
- Uses only the original exercise's real-variable asymptotics at `atTop`.
- Indices in `correctedSourceExerciseOrder` refer to the original display.
- `bigOOfLeft` is used for log₃ x versus log₂ x, which are Θ but not equivalent.
-/

open Filter Asymptotics

namespace Asymptotics

public section

/-- All sixteen displayed functions, in increasing asymptotic growth order. -/
noncomputable def correctedSourceExerciseOrder : Fin 16 ≃ Fin 16 :=
  Equiv.ofBijective ![9, 14, 2, 6, 5, 8, 4, 10, 7, 15, 0, 3, 12, 1, 11, 13]
    (by decide)

/-- The permutation above applied to the original displayed family. -/
noncomputable def correctedSourceExerciseOrdered : Fin 16 → ℝ → ℝ :=
  fun i ↦ sourceFamily (correctedSourceExerciseOrder i)

/-- Adjacent comparisons: mutual big-O for the two logarithm bases, equivalence
for x and x + √x, the two quadratic polynomials, and the two cubic expressions;
little-o for every other adjacent pair. -/
def CorrectedSourceOrderingLabel (i : Fin 15) : Comparison :=
  if i = 3 then .bigOOfLeft
  else if i = 5 ∨ i = 7 ∨ i = 10 then .equivalent
  else .littleO

/-- Every adjacent pair in the answer satisfies the requested forward big-O. -/
theorem sourceExercise_adjacent_bigO (i : Fin 15) :
    correctedSourceExerciseOrdered i.castSucc =O[atTop]
      correctedSourceExerciseOrdered i.succ := by
  sorry

/-- The indicated strict-growth comparisons. -/
theorem sourceExercise_littleO (i : Fin 15)
    (h : CorrectedSourceOrderingLabel i = Comparison.littleO) :
    correctedSourceExerciseOrdered i.castSucc =o[atTop]
      correctedSourceExerciseOrdered i.succ := by
  sorry

/-- The indicated comparisons with ratio tending to one. -/
theorem sourceExercise_equivalent (i : Fin 15)
    (h : CorrectedSourceOrderingLabel i = Comparison.equivalent) :
    correctedSourceExerciseOrdered i.castSucc ~[atTop]
      correctedSourceExerciseOrdered i.succ := by
  sorry

/-- The indicated reversed big-O for the two constant multiples of log x. -/
theorem sourceExercise_bigO_of_left (i : Fin 15)
    (h : CorrectedSourceOrderingLabel i = Comparison.bigOOfLeft) :
    correctedSourceExerciseOrdered i.succ =O[atTop]
      correctedSourceExerciseOrdered i.castSucc := by
  sorry

/-- The two logarithms are not equivalent: their ratio is log 2 / log 3. -/
theorem sourceExercise_log_bases_not_equivalent :
    ¬ (sourceFamily 6 ~[atTop] sourceFamily 5) := by
  sorry

/-- The certificate lists every displayed function exactly once, and includes
all fifteen comparison indications and their mathematical meanings. -/
@[expose] noncomputable def sourceOrderingCertificate : AsymptoticOrderingCertificate where
  list := List.ofFn correctedSourceExerciseOrdered
  labels := List.ofFn CorrectedSourceOrderingLabel
  labels_length := by simp
  label_holds := by sorry
  isChain := by sorry

/-- The certificate contains exactly the corrected permutation of the source. -/
theorem sourceOrderingCertificate_list_eq :
    sourceOrderingCertificate.list = List.ofFn correctedSourceExerciseOrdered := rfl

/-- The certificate's comparison indications are the corrected answer data. -/
theorem sourceOrderingCertificate_labels_eq :
    sourceOrderingCertificate.labels = List.ofFn CorrectedSourceOrderingLabel := rfl

end

end Asymptotics
