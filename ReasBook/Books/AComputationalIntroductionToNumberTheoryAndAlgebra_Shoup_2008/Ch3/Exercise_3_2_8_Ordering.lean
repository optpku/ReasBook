/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_6
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_7
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.OfFn
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Ordering a finite family of real functions up to big-O

Primitive owner for an ordering certificate: an enumeration of real functions along which every
adjacent pair satisfies `f =O[atTop] g`, together with the source indication `f =o[atTop] g`,
`f ~[atTop] g`, or `g =O[atTop] f` on each adjacent pair. The sixteen displayed functions of
`Ch3.Exercise_3_2_8` are collected as `sourceFamily`, their growth order as
`sourceExerciseOrder` and `sourceExerciseOrdered`, and the fifteen comparison indications as
`SourceOrderingLabel`.
-/

open Filter Asymptotics

namespace Asymptotics

public section

/-- The comparison indicated for an ordered adjacent pair `f, g` of real functions along
`atTop`: `f =o g`, `f ~ g`, or the reversed bound `g =O f`. -/
inductive Comparison where
  /-- The source indicates `f = o(g)` for the adjacent pair. -/
  | littleO
  /-- The source indicates `f ∼ g` for the adjacent pair. -/
  | equivalent
  /-- The source indicates `g = O(f)` for the adjacent pair. -/
  | bigOOfLeft
  deriving DecidableEq, Repr

/-- Data requested by a functional ordering exercise: a list of real functions, in which every
adjacent pair `f, g` satisfies `f =O[atTop] g`, together with a comparison label for each of the
`list.length - 1` adjacent pairs, the label meaning exactly the indicated asymptotics relation. -/
structure AsymptoticOrderingCertificate where
  /-- The ordered family of real functions. -/
  list : List (ℝ → ℝ)
  /-- The comparison label of each adjacent pair, in order. -/
  labels : List Comparison
  /-- There is exactly one label per adjacent pair. -/
  labels_length : labels.length = list.length.pred
  /-- Each comparison label means exactly the corresponding asymptotics relation at `atTop`:
  `littleO` means `f =o g`, `equivalent` means `f ~ g`, and `bigOOfLeft` means `g =O f`. -/
  label_holds : ∀ n : ℕ, ∀ q : n < list.length, ∀ q' : n + 1 < list.length,
    (labels[n]? = some Comparison.littleO → list[n]'q =o[atTop] list[n + 1]'q') ∧
    (labels[n]? = some Comparison.equivalent → list[n]'q ~[atTop] list[n + 1]'q') ∧
    (labels[n]? = some Comparison.bigOOfLeft → list[n + 1]'q' =O[atTop] list[n]'q)
  /-- Every adjacent pair `f, g` in the ordering satisfies `f =O[atTop] g`. -/
  isChain : list.IsChain (fun f g ↦ f =O[atTop] g)

/-- Length condition of a certificate: a valid adjacent index is also an index of the label
list, since the number of labels is one less than the number of functions. -/
theorem AsymptoticOrderingCertificate.lt_labels_length (c : AsymptoticOrderingCertificate)
    {n : ℕ} (hn : n + 1 < c.list.length) : n < c.labels.length :=
  sorry

/-- Adjacency projection of a certificate: the entry following position `n` of the ordering is
big-O of the entry at `n`. -/
theorem AsymptoticOrderingCertificate.step (c : AsymptoticOrderingCertificate) {n : ℕ}
    (hn : n + 1 < c.list.length) :
    c.list[n]'(by omega) =O[atTop] c.list[n + 1]'(by omega) :=
  c.isChain.getElem n hn

/-- Indication: an adjacent pair labelled `littleO` satisfies `f =o[atTop] g`. -/
theorem AsymptoticOrderingCertificate.littleO_of_label (c : AsymptoticOrderingCertificate)
    {n : ℕ} (hn : n + 1 < c.list.length)
    (h : c.labels[n]? = some Comparison.littleO) :
    c.list[n]'(by omega) =o[atTop] c.list[n + 1]'(by omega) :=
  sorry

/-- Indication: an adjacent pair labelled `equivalent` satisfies `f ~[atTop] g`. -/
theorem AsymptoticOrderingCertificate.equivalent_of_label (c : AsymptoticOrderingCertificate)
    {n : ℕ} (hn : n + 1 < c.list.length)
    (h : c.labels[n]? = some Comparison.equivalent) :
    c.list[n]'(by omega) ~[atTop] c.list[n + 1]'(by omega) :=
  sorry

/-- Indication: an adjacent pair labelled `bigOOfLeft` satisfies the reversed bound
`g =O[atTop] f`. -/
theorem AsymptoticOrderingCertificate.bigOOfLeft_of_label (c : AsymptoticOrderingCertificate)
    {n : ℕ} (hn : n + 1 < c.list.length)
    (h : c.labels[n]? = some Comparison.bigOOfLeft) :
    c.list[n + 1]'(by omega) =O[atTop] c.list[n]'(by omega) :=
  sorry

/-- The sixteen real functions displayed in `Ch3.Exercise_3_2_8`, indexed by `Fin 16` in the
order of the display: `x ^ 3`, `e ^ x * x ^ 2`, `1 / x`, `x ^ 2 * (x + 100) + 1 / x`,
`x + √x`, `log₂ x`, `log₃ x`, `2 * x ^ 2`, `x`, `e ^ (-x)`, `2 * x ^ 2 - 10 * x + 4`,
`e ^ (x + √x)`, `2 ^ x`, `3 ^ x`, `x ^ (-2)`, and `x ^ 2 * (log x) ^ 1000`. -/
noncomputable def sourceFamily : Fin 16 → ℝ → ℝ
  | 0 => fun x ↦ x ^ 3
  | 1 => fun x ↦ Real.exp x * x ^ 2
  | 2 => fun x ↦ 1 / x
  | 3 => fun x ↦ x ^ 2 * (x + 100) + 1 / x
  | 4 => fun x ↦ x + Real.sqrt x
  | 5 => fun x ↦ Real.logb 2 x
  | 6 => fun x ↦ Real.logb 3 x
  | 7 => fun x ↦ 2 * x ^ 2
  | 8 => fun x ↦ x
  | 9 => fun x ↦ Real.exp (-x)
  | 10 => fun x ↦ 2 * x ^ 2 - 10 * x + 4
  | 11 => fun x ↦ Real.exp (x + Real.sqrt x)
  | 12 => fun x ↦ (2 : ℝ) ^ x
  | 13 => fun x ↦ (3 : ℝ) ^ x
  | 14 => fun x ↦ x ^ (-2 : ℤ)
  | 15 => fun x ↦ x ^ 2 * Real.log x ^ 1000
  | _ => fun _ ↦ 0

/-- The growth order derived for `sourceFamily` (indices of the display, starting with the
fastest-decaying function): `e ^ (-x)`, `x ^ (-2)`, `1 / x`, `log₃ x`, `log₂ x`, `√x`,
`x`, `2 * x ^ 2 - 10 * x + 4`, `2 * x ^ 2`, `x ^ 2 * (x + 100) + 1 / x`, `x ^ 3`,
`x ^ 2 * (log x) ^ 1000`, `2 ^ x`, `e ^ x * x ^ 2`, `e ^ (x + √x)`, `3 ^ x`.
Every adjacent pair satisfies `f =O[atTop] g`; the pair `2 * x ^ 2 - 10 * x + 4`,
`2 * x ^ 2` is the only one with `f ~[atTop] g`, and all other pairs with `f =o[atTop] g`. -/
noncomputable def sourceExerciseOrder : Fin 16 ≃ Fin 16 :=
  Equiv.ofBijective ![9, 14, 2, 6, 5, 4, 8, 10, 7, 3, 0, 15, 12, 1, 11, 13]
    (by decide)

/-- The sixteen displayed functions in the growth order `sourceExerciseOrder`, indexed by
`Fin 16` from fastest-decaying to fastest-growing, so that the adjacent pairs are
`sourceExerciseOrdered i.castSucc` and `sourceExerciseOrdered i.succ` for `i : Fin 15`. -/
noncomputable def sourceExerciseOrdered : Fin 16 → ℝ → ℝ :=
  fun i ↦ sourceFamily (sourceExerciseOrder i)

/-- Definition equation: at position `i` the ordered family is the displayed function with
index `sourceExerciseOrder i`. -/
theorem sourceExerciseOrdered_apply_eq (i : Fin 16) :
    sourceExerciseOrdered i = sourceFamily (sourceExerciseOrder i) :=
  sorry

/-- The fifteen comparison indications of `Exercise 3.2.8`: every adjacent pair of
`sourceExerciseOrdered` is labelled `littleO` except the asymptotically equal pair
`2 * x ^ 2 - 10 * x + 4`, `2 * x ^ 2` at position `6`, labelled `equivalent`. -/
def SourceOrderingLabel : Fin 15 → Comparison
  | 0 => Comparison.littleO
  | 1 => Comparison.littleO
  | 2 => Comparison.littleO
  | 3 => Comparison.littleO
  | 4 => Comparison.littleO
  | 5 => Comparison.littleO
  | 6 => Comparison.equivalent
  | 7 => Comparison.littleO
  | 8 => Comparison.littleO
  | 9 => Comparison.littleO
  | 10 => Comparison.littleO
  | 11 => Comparison.littleO
  | 12 => Comparison.littleO
  | 13 => Comparison.littleO
  | _ => Comparison.littleO

end

end Asymptotics
