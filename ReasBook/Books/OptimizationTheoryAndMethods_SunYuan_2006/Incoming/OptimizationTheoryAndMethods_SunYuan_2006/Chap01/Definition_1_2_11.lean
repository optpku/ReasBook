/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.LinearAlgebra.Matrix.Reducibility

namespace Matrix

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Definition_1_2_11.lean
Subset reducibility uses an unrestricted zero-entry condition, distinct from
`Matrix.IsIrreducible` for nonnegative matrices. Specializing to
`Matrix (Fin n) (Fin n) ℝ` recovers the textbook definition. -/
#check (@_root_.Matrix.IsSubsetReducible :
  ∀ {ι : Type _} [Fintype ι] {R : Type _} [Zero R], Matrix ι ι R → Prop)

#check (@_root_.Matrix.instDecidableIsSubsetReducible :
  ∀ {ι : Type _} [Fintype ι] {R : Type _} [Zero R] (A : Matrix ι ι R),
    Decidable A.IsSubsetReducible)

#check (@_root_.Matrix.IsSubsetIrreducible :
  ∀ {ι : Type _} [Fintype ι] {R : Type _} [Zero R], Matrix ι ι R → Prop)

#check (@_root_.Matrix.isSubsetReducible_iff :
  ∀ {ι : Type _} [Fintype ι] {R : Type _} [Zero R] (A : Matrix ι ι R),
    A.IsSubsetReducible ↔
      ∃ J : Finset ι,
        J.Nonempty ∧ J.card < Fintype.card ι ∧
          ∀ ⦃k j : ι⦄, k ∈ J → j ∉ J → A k j = 0)

#check (@_root_.Matrix.isSubsetReducible_iff_exists_blockTriangularForm :
  ∀ {ι : Type _} [Fintype ι] [DecidableEq ι] {R : Type _} [Zero R] (A : Matrix ι ι R),
    A.IsSubsetReducible ↔
      ∃ J : Finset ι,
        J.Nonempty ∧ J.card < Fintype.card ι ∧
          let e := (Equiv.sumCompl fun i ↦ i ∉ J).symm
          (reindex e e A).BlockTriangular (Sum.elim (fun _ ↦ (0 : Fin 2)) fun _ ↦ 1))

#check (@_root_.Matrix.isSubsetIrreducible_iff_not_isSubsetReducible :
  ∀ {ι : Type _} [Fintype ι] {R : Type _} [Zero R] (A : Matrix ι ι R),
    A.IsSubsetIrreducible ↔ ¬ A.IsSubsetReducible)

end Matrix
