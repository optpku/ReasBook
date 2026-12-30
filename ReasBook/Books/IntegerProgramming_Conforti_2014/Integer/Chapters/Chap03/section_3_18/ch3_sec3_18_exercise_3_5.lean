/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_4_1.ch3_sec3_4_1_definition_3_4_1_extra_1

namespace Exercise35

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Page 104 defines a basis by inclusion maximality inside the space L.
Maximality, rather than spanning as an extra hypothesis, determines its size. -/
theorem maximal_cardinality (K : Type*) [Field K] [Module K V] {L B : Set V}
    (h : Maximal (fun S : Set V => S ⊆ L ∧ LinearIndepOn K id S) B) :
    Cardinal.mk B = Module.rank K (Submodule.span K L) := by
  have hspan : Submodule.span K L = Submodule.span K B := by
    apply span_eq_span_of_maximal_linearly_independent_subset h.1.1 h.1.2
    intro x hx hxB hi
    have hsub : insert x B ⊆ B :=
      h.2 ⟨Set.insert_subset hx h.1.1,hi⟩ (Set.subset_insert x B)
    exact hxB (hsub (Set.mem_insert _ _))
  rw [hspan,rank_span_set h.1.2]

/-- Exercise 3.5. No finite-dimensionality or nonzero-space condition is needed. -/
theorem bases_equinumerous {L B C : Set V}
    (hB : Maximal (fun S : Set V => S ⊆ L ∧ LinearIndepOn K id S) B)
    (hC : Maximal (fun S : Set V => S ⊆ L ∧ LinearIndepOn K id S) C) :
    Cardinal.mk B = Cardinal.mk C :=
  (maximal_cardinality K hB).trans (maximal_cardinality K hC).symm

/-- For indexed bases this gives a bijection even across different universes. -/
theorem index_equivalence {ι κ : Type*} (b : Module.Basis ι K V) (c : Module.Basis κ K V) :
    Nonempty (ι ≃ κ) :=
  Cardinal.lift_mk_eq'.mp (mk_eq_mk_of_basis b c)

end Exercise35
