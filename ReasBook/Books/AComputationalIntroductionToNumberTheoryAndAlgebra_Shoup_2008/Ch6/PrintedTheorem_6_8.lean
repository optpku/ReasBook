/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Example_6_2_4_Subgroups

/-! Shoup, second edition, printed Theorem 6.8 (§6.2, PDF page 151). -/

public section

namespace Ch6

/-- For an abelian group and any integer `m`, the elements annihilated by multiplication by
`m` form an additive subgroup. The witness is the integer-multiplication kernel already used
for `G{m}`. -/
theorem printed_theorem_6_8 {G : Type*} [AddCommGroup G] (m : ℤ) :
    ∃ H : AddSubgroup G, (H : Set G) = {a | m • a = 0} := by
  exact ⟨torsionAdd m, torsionAdd_coe m⟩

end Ch6
