/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Remark_4_6_2

/-! # Actual extended Euclidean table and finite threshold rows. -/

public section

namespace RationalReconstruction

abbrev IsEeaTable {n b : ℕ} (S : ReconstructionState n b) : Prop :=
  S.IsSourceTrace

def IsEeaIndex {n b : ℕ} (S : ReconstructionState n b) (j : ℕ) : Prop :=
  1 ≤ j ∧ j ≤ ANTLocal.Euclid.divisions n b + 1 ∧ S.r j < S.r (j - 1)

structure IsEeaThreshold {n b : ℕ} (S : ReconstructionState n b) (rStar : ℤ) (j : ℕ) : Prop where
  index : IsEeaIndex S j
  pos : 0 ≤ S.r j
  le : S.r j ≤ rStar
  minimal : ∀ m, m < j → rStar < S.r m
  rStar_pos : 0 ≤ rStar
  rStar_lt : rStar < (n : ℤ)

theorem isEeaThreshold_iff {n b : ℕ} (S : ReconstructionState n b) (rStar : ℤ) (j : ℕ) :
    IsEeaThreshold S rStar j ↔
      (IsEeaIndex S j ∧ 0 ≤ S.r j ∧ S.r j ≤ rStar ∧ (∀ m, m < j → rStar < S.r m) ∧
        0 ≤ rStar ∧ rStar < (n : ℤ)) :=
  sorry

theorem isEeaThreshold_index {n b : ℕ} (S : ReconstructionState n b) {rStar : ℤ} {j : ℕ}
    (hj : IsEeaThreshold S rStar j) : IsEeaIndex S j := hj.index

theorem isEeaThreshold_pos {n b : ℕ} (S : ReconstructionState n b) {rStar : ℤ} {j : ℕ}
    (hj : IsEeaThreshold S rStar j) : 0 ≤ S.r j := hj.pos

theorem isEeaThreshold_le {n b : ℕ} (S : ReconstructionState n b) {rStar : ℤ} {j : ℕ}
    (hj : IsEeaThreshold S rStar j) : S.r j ≤ rStar := hj.le

theorem isEeaThreshold_minimal {n b : ℕ} (S : ReconstructionState n b) {rStar : ℤ} {j m : ℕ}
    (hj : IsEeaThreshold S rStar j) (hm : m < j) : rStar < S.r m := hj.minimal m hm

theorem isEeaThreshold_rStar_pos {n b : ℕ} (S : ReconstructionState n b) {rStar : ℤ} {j : ℕ}
    (hj : IsEeaThreshold S rStar j) : 0 ≤ rStar := hj.rStar_pos

theorem isEeaThreshold_rStar_lt {n b : ℕ} (S : ReconstructionState n b) {rStar : ℤ} {j : ℕ}
    (hj : IsEeaThreshold S rStar j) : rStar < (n : ℤ) := hj.rStar_lt

theorem isEeaTable_iff {n b : ℕ} (S : ReconstructionState n b) :
    IsEeaTable S ↔
      ∀ i, S.r i = (ANTLocal.Euclid.r n b i : ℤ) ∧
        S.s i = ANTLocal.Euclid.s n b i ∧ S.t i = ANTLocal.Euclid.t n b i :=
  sorry

theorem IsEeaTable.r_zero_eq {n b : ℕ} (S : ReconstructionState n b) (hS : IsEeaTable S) :
    S.r 0 = (n : ℤ) :=
  sorry

theorem IsEeaTable.r_one_eq {n b : ℕ} (S : ReconstructionState n b) (hS : IsEeaTable S) :
    S.r 1 = (b : ℤ) :=
  sorry

theorem IsEeaTable.r_succ_eq {n b : ℕ} (S : ReconstructionState n b) (hS : IsEeaTable S)
    (i : ℕ) (hi : i < ANTLocal.Euclid.divisions n b) :
    S.r (i + 2) = S.r i % S.r (i + 1) :=
  sorry

end RationalReconstruction

end
