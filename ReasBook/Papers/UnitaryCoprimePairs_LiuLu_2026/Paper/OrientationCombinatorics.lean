/-
Authors: Yankun Wang
-/

import UnitaryCoprimePairs_LiuLu_2026.Paper.Variance
import UnitaryCoprimePairs_LiuLu_2026.Paper.LocalProofExtensions
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Tauto

/-! Exact finite orientation splitting for equation (3.8). No asymptotic or
independence hypothesis is used in these combinatorial identities. -/
namespace Paper
namespace OrientationCombinatorics

@[simp] theorem mem_increasingPairs {m : ℕ} (p : Fin m × Fin m) :
    p ∈ increasingPairs m ↔ p.1 < p.2 := by simp [increasingPairs]

@[simp] theorem mem_distinctPairs {m : ℕ} (p : Fin m × Fin m) :
    p ∈ distinctPairs m ↔ p.1 ≠ p.2 := by simp [distinctPairs]

/-- The swap image is exactly the decreasing orientation. -/
theorem mem_swap_image {m : ℕ} (p : Fin m × Fin m) :
    p ∈ (increasingPairs m).image Prod.swap ↔ p.2 < p.1 := by
  constructor
  · intro hp
    rcases Finset.mem_image.mp hp with ⟨q,hq,rfl⟩
    exact (mem_increasingPairs q).mp hq
  · intro hp
    exact Finset.mem_image.mpr ⟨p.swap,(mem_increasingPairs p.swap).mpr hp,by simp⟩

/-- Every distinct pair has exactly one increasing or decreasing orientation. -/
theorem distinctPairs_eq_union_swap_image (m : ℕ) :
    distinctPairs m = increasingPairs m ∪ (increasingPairs m).image Prod.swap := by
  ext p
  rw [Finset.mem_union, mem_distinctPairs, mem_increasingPairs, mem_swap_image]
  exact ne_iff_lt_or_gt

/-- The two orientations do not intersect. -/
theorem increasingPairs_disjoint_swap_image (m : ℕ) :
    Disjoint (increasingPairs m) ((increasingPairs m).image Prod.swap) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  exact lt_asymm ((mem_increasingPairs p).mp hp) ((mem_swap_image p).mp hq)

/-- Split an arbitrary real-valued sum over distinct ordered pairs. -/
theorem sum_distinctPairs_split (m : ℕ) (f : Fin m × Fin m → ℝ) :
    (∑ p ∈ distinctPairs m, f p) =
      (∑ p ∈ increasingPairs m, f p) + ∑ p ∈ increasingPairs m, f p.swap := by
  classical
  rw [distinctPairs_eq_union_swap_image, Finset.sum_union (increasingPairs_disjoint_swap_image m)]
  rw [Finset.sum_image]
  intro a _ b _ h
  exact Prod.swap_injective h

/-- Splitting each of the two dummy edge indices gives all four orientations. -/
theorem double_sum_distinctPairs_split (m : ℕ) (K : (Fin m × Fin m) → (Fin m × Fin m) → ℝ) :
    (∑ p ∈ distinctPairs m, ∑ q ∈ distinctPairs m, K p q) =
      (∑ p ∈ increasingPairs m, ∑ q ∈ increasingPairs m, K p q) +
      (∑ p ∈ increasingPairs m, ∑ q ∈ increasingPairs m, K p q.swap) +
      (∑ p ∈ increasingPairs m, ∑ q ∈ increasingPairs m, K p.swap q) +
      (∑ p ∈ increasingPairs m, ∑ q ∈ increasingPairs m, K p.swap q.swap) := by
  rw [sum_distinctPairs_split]
  simp_rw [sum_distinctPairs_split]
  simp only [Finset.sum_add_distrib]
  ring

/-- Reversing an edge preserves its endpoint set. -/
theorem endpointOverlap_swap_left {m : ℕ} (p q : Fin m × Fin m) :
    endpointOverlap p.swap q ↔ endpointOverlap p q := by
  unfold endpointOverlap
  change (p.2=q.1 ∨ p.2=q.2 ∨ p.1=q.1 ∨ p.1=q.2) ↔ _
  tauto

theorem endpointOverlap_swap_right {m : ℕ} (p q : Fin m × Fin m) :
    endpointOverlap p q.swap ↔ endpointOverlap p q := by
  unfold endpointOverlap
  change (p.1=q.2 ∨ p.1=q.1 ∨ p.2=q.2 ∨ p.2=q.1) ↔ _
  tauto

private theorem endpointOverlap_flip_imp {m : ℕ} (p q : Fin m × Fin m)
    (h : endpointOverlap p q) : endpointOverlap q p := by
  rcases h with h | h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr (Or.inl h.symm))
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr (Or.inr h.symm))

theorem endpointOverlap_comm {m : ℕ} (p q : Fin m × Fin m) :
    endpointOverlap p q ↔ endpointOverlap q p :=
  ⟨endpointOverlap_flip_imp p q,endpointOverlap_flip_imp q p⟩

/-- The joint product moment is symmetric even for the nonsymmetric semi-unitary gcd. -/
theorem pairMoment_comm (kind : PairKind) (l m n : ℕ) (p q : Fin m × Fin m) :
    pairMoment kind l m n p q = pairMoment kind l m n q p := by
  unfold pairMoment
  congr 1
  funext x
  exact mul_comm _ _

noncomputable def overlapKernel (kind : PairKind) (l m n : ℕ)
    (p q : Fin m × Fin m) : ℝ :=
  if endpointOverlap p q then pairMoment kind l m n p q else 0

theorem overlapKernel_comm (kind : PairKind) (l m n : ℕ) (p q : Fin m × Fin m) :
    overlapKernel kind l m n p q = overlapKernel kind l m n q p := by
  by_cases h : endpointOverlap p q
  · have h' : endpointOverlap q p := (endpointOverlap_comm p q).mp h
    simp only [overlapKernel, if_pos h, if_pos h']
    exact pairMoment_comm kind l m n p q
  · have h' : ¬ endpointOverlap q p := fun he => h ((endpointOverlap_comm p q).mpr he)
    simp [overlapKernel,h,h']

/-- Reversing either edge preserves the actual overlap predicate. -/
theorem endpointOverlap_orient {m : ℕ} (r₁ r₂ : Bool) (p q : Fin m × Fin m) :
    endpointOverlap (orient r₁ p) (orient r₂ q) ↔ endpointOverlap p q := by
  cases r₁ <;> cases r₂ <;> dsimp [orient,endpointOverlap] <;> tauto

/-- The parsed orientation convention uses the same endpoint condition for all
four choices; reversing an edge does not change that condition. -/
theorem orientedOverlapSum_eq_kernel (kind : PairKind) (l m n : ℕ) (r₁ r₂ : Bool) :
    orientedOverlapSum kind l m n r₁ r₂ =
      ∑ p ∈ increasingPairs m, ∑ q ∈ increasingPairs m,
        overlapKernel kind l m n (orient r₁ p) (orient r₂ q) := by
  unfold orientedOverlapSum
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : endpointOverlap p q
  · have h' := (endpointOverlap_orient r₁ r₂ p q).mpr h
    simp [overlapKernel,h,h']
  · have h' : ¬ endpointOverlap (orient r₁ p) (orient r₂ q) :=
      fun he => h ((endpointOverlap_orient r₁ r₂ p q).mp he)
    simp [overlapKernel,h,h']

/-- First equality in (3.8). -/
theorem overlappingMoment_eq_four_orientations (kind : PairKind) (l m n : ℕ) :
    overlappingMoment kind l m n =
      orientedOverlapSum kind l m n false false +
      orientedOverlapSum kind l m n false true +
      orientedOverlapSum kind l m n true false +
      orientedOverlapSum kind l m n true true := by
  change (∑ p ∈ distinctPairs m, ∑ q ∈ distinctPairs m, overlapKernel kind l m n p q) = _
  simp_rw [orientedOverlapSum_eq_kernel]
  exact double_sum_distinctPairs_split m (overlapKernel kind l m n)

/-- Interchanging the two dummy edge indices identifies the middle orientations. -/
theorem middle_orientations_eq (kind : PairKind) (l m n : ℕ) :
    orientedOverlapSum kind l m n false true = orientedOverlapSum kind l m n true false := by
  rw [orientedOverlapSum_eq_kernel, orientedOverlapSum_eq_kernel]
  change (∑ p ∈ increasingPairs m, ∑ q ∈ increasingPairs m,
    overlapKernel kind l m n p q.swap) =
    ∑ p ∈ increasingPairs m, ∑ q ∈ increasingPairs m,
      overlapKernel kind l m n p.swap q
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro p _
  exact overlapKernel_comm kind l m n p q.swap

/-- Complete proof of the parsed source Remark2.2.6, equation (3.8). -/
theorem entry23_proof : Paper.entry23 := by
  intro l m n _ _ _ _
  have hfour := overlappingMoment_eq_four_orientations .semi l m n
  refine ⟨hfour,?_⟩
  rw [hfour, ← middle_orientations_eq .semi l m n]
  ring

/-- For increasing edges, sharing both endpoints forces equality of the edges. -/
theorem sharedSize_eq_two_iff_eq {m : ℕ} (p q : Fin m × Fin m)
    (hp : p ∈ increasingPairs m) (hq : q ∈ increasingPairs m) :
    sharedSize p q = 2 ↔ p = q := by
  have hp' := (mem_increasingPairs p).mp hp
  have hq' := (mem_increasingPairs q).mp hq
  constructor
  · intro h
    let P : Finset (Fin m) := {p.1,p.2}
    let Q : Finset (Fin m) := {q.1,q.2}
    have hcP : P.card = 2 := by
      exact Finset.card_pair hp'.ne
    have hcI : (P ∩ Q).card = 2 := h
    have heq : P ∩ Q = P := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have hmem₁ : p.1 ∈ Q := by
      have ht : p.1 ∈ P ∩ Q := by rw [heq]; simp [P]
      exact (Finset.mem_inter.mp ht).2
    have hmem₂ : p.2 ∈ Q := by
      have ht : p.2 ∈ P ∩ Q := by rw [heq]; simp [P]
      exact (Finset.mem_inter.mp ht).2
    have h₁ : p.1=q.1 ∨ p.1=q.2 := by simpa [Q] using hmem₁
    have h₂ : p.2=q.1 ∨ p.2=q.2 := by simpa [Q] using hmem₂
    apply Prod.ext
    · rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;> omega
    · rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;> omega
  · rintro rfl
    unfold sharedSize
    rw [Finset.inter_self]
    exact Finset.card_pair hp'.ne

/-- The repeated edge indicator is idempotent, giving the second clause of24. -/
theorem pairMoment_self_eq_mean (kind : PairKind) (l m n : ℕ) (p : Fin m × Fin m) :
    pairMoment kind l m n p p = pairMean kind l m n p := by
  unfold pairMoment pairMean
  congr 1
  funext x
  simpa [pow_two] using indicator_sq kind l x p.1 p.2

/-- Closed proof of the repeated-edge moment clause; the other two entry24
clauses (combinatorial cardinalities and the analytic asymptotic) are separate. -/
theorem entry24_repeated_pair_clause :
    ∀ l m n : ℕ, 0 < l → 2 ≤ m → 2 ≤ n → l ≤ n →
      ∀ p ∈ increasingPairs m, pairMoment .semi l m n p p = pairMean .semi l m n p := by
  intro l m n _ _ _ _ p _
  exact pairMoment_self_eq_mean .semi l m n p

end OrientationCombinatorics
end Paper
