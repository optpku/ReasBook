/-
Authors: Xuanzhi Ren, Yankun Wang
Released under Apache 2.0 license as described in the file LICENSE.
Local adaptation: Yankun Wang. The original sources are identified below.
-/

/-
Finite specialization of the disjoint-block independence pattern in
optpku/ReasBook ProbabilityTheory_Klenke_2020/Theorem_2_26,
commit 1a81b805876f7bae22add562878ca0d38ea47902 (Xuanzhi Ren, Apache 2.0).
The actual proof uses Mathlib's finite-block owner on this paper's sample law.
-/
import UnitaryCoprimePairs_LiuLu_2026.Paper.SharedResourceBridges

open MeasureTheory ProbabilityTheory
namespace Paper

abbrev PairIndex (m : ℕ) := {p : Fin m × Fin m // p.1 ≠ p.2}

def edgeNeighborhood {m : ℕ} (p : PairIndex m) : Finset (PairIndex m) :=
  Finset.univ.filter (fun q ↦ endpointOverlap p.val q.val)

def restCoordinates {m : ℕ} (p : PairIndex m) : Finset (Fin m) :=
  ({p.val.1,p.val.2} : Finset (Fin m))ᶜ

private theorem outside_no_overlap {m : ℕ} (p : PairIndex m)
    (q : {q : PairIndex m // q ∉ edgeNeighborhood p}) : ¬ endpointOverlap p.val q.val.val := by
  simpa [edgeNeighborhood] using q.property

private theorem outside_first_mem {m : ℕ} (p : PairIndex m)
    (q : {q : PairIndex m // q ∉ edgeNeighborhood p}) : q.val.val.1 ∈ restCoordinates p := by
  rw [restCoordinates,Finset.mem_compl]
  simp only [Finset.mem_insert,Finset.mem_singleton]
  intro h
  rcases h with h | h
  · exact outside_no_overlap p q (Or.inl h.symm)
  · exact outside_no_overlap p q (Or.inr (Or.inr (Or.inl h.symm)))

private theorem outside_second_mem {m : ℕ} (p : PairIndex m)
    (q : {q : PairIndex m // q ∉ edgeNeighborhood p}) : q.val.val.2 ∈ restCoordinates p := by
  rw [restCoordinates,Finset.mem_compl]
  simp only [Finset.mem_insert,Finset.mem_singleton]
  intro h
  rcases h with h | h
  · exact outside_no_overlap p q (Or.inr (Or.inl h.symm))
  · exact outside_no_overlap p q (Or.inr (Or.inr (Or.inr h.symm)))

theorem edge_mem_own_neighborhood {m : ℕ} (p : PairIndex m) : p ∈ edgeNeighborhood p := by
  simp [edgeNeighborhood,endpointOverlap]

/-- Independence from the entire vector outside the neighborhood. This is
strictly the joint condition required by Stein, not just pairwise independence. -/
theorem indicator_independent_of_outside (kind : PairKind) (l m n : ℕ) (hn : 0 < n)
    (p : PairIndex m) :
    IndepFun (fun x : Sample m n ↦ indicator kind l x p.val.1 p.val.2)
      (fun x : Sample m n ↦ fun q : {q : PairIndex m // q ∉ edgeNeighborhood p} ↦
        indicator kind l x q.val.val.1 q.val.val.2)
      (sampleLaw m n hn : Measure (Sample m n)) := by
  classical
  let S : Finset (Fin m) := {p.val.1,p.val.2}
  let T : Finset (Fin m) := restCoordinates p
  have hST : Disjoint S T := by simp [S,T,restCoordinates]
  have hind := (iIndepFun_sample_values m n hn).indepFun_finset S T hST
    (fun i ↦ measurable_of_finite (fun x : Sample m n ↦ value x i))
  let g : (S → ℕ) → ℝ := fun z ↦
    if pairGCD kind (z ⟨p.val.1,by simp [S]⟩) (z ⟨p.val.2,by simp [S]⟩) = l then 1 else 0
  let h : (T → ℕ) → ({q : PairIndex m // q ∉ edgeNeighborhood p} → ℝ) := fun z q ↦
    if pairGCD kind (z ⟨q.val.val.1,outside_first_mem p q⟩)
      (z ⟨q.val.val.2,outside_second_mem p q⟩) = l then 1 else 0
  have hg : Measurable g := measurable_of_countable g
  have hh : Measurable h := measurable_of_countable h
  simpa [Function.comp_def,g,h,indicator] using hind.comp hg hh

/-- Centering every indicator preserves the required joint outside independence. -/
theorem centered_indicator_independent_of_outside (kind : PairKind) (l m n : ℕ)
    (hn : 0 < n) (p : PairIndex m) :
    IndepFun
      (fun x : Sample m n ↦ indicator kind l x p.val.1 p.val.2 - pairMean kind l m n p.val)
      (fun x : Sample m n ↦ fun q : {q : PairIndex m // q ∉ edgeNeighborhood p} ↦
        indicator kind l x q.val.val.1 q.val.val.2 - pairMean kind l m n q.val.val)
      (sampleLaw m n hn : Measure (Sample m n)) := by
  have hind := indicator_independent_of_outside kind l m n hn p
  have hg : Measurable (fun z : ℝ ↦ z - pairMean kind l m n p.val) :=
    measurable_id.sub measurable_const
  have hh : Measurable (fun z : {q : PairIndex m // q ∉ edgeNeighborhood p} → ℝ ↦
    fun q ↦ z q - pairMean kind l m n q.val.val) :=
      measurable_pi_lambda _ (fun q ↦ (measurable_pi_apply q).sub measurable_const)
  exact hind.comp hg hh

end Paper
