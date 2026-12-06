/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Theorem_8_3_6_Blocks
public import Mathlib.Probability.Independence.Basic

@[expose] public section
open MeasureTheory ProbabilityTheory
universe u v
namespace ProbabilityTheory

/-- Printed Theorem8.9. Mutual independence is equivalent to independence within
both blocks and independence of the two block tuples. -/
theorem theorem_8_3_6 {Ω : Type u} [MeasurableSpace Ω] {m n : ℕ}
    (hm : 0 < m) (hmn : m < n) {S : Fin n → Type v}
    [∀ i, MeasurableSpace (S i)] {X : ∀ i, Ω → S i}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hX : ∀ i, AEMeasurable (X i) μ) :
    iIndepFun X μ ↔
      iIndepFun (firstBlock X (Nat.le_of_lt hmn)) μ ∧
      iIndepFun (secondBlock X (Nat.le_of_lt hmn)) μ ∧
      IndepFun (rvFamily (firstBlock X (Nat.le_of_lt hmn)))
        (rvFamily (secondBlock X (Nat.le_of_lt hmn))) μ := by
  let le := Nat.le_of_lt hmn
  let e : Fin m ⊕ Fin (n - m) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le le))
  let Y (j : Fin m ⊕ Fin (n - m)) := X (e j)
  let A := fun ω i => Y (.inl i) ω
  let B := fun ω i => Y (.inr i) ω
  let G := fun ω i => Y i ω
  let P := fun i => μ.map (Y i)
  let E := MeasurableEquiv.sumPiEquivProdPi (fun j => S (e j))
  have aY (i) : AEMeasurable (Y i) μ := hX (e i)
  have aA : AEMeasurable A μ := aemeasurable_pi_lambda _ (fun i => aY (.inl i))
  have aB : AEMeasurable B μ := aemeasurable_pi_lambda _ (fun i => aY (.inr i))
  have aG : AEMeasurable G μ := aemeasurable_pi_lambda _ aY
  have maps :
      (μ.map G).map E = μ.map (fun ω => (A ω, B ω)) := by
    rw [AEMeasurable.map_map_of_aemeasurable E.measurable.aemeasurable aG]
    rfl
  have splitMaps :
      (Measure.pi P).map E =
        (Measure.pi fun i => P (.inl i)).prod (Measure.pi fun j => P (.inr j)) :=
    (measurePreserving_sumPiEquivProdPi P).map_eq
  change iIndepFun X μ ↔ iIndepFun (fun i => Y (.inl i)) μ ∧
    iIndepFun (fun i => Y (.inr i)) μ ∧ IndepFun A B μ
  constructor
  · intro h
    have indY : iIndepFun Y μ := h.precomp e.injective
    have indA := indY.precomp Sum.inl_injective
    have indB := indY.precomp Sum.inr_injective
    refine ⟨indA, indB, (indepFun_iff_map_prod_eq_prod_map_map aA aB).2 ?_⟩
    rw [← maps, indY.map_fun_eq_pi_map aY, splitMaps,
      indA.map_fun_eq_pi_map (fun i => aY (.inl i)),
      indB.map_fun_eq_pi_map (fun i => aY (.inr i))]
  · rintro ⟨indA, indB, indAB⟩
    have joined : (μ.map G).map E = (Measure.pi P).map E := by
      rw [maps, splitMaps, indAB.map_prod_eq_prod_map_map aA aB,
        indA.map_fun_eq_pi_map (fun i => aY (.inl i)),
        indB.map_fun_eq_pi_map (fun i => aY (.inr i))]
    apply iIndepFun.of_precomp e.surjective
    exact (iIndepFun_iff_map_fun_eq_pi_map aY).2 (E.measurableEmbedding.map_injective joined)

end ProbabilityTheory
