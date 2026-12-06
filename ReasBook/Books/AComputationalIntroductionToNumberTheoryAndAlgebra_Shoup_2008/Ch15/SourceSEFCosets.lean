/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRejectionModels
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomIntRAM
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace AntStatements.Ch15
attribute [local instance] Classical.propDecidable

/-- Genuine product of finitely many explicitly supplied PMF laws. -/
def sourceSEFProductLaw {S : Type*} (N : ℕ) (p : Fin N → PMF S) : PMF (Fin N → S) :=
  ⟨fun f => ∏ i, p i (f i), by exact (by
    apply ENNReal.summable.hasSum_iff.mpr
    induction N with
    | zero =>
      letI : Unique (Fin 0 → S) := ⟨⟨fun i => Fin.elim0 i⟩, fun f =>
        funext fun i => Fin.elim0 i⟩
      simp [Fin.prod_univ_zero]
    | succ n ih =>
      let equiv : S × (Fin n → S) ≃ (Fin (n+1) → S) :=
        { toFun := fun x => Fin.cons x.1 x.2
          invFun := fun f => (f 0, fun j => f j.succ)
          left_inv := by
            intro x
            simp
          right_inv := by
            intro f
            funext j
            exact Fin.cases (by simp) (fun i => by simp) j }
      rw [← equiv.tsum_eq, ENNReal.tsum_prod']
      simp only [equiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
        ENNReal.tsum_mul_left, ih (fun i => p i.succ), mul_one, PMF.tsum_coe])⟩

def sourceSquareCoset {G : Type*} [CommGroup G] [Fintype G] (δ : G) : Finset G :=
  Finset.univ.image (fun α : G => α^2 * δ)

def sourceSquareCosetCount (G : Type*) [CommGroup G] [Fintype G] : ℕ :=
  (Finset.univ.image (sourceSquareCoset (G := G))).card

def sourceSEFFraction {G : Type*} [Fintype G] (A : Finset G) : ℝ :=
  (A.card : ℝ) / Fintype.card G

def sourceSEFShiftFraction {G : Type*} [CommGroup G] [Fintype G]
    (A : Finset G) (δ : G) : ℝ :=
  ((Finset.univ.filter (fun α => α^2 * δ ∈ A)).card : ℝ) / Fintype.card G

/-- Both alpha and delta are drawn afresh at every trial of the first relation. -/
def sourceSEFFirstRelation {G : Type*} [CommGroup G] [Fintype G]
    [MeasurableSpace G] [MeasurableSingletonClass G]
    (A : Finset G) (hA : A.Nonempty) : PMF (G × G) :=
  AntStatements.Ch9.sourceAcceptedLaw (PMF.uniformOfFintype (G × G))
    {o | o.1^2 * o.2 ∈ A} (by exact (by
    obtain ⟨a, ha⟩ := hA
    let flat : PMF (G × G) := PMF.uniformOfFintype _
    have hx : ({(1, a)} : Set (G × G)) ⊆ {o | o.1^2 * o.2 ∈ A} := by
      rintro z hz
      rcases Set.mem_singleton_iff.mp hz with rfl
      simpa using ha
    apply lt_of_lt_of_le _ (measure_mono hx)
    rw [flat.toMeasure_apply_singleton _ (measurableSet_singleton _), PMF.uniformOfFintype_apply]
    exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)))

/-- Delta is drawn from its actual first-acceptance biased law. -/
def sourceSEFDeltaLaw {G : Type*} [CommGroup G] [Fintype G]
    [MeasurableSpace G] [MeasurableSingletonClass G]
    (A : Finset G) (hA : A.Nonempty) : PMF G := (sourceSEFFirstRelation A hA).map Prod.snd

abbrev SourceSEFPositiveShift {G : Type*} [CommGroup G] [Fintype G] (A : Finset G) :=
  {δ : G // 0 < sourceSEFShiftFraction A δ}

/-- The biased delta law gives mass zero to empty smooth cosets. -/
def sourceSEFPositiveDeltaLaw {G : Type*} [CommGroup G] [Fintype G]
    [MeasurableSpace G] [MeasurableSingletonClass G]
    (A : Finset G) (hA : A.Nonempty) : PMF (SourceSEFPositiveShift A) :=
  ⟨fun δ => sourceSEFDeltaLaw A hA δ.val, by exact (by
    apply ENNReal.summable.hasSum_iff.mpr
    change (∑' δ : ↑{δ : G | 0 < sourceSEFShiftFraction A δ},
        (sourceSEFDeltaLaw A hA) δ.val) = 1
    rw [tsum_subtype]
    have hzero (δ : G) (hδ : ¬ 0 < sourceSEFShiftFraction A δ) :
        sourceSEFDeltaLaw A hA δ = 0 := by
      unfold sourceSEFDeltaLaw
      rw [PMF.map_apply]
      apply ENNReal.tsum_eq_zero.mpr
      intro x
      by_cases hx : δ = x.2
      · have hnot : x.1^2 * x.2 ∉ A := by
          intro h
          apply hδ
          unfold sourceSEFShiftFraction
          apply div_pos
          · exact_mod_cast Finset.card_pos.mpr ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.symm ▸ h⟩⟩
          · exact_mod_cast Fintype.card_pos
        rw [if_pos hx]
        unfold sourceSEFFirstRelation AntStatements.Ch9.sourceAcceptedLaw
        simp only [DFunLike.coe, PMF.instFunLike, Set.mem_setOf_eq]
        split
        · rename_i h
          exact (hnot h).elim
        · rfl
      · simp [hx]
    have hfun : {δ : G | 0 < sourceSEFShiftFraction A δ}.indicator (sourceSEFDeltaLaw A hA) =
        sourceSEFDeltaLaw A hA := by
      funext δ
      by_cases hδ : 0 < sourceSEFShiftFraction A δ
      · exact Set.indicator_of_mem (show δ ∈ {δ : G | 0 < sourceSEFShiftFraction A δ}
          from hδ) _
      · rw [Set.indicator_of_notMem (show δ ∉ {δ : G | 0 < sourceSEFShiftFraction A δ}
          from hδ), hzero δ hδ]
    rw [hfun, PMF.tsum_coe])⟩

/-- Once delta is fixed, each subsequent alpha is uniform conditioned on this precise coset's acceptance event. -/
def sourceSEFConditionalAlpha {G : Type*} [CommGroup G] [Fintype G]
    [MeasurableSpace G] [MeasurableSingletonClass G]
    (A : Finset G) (δ : SourceSEFPositiveShift A) : PMF G :=
  AntStatements.Ch9.sourceAcceptedLaw (PMF.uniformOfFintype G)
    {α | α^2 * δ.val ∈ A} (by exact (by
    have hcard : 0 < (Finset.univ.filter (fun α : G => α^2 * δ.val ∈ A)).card := by
      by_contra! h
      have hz : (Finset.univ.filter (fun α : G => α^2 * δ.val ∈ A)).card = 0 :=
        Nat.eq_zero_of_le_zero h
      have hd := δ.property
      unfold sourceSEFShiftFraction at hd
      rw [hz, Nat.cast_zero, zero_div] at hd
      exact (lt_irrefl _ hd).elim
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hcard
    let flat : PMF G := PMF.uniformOfFintype _
    have hx : ({a} : Set G) ⊆ {α | α^2 * δ.val ∈ A} := by
      rintro z hz
      rcases Set.mem_singleton_iff.mp hz with rfl
      exact (Finset.mem_filter.mp ha).2
    apply lt_of_lt_of_le _ (measure_mono hx)
    rw [flat.toMeasure_apply_singleton _ (measurableSet_singleton _), PMF.uniformOfFintype_apply]
    exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)))

/-- The source law retains delta, all accepted roots and every failed-trial count.
Index0 is the first relation: it is geometric with success sigma. Later counts use the
fixed delta's success rate; roots and counts are independent conditional on delta. -/
def sourceSEFRelationsLaw {G : Type*} [CommGroup G] [Fintype G]
    [MeasurableSpace G] [MeasurableSingletonClass G]
    (N : ℕ) (A : Finset G) (hA : A.Nonempty) :
    PMF (SourceSEFPositiveShift A × (Fin N → G) × (Fin N → ℕ)) :=
  (sourceSEFPositiveDeltaLaw A hA).bind fun δ =>
    (sourceSEFProductLaw N (fun _ => sourceSEFConditionalAlpha A δ)).bind fun alphas =>
      (sourceSEFProductLaw N (fun i => AntStatements.Ch9.sourceGeometric
        (if i.val = 0 then sourceSEFFraction A else sourceSEFShiftFraction A δ.val)
        (by exact (by
          split
          · unfold sourceSEFFraction
            exact div_pos (by exact_mod_cast Finset.card_pos.mpr hA)
              (by exact_mod_cast Fintype.card_pos)
          · exact δ.property)) (by exact (by
          split
          · unfold sourceSEFFraction
            exact div_le_one_of_le₀
              (by exact_mod_cast Finset.card_le_univ A) (by positivity)
          · unfold sourceSEFShiftFraction
            exact div_le_one_of_le₀
              (by exact_mod_cast Finset.card_le_univ _) (by positivity))))).map (fun failures => (δ,alphas,failures))

instance sourceSEFRelationsSingleton {G : Type*} [CommGroup G] [Fintype G]
    [MeasurableSpace G] [MeasurableSingletonClass G] (N : ℕ) (A : Finset G) :
    MeasurableSingletonClass (SourceSEFPositiveShift A × (Fin N → G) × (Fin N → ℕ)) := by exact inferInstance

/-- Smoothness is defined on positive integers by their genuine prime factors. -/
def sourceSEFSmooth (y a : ℕ) : Prop := 0 < a ∧ ∀ p ∈ a.primeFactors, p ≤ y

def sourceSEFSmoothCount (y x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter (sourceSEFSmooth y)).card

def sourceSEFSmoothUnits (n y : ℕ) [NeZero n] : Finset (ZMod n)ˣ :=
  Finset.univ.filter (fun a => sourceSEFSmooth y (a : ZMod n).val)

/-- The actual square-source probability is deliberately separate from interval smoothness. -/
def sourceSEFSquareSmoothProbability (n y : ℕ) [NeZero n] : ℝ :=
  ((PMF.uniformOfFintype ((ZMod n)ˣ)).map (fun a => a^2)).toMeasure.real
    (↑(sourceSEFSmoothUnits n y) : Set (ZMod n)ˣ)

/-- The source preprocessing assumptions are explicit and mathematical. -/
def SourceSEFValid (n y : ℕ) : Prop :=
  1 < n ∧ Odd n ∧ ¬ n.Prime ∧
    (¬ ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ n = a^b) ∧ 2 ≤ y ∧
    ∀ p : ℕ, p.Prime → p ≤ y → ¬ p ∣ n

def sourceSEFFactorBase (y : ℕ) : Finset ℕ := (Finset.range (y+1)).filter Nat.Prime

def sourceSEFRootSet (n : ℕ) [NeZero n] : Finset (ZMod n)ˣ :=
  Finset.univ.filter (fun γ => γ^2 = 1)

end AntStatements.Ch15
