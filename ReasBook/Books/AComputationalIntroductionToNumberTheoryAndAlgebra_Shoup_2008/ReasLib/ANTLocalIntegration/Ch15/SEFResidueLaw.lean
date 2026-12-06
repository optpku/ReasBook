/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.SourceSEFAlgebra
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

/-! Instead of computing a GCD before every relation attempt, draw raw
residues. Under the stated preprocessing condition a smooth positive
representative automatically certifies that both sampled residues are
units. This preserves the success-conditioned pair law, including the
first shift's non-uniform selection, and the conditioned root law at a
fixed successful shift. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace ANTLocal.Ch15.SEFResidues
open AntStatements.Ch15 AntStatements.Ch9
attribute [local instance] Classical.propDecidable

theorem smooth_isUnit {n y : ℕ} [NeZero n] (hv : SourceSEFValid n y)
    {x : ZMod n} (smooth : sourceSEFSmooth y x.val) : IsUnit x := by
  rw [← ZMod.natCast_zmod_val x,ZMod.isUnit_iff_coprime]
  by_contra h
  obtain ⟨p,prime,div,other⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  exact hv.2.2.2.2.2 p prime (smooth.2 p (Nat.mem_primeFactors.mpr ⟨prime,div,smooth.1.ne'⟩)) other

theorem accepted_units {n y : ℕ} [NeZero n] (hv : SourceSEFValid n y) (a d : ZMod n)
    (good : sourceSEFSmooth y (a^2*d).val) : IsUnit a ∧ IsUnit d := by
  obtain ⟨aa,dd⟩ := (Commute.all (a^2) d).isUnit_mul_iff.mp (smooth_isUnit hv good)
  exact ⟨(isUnit_pow_iff (by decide : 2 ≠ 0)).mp aa,dd⟩

def RawPairs (n y : ℕ) [NeZero n] : Set (ZMod n × ZMod n) :=
  {p | sourceSEFSmooth y (p.1^2*p.2).val}
def UnitPairs (n y : ℕ) [NeZero n] : Set ((ZMod n)ˣ × (ZMod n)ˣ) :=
  {p | p.1^2*p.2∈sourceSEFSmoothUnits n y}
def RawAt (n y : ℕ) [NeZero n] (d : (ZMod n)ˣ) : Set (ZMod n) :=
  {a | sourceSEFSmooth y (a^2*d.val).val}
def UnitAt (n y : ℕ) [NeZero n] (d : (ZMod n)ˣ) : Set (ZMod n)ˣ :=
  {a | a^2*d∈sourceSEFSmoothUnits n y}

theorem accept_iff {n y : ℕ} [NeZero n] (a d : (ZMod n)ˣ) :
    sourceSEFSmooth y (a.val^2*d.val).val ↔ a^2*d∈sourceSEFSmoothUnits n y := by
  simp [sourceSEFSmoothUnits]

def firstEquiv {n y : ℕ} [NeZero n] (hv : SourceSEFValid n y) : RawPairs n y ≃ UnitPairs n y where
  toFun x :=
    let z := accepted_units hv x.val.1 x.val.2 x.property
    ⟨(z.1.unit,z.2.unit),(accept_iff ..).mp (by simpa only [z.1.unit_spec,z.2.unit_spec] using (show sourceSEFSmooth y _ from x.property))⟩
  invFun x := ⟨(x.val.1.val,x.val.2.val),(accept_iff ..).mpr x.property⟩
  left_inv x := by
    let t := accepted_units hv x.val.1 x.val.2 x.property
    exact Subtype.ext (Prod.ext t.1.unit_spec t.2.unit_spec)
  right_inv x := by
    apply Subtype.ext
    exact Prod.ext (Units.ext (IsUnit.unit_spec _)) (Units.ext (IsUnit.unit_spec _))

def fixedEquiv {n y : ℕ} [NeZero n] (hv : SourceSEFValid n y) (d : (ZMod n)ˣ) :
    RawAt n y d ≃ UnitAt n y d where
  toFun x :=
    let z := (accepted_units hv x.val d.val x.property).1
    ⟨z.unit,(accept_iff ..).mp (by simpa only [z.unit_spec] using (show sourceSEFSmooth y _ from x.property))⟩
  invFun x := ⟨x.val.val,(accept_iff ..).mpr x.property⟩
  left_inv x := Subtype.ext (accepted_units hv x.val d.val x.property).1.unit_spec
  right_inv _ := Subtype.ext (Units.ext (IsUnit.unit_spec _))

private theorem transport {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] (e : X ≃ Y) :
    (PMF.uniformOfFintype X).map e = PMF.uniformOfFintype Y := by
  classical
  ext y
  rw [PMF.map_apply,PMF.uniformOfFintype_apply]
  simp_rw [PMF.uniformOfFintype_apply, show ∀ x, (y=e x) ↔ e.symm y=x from fun x => e.symm_apply_eq.symm]
  rw [tsum_ite_eq',Fintype.card_congr e]

private theorem conditioned {X : Type*} [Fintype X] [Nonempty X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (A : Set X) [Fintype A] [Nonempty A]
    (h : 0 < (PMF.uniformOfFintype X).toMeasure A) :
    (PMF.uniformOfFintype A).map Subtype.val=sourceAcceptedLaw (PMF.uniformOfFintype X) A h := by
  classical
  ext x
  rw [PMF.map_apply]
  change _ = if x∈A then _ else 0
  by_cases hx : x∈A
  · rw [if_pos hx,tsum_eq_single (⟨x,hx⟩ : A)]
    · rw [if_pos rfl,PMF.uniformOfFintype_apply,PMF.uniformOfFintype_apply,
        PMF.toMeasure_uniformOfFintype_apply A (Set.toFinite A).measurableSet]
      have hn : (Fintype.card X : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero : Fintype.card X ≠ 0)
      rw [div_eq_mul_inv,div_eq_mul_inv,ENNReal.mul_inv,inv_inv,mul_comm _ (Fintype.card X : ℝ≥0∞),← mul_assoc,
        ENNReal.inv_mul_cancel hn (ENNReal.natCast_ne_top _),one_mul]
      · exact .inl (by exact_mod_cast (Fintype.card_ne_zero : Fintype.card A ≠ 0))
      · exact .inl (ENNReal.natCast_ne_top _)
    · intro z hne
      exact if_neg (fun he => hne (Subtype.ext he.symm))
  · rw [if_neg hx]
    apply ENNReal.tsum_eq_zero.mpr
    intro z
    have off : x ≠ z.val := fun he => hx (he.symm ▸ z.property)
    simp [off]

theorem nonemptyPair {n y : ℕ} [NeZero n] (hv : SourceSEFValid n y) : Nonempty (UnitPairs n y) := by
  obtain ⟨u,hu⟩ := sourceSEFSmoothUnits_nonempty n y hv.1
  exact ⟨⟨(1,u),by simpa [UnitPairs] using hu⟩⟩

theorem nonemptyFixed {n y : ℕ} [NeZero n]
    (d : SourceSEFPositiveShift (sourceSEFSmoothUnits n y)) : Nonempty (UnitAt n y d.val) := by
  classical
  let k := d.val
  have pos := d.property
  change 0 < sourceSEFShiftFraction (sourceSEFSmoothUnits n y) k at pos
  unfold sourceSEFShiftFraction at pos
  have top := (div_pos_iff.mp pos).resolve_right (by rintro ⟨_,h⟩;exact (not_lt_of_ge (Nat.cast_nonneg _)) h)
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (Nat.cast_pos.mp top.1)
  simp only [Finset.mem_filter] at ha
  exact ⟨⟨a,ha.2⟩⟩

/-- The shift's marginal in particular is the source biased first-success law. -/
theorem first_pair_law {n y : ℕ} [NeZero n] (hv : SourceSEFValid n y) :
    letI : Nonempty (RawPairs n y) := (firstEquiv hv).symm.nonempty_congr.mp (nonemptyPair hv)
    (PMF.uniformOfFintype (RawPairs n y)).map (fun p => (firstEquiv hv p).val)=
      sourceSEFFirstRelation (sourceSEFSmoothUnits n y) (sourceSEFSmoothUnits_nonempty n y hv.1) := by
  letI : Nonempty (UnitPairs n y) := nonemptyPair hv
  letI : Nonempty (RawPairs n y) := (firstEquiv hv).symm.nonempty_congr.mp inferInstance
  rw [show (fun p => (firstEquiv hv p).val)=Subtype.val ∘ firstEquiv hv from rfl,←PMF.map_comp,transport]
  exact conditioned (UnitPairs n y) _

theorem fixed_root_law {n y : ℕ} [NeZero n] (hv : SourceSEFValid n y)
    (d : SourceSEFPositiveShift (sourceSEFSmoothUnits n y)) :
    letI : Nonempty (RawAt n y d.val) := (fixedEquiv hv d.val).symm.nonempty_congr.mp (nonemptyFixed d)
    (PMF.uniformOfFintype (RawAt n y d.val)).map (fun a => (fixedEquiv hv d.val a).val)=
      sourceSEFConditionalAlpha (sourceSEFSmoothUnits n y) d := by
  letI : Nonempty (UnitAt n y d.val) := nonemptyFixed d
  letI : Nonempty (RawAt n y d.val) := (fixedEquiv hv d.val).symm.nonempty_congr.mp inferInstance
  rw [show (fun a => (fixedEquiv hv d.val a).val)=Subtype.val ∘ fixedEquiv hv d.val from rfl,←PMF.map_comp,transport]
  exact conditioned (UnitAt n y d.val) _

end ANTLocal.Ch15.SEFResidues
