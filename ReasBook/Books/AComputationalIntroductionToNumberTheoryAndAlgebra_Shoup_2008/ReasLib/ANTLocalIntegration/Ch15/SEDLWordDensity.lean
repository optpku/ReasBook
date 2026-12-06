/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLWordAcceptance
import Mathlib.Tactic

/-! Smooth prime-field units correspond to smooth positive integers up to p–1.
The relative density of trials that pass trial division comes from the uniform
candidate law and is independent of the exponent used in the final division. -/
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEDLSampler
open ANTLocal.SmoothRelations
open scoped ENNReal
attribute [local instance] Classical.propDecidable

theorem smooth_bound_lt_prime (p y : ℕ) [Fact p.Prime] (a : ↥((Finset.Icc 1 (p-1)).filter (Smooth y))) : a.val < p := by
  have hi := (Finset.mem_Icc.mp (Finset.mem_filter.mp a.property).1).2
  have hp := (Fact.out : p.Prime).two_le
  omega

def smoothUnitEquiv (p y : ℕ) [Fact p.Prime] :
    {u : (ZMod p)ˣ // Smooth y u.val.val} ≃ ↥((Finset.Icc 1 (p-1)).filter (Smooth y)) where
  toFun u := ⟨u.val.val.val,Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨u.property.1,by have := ZMod.val_lt u.val.val; omega⟩,u.property⟩⟩
  invFun a :=
    ⟨Units.mk0 (a.val : ZMod p) (by
       intro bad
       have zero := congrArg ZMod.val bad
       rw [ZMod.val_natCast_of_lt (smooth_bound_lt_prime p y a),ZMod.val_zero] at zero
       have lo := (Finset.mem_Icc.mp (Finset.mem_filter.mp a.property).1).1
       omega),by
        change Smooth y (a.val:ZMod p).val
        rw [ZMod.val_natCast_of_lt (smooth_bound_lt_prime p y a)]; exact (Finset.mem_filter.mp a.property).2⟩
  left_inv u := Subtype.ext (Units.ext (ZMod.natCast_zmod_val u.val.val))
  right_inv a := Subtype.ext (ZMod.val_natCast_of_lt (smooth_bound_lt_prime p y a))

theorem smooth_unit_card (p y : ℕ) [Fact p.Prime] :
    Nat.card {u : (ZMod p)ˣ // Smooth y u.val.val} = smoothCount (p-1) y := by
  rw [Nat.card_congr (smoothUnitEquiv p y),Nat.card_eq_fintype_card,Fintype.card_coe]
  rfl

/-- Exact smoothness acceptance probability after the range gates. -/
theorem trial_density {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (γ α : (ZMod p)ˣ) (y : ℕ) (hq : q∣p-1) (hqs : ¬q^2∣p-1)
    (hγ : orderOf γ=q) (hα : α∈Subgroup.zpowers γ) :
    (trialLaw p q).toOuterMeasure {t | Smooth y (candidate γ α t).val.val}=smoothDensity (p-1) y := by
  classical
  let f := fun t : Trial p q => (candidate γ α t,t.2.1)
  let S : Set ((ZMod p)ˣ × ZMod q) := {x | Smooth y x.1.val.val}
  change (trialLaw p q).toOuterMeasure (f ⁻¹' S)=_
  rw [← PMF.toOuterMeasure_map_apply,show (trialLaw p q).map f=PMF.uniformOfFintype _ from
    SEDLUnits.joint_candidate_uniform p q hq hqs γ α hγ hα,PMF.toOuterMeasure_uniformOfFintype_apply]
  let e : ↥S ≃ {u : (ZMod p)ˣ // Smooth y u.val.val} × ZMod q :=
    {toFun := fun x => (⟨x.val.1,x.property⟩,x.val.2)
     invFun := fun x => ⟨(x.1.val,x.2),x.1.property⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl}
  have card : Nat.card S=smoothCount (p-1) y*q := by
    rw [Nat.card_congr e,Nat.card_prod,smooth_unit_card,Nat.card_eq_fintype_card,ZMod.card]
  rw [← Nat.card_eq_fintype_card (α:=↥S),card,Fintype.card_prod,ZMod.card,ZMod.card_units_eq_totient,Nat.totient_prime (Fact.out : p.Prime)]
  simp only [Nat.cast_mul,smoothDensity]
  exact ENNReal.mul_div_mul_right (c:=(q:ℝ≥0∞)) _ _ (by exact_mod_cast (Fact.out : q.Prime).ne_zero) (by simp)

/-- The full bit-word success probability factors as range acceptance times
the textbook smoothness density. Both factors refer to the same trial. -/
theorem word_density {p q w v : ℕ} [Fact p.Prime] [Fact q.Prime]
    (γ α : (ZMod p)ˣ) (y : ℕ) (hq : q∣p-1) (hqs : ¬q^2∣p-1)
    (hγ : orderOf γ=q) (hα : α∈Subgroup.zpowers γ)
    (qfits : q ≤ 2^w) (pfits : p ≤ 2^v) :
    (PMF.uniformOfFintype (Words w v)).toOuterMeasure {x | GoodWord (q:=q) γ α y x} =
    (PMF.uniformOfFintype (Words w v)).toOuterMeasure {x | InRange p q x} *
      smoothDensity (p-1) y := by
  classical
  let E := {t : Trial p q // Smooth y (candidate γ α t).val.val}
  let T := Trial p q
  let W := Words w v
  have mass := trial_density γ α y hq hqs hγ hα
  rw [trialLaw,PMF.toOuterMeasure_uniformOfFintype_apply] at mass
  rw [PMF.toOuterMeasure_uniformOfFintype_apply,PMF.toOuterMeasure_uniformOfFintype_apply,← mass]
  simp only [← Nat.card_eq_fintype_card]
  change (Nat.card {x : W // GoodWord (q:=q) γ α y x}:ℝ≥0∞)/Nat.card W=
    (Nat.card {x : W // InRange p q x}:ℝ≥0∞)/Nat.card W*((Nat.card E:ℝ≥0∞)/Nat.card T)
  rw [Nat.card_congr (goodWordEquiv γ α y qfits pfits),Nat.card_congr (rangeEquiv qfits pfits)]
  change (Nat.card E:ℝ≥0∞)/Nat.card W=(Nat.card T:ℝ≥0∞)/Nat.card W*((Nat.card E:ℝ≥0∞)/Nat.card T)
  have ne : (Nat.card T:ℝ≥0∞)≠0 := by exact_mod_cast (Nat.card_pos (α:=T)).ne'
  simp only [div_eq_mul_inv]
  calc _ = ((Nat.card T:ℝ≥0∞)*(Nat.card T:ℝ≥0∞)⁻¹)*((Nat.card E:ℝ≥0∞)*(Nat.card W:ℝ≥0∞)⁻¹) := by
              rw [ENNReal.mul_inv_cancel ne (by simp),one_mul]
       _ = _ := by ac_rfl

/-- Range retries cost a factor of at most sixteen, uniformly in both primes. -/
theorem word_density_lower {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (γ α : (ZMod p)ˣ) (y : ℕ) (hq : q∣p-1) (hqs : ¬q^2∣p-1)
    (hγ : orderOf γ=q) (hα : α∈Subgroup.zpowers γ) :
    smoothDensity (p-1) y ≤ 16 *
      (PMF.uniformOfFintype (Words q.size p.size)).toOuterMeasure {x | GoodWord (q:=q) γ α y x} := by
  classical
  rw [word_density γ α y hq hqs hγ hα (Nat.lt_size_self q).le (Nat.lt_size_self p).le,←mul_assoc]
  apply (show (1:ℝ≥0∞)*smoothDensity (p-1) y=smoothDensity (p-1) y from one_mul _).ge.trans
  apply mul_le_mul_right'
  rw [PMF.toOuterMeasure_uniformOfFintype_apply,← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]
  let W := Words q.size p.size
  let R := {x : W // InRange p q x}
  change (1:ℝ≥0∞)≤16*((Nat.card R:ℝ≥0∞)/Nat.card W)
  rw [← mul_div_assoc]
  apply (ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast (Nat.card_pos (α:=W)).ne')) (Or.inl (by simp))).mpr
  rw [one_mul]
  exact_mod_cast range_fraction_bound p q

end ANTLocal.Ch15.SEDLSampler
end
