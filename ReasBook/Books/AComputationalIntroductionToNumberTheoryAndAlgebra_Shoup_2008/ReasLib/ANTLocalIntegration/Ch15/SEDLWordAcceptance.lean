/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLRangeLaw
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLAcceptedJoint
import Mathlib.Tactic

/-! The physical range and smoothness tests together select a finite subset of
all bit words. Conditioning on that subset returns the full trial, including
both logarithm exponents and the independent nonzero shift. -/
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEDLSampler
open ANTLocal.SmoothRelations
open scoped ENNReal

def GoodWord {p q w v : ℕ} [Fact p.Prime] (γ α : (ZMod p)ˣ) (y : ℕ) (x : Words w v) : Prop :=
  ∃ h : InRange p q x, Smooth y (candidate γ α (decodeRange ⟨x,h⟩)).val.val

def goodWordEquiv {p q w v : ℕ} [Fact p.Prime] [Fact q.Prime] (γ α : (ZMod p)ˣ) (y : ℕ)
    (qfits : q ≤ 2^w) (pfits : p ≤ 2^v) :
    {x : Words w v // GoodWord (q:=q) γ α y x} ≃
    {t : Trial p q // Smooth y (candidate γ α t).val.val} where
  toFun x := ⟨decodeRange ⟨x.val,x.property.choose⟩,x.property.choose_spec⟩
  invFun t :=
    let u := (rangeEquiv qfits pfits).symm t.val
    ⟨u.val,⟨u.property,by
      have h : decodeRange u=t.val := (rangeEquiv qfits pfits).apply_symm_apply t.val
      rw [show (⟨u.val,u.property⟩ : {x : Words w v // InRange p q x})=u from rfl,h]
      exact t.property⟩⟩
  left_inv x := congrArg (fun z : {a : Words w v // InRange p q a} => z.val)
    ((rangeEquiv qfits pfits).symm_apply_apply ⟨x.val,x.property.choose⟩) |> Subtype.ext
  right_inv t := Subtype.ext ((rangeEquiv qfits pfits).apply_symm_apply t.val)

theorem goodWord_nonempty {p q w v : ℕ} [Fact p.Prime] [Fact q.Prime] (γ α : (ZMod p)ˣ) (y : ℕ)
    (qfits : q ≤ 2^w) (pfits : p ≤ 2^v) :
    Nonempty {x : Words w v // GoodWord (q:=q) γ α y x} := by
  apply (goodWordEquiv γ α y qfits pfits).symm.nonempty_congr.mp
  exact ⟨⟨(0,0,1),by simpa [candidate] using SEDLUnits.smooth_one p y⟩⟩

/-- Drawing uniformly from the words passing the four gates and trial division
produces the very same conditional trial law used by the elimination proof. -/
theorem goodWord_law {p q w v : ℕ} [Fact p.Prime] [Fact q.Prime] (γ α : (ZMod p)ˣ) (y : ℕ)
    (qfits : q ≤ 2^w) (pfits : p ≤ 2^v) :
    let W := {x : Words w v // GoodWord (q:=q) γ α y x}
    letI : Fintype W := Fintype.ofFinite W
    letI : Nonempty W := goodWord_nonempty γ α y qfits pfits
    (PMF.uniformOfFintype W).map (fun x => (goodWordEquiv γ α y qfits pfits x).val) =
      acceptedTrial γ α y := by
  classical
  let W := {x : Words w v // GoodWord (q:=q) γ α y x}
  let E := {t : Trial p q // Smooth y (candidate γ α t).val.val}
  let e : W≃E := goodWordEquiv γ α y qfits pfits
  letI : Fintype W := Fintype.ofFinite W
  letI : Nonempty W := goodWord_nonempty γ α y qfits pfits
  letI : Nonempty E := e.nonempty_congr.mp inferInstance
  change (PMF.uniformOfFintype W).map (Subtype.val ∘ e) = _
  rw [← PMF.map_comp,transport_uniform e]
  ext t
  rw [PMF.map_apply,tsum_fintype]
  change _ = if Smooth y (candidate γ α t).val.val then (Nat.card E : ℝ≥0∞)⁻¹ else 0
  by_cases ht : Smooth y (candidate γ α t).val.val
  · rw [if_pos ht,Finset.sum_eq_single (⟨t,ht⟩ : E)]
    · simp only [if_pos rfl,Nat.card_eq_fintype_card]
      exact PMF.uniformOfFintype_apply _
    · intro b _ hn
      exact if_neg (fun h => hn (Subtype.ext h.symm))
    · simp
  · rw [if_neg ht]
    apply Finset.sum_eq_zero
    intro b _
    exact if_neg (fun h : t = b.val => ht (h.symm ▸ b.property))

end ANTLocal.Ch15.SEDLSampler
end
