/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFCollectorCost
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFUnitDensity
import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEFCollection
open AntStatements.Ch15 SEFResidues
open ANTLocal.SmoothRelations
attribute [local instance] Classical.propDecidable

def unitSmooth (n y:ℕ) [NeZero n]:UnitPairs n y ≃ (ZMod n)ˣ × ↥(sourceSEFSmoothUnits n y) where
  toFun p:=⟨p.val.1,⟨p.val.1^2*p.val.2,p.property⟩⟩
  invFun p:=⟨(p.1,p.2.val/(p.1^2)),by change p.1^2*(p.2.val/p.1^2)∈sourceSEFSmoothUnits n y;simpa [div_eq_mul_inv,mul_left_comm,mul_comm,mul_assoc] using p.2.property⟩
  left_inv p:=by apply Subtype.ext;ext <;>simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
  right_inv p:=by
    apply Prod.ext
    · rfl
    · apply Subtype.ext;change p.1^2*(p.2.val/p.1^2)=p.2.val;simp [div_eq_mul_inv,mul_left_comm,mul_comm,mul_assoc]

abbrev smoothSet (n y:ℕ):=(Finset.Icc 1 (n-1)).filter (Smooth y)
def smoothNatural {n y:ℕ} [NeZero n] (v:SourceSEFValid n y):
    ↥(sourceSEFSmoothUnits n y) ≃ ↥(smoothSet n y) where
  toFun x:=⟨x.val.val.val,by
    have h:sourceSEFSmooth y x.val.val.val:=(Finset.mem_filter.mp x.property).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h.1,by have:=x.val.val.val_lt;omega⟩,(smooth_equiv ..).mpr h⟩⟩
  invFun x:=
    let ok:=Finset.mem_filter.mp x.property
    let lo:=Finset.mem_Icc.mp ok.1
    have lt:x.val<n:=by have hn:=v.1;omega
    have smooth:sourceSEFSmooth y ((x.val:ZMod n).val):=by rw [ZMod.val_natCast,Nat.mod_eq_of_lt lt];exact (smooth_equiv ..).mp ok.2
    let u:=smooth_isUnit v smooth
    ⟨u.unit,by simpa [sourceSEFSmoothUnits,u.unit_spec] using smooth⟩
  left_inv x:=by apply Subtype.ext;apply Units.ext;exact (IsUnit.unit_spec _).trans (ZMod.natCast_zmod_val _)
  right_inv x:=by
    apply Subtype.ext
    have h:=Finset.mem_Icc.mp (Finset.mem_filter.mp x.property).1
    have lt:x.val<n:=by have:=v.1;omega
    exact (congrArg ZMod.val (IsUnit.unit_spec _)).trans ((ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt lt))

theorem first_card {w n y:ℕ} [NeZero n] (v:SourceSEFValid n y) (fit:n ≤ 2^w) [Fintype (firstGood w n y)]:
    Fintype.card (firstGood w n y)=n.totient*smoothCount (n-1) y:=by
  classical
  let e:↥(firstGood w n y)≃(ZMod n)ˣ×↥(smoothSet n y):=
    (((firstWordEquiv w n y fit).trans (firstEquiv v)).trans (unitSmooth n y)).trans ((Equiv.refl _).prodCongr (smoothNatural v))
  rw [Fintype.card_congr e,Fintype.card_prod,ZMod.card_units_eq_totient,Fintype.card_coe]
  rfl
end ANTLocal.Ch15.SEFCollection
