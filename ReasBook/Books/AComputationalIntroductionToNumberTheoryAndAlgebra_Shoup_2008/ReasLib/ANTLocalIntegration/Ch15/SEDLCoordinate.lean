/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLJointLaw
import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEDLUnits
open ANTLocal.SmoothRelations
open scoped BigOperators

section
variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
variable (γ : (ZMod p)ˣ) (hγ : orderOf γ=q)

def expMulEquiv : Multiplicative (ZMod q) ≃* Subgroup.zpowers γ := by
  let funE : Multiplicative (ZMod q) ≃ Subgroup.zpowers γ :=
    (Multiplicative.toAdd : Multiplicative (ZMod q) ≃ ZMod q).trans (exponentEquiv γ q hγ)
  refine {funE with map_mul' := ?_}
  intro x y
  apply Subtype.ext
  change ((exponentEquiv γ q hγ (x.toAdd+y.toAdd)):(ZMod p)ˣ)=
    ((exponentEquiv γ q hγ x.toAdd):(ZMod p)ˣ)*((exponentEquiv γ q hγ y.toAdd):(ZMod p)ˣ)
  rw [exponentEquiv_apply,exponentEquiv_apply,exponentEquiv_apply,ZMod.val_add,←pow_eq_pow_mod _ (show γ^q=1 by rw [←hγ,pow_orderOf_eq_one]),pow_add]

variable (hq:q∣p-1) (unique:¬q^2∣p-1)

def unitProjection : (ZMod p)ˣ →* Multiplicative (ZMod q) :=
  let H:=Subgroup.zpowers γ
  let T:=(powMonoidHom q : (ZMod p)ˣ →* (ZMod p)ˣ).range
  let mult:H×T →* (ZMod p)ˣ :=
    {toFun:=fun z=>z.1.val*z.2.val,map_one':=by simp,
     map_mul':=by intro a b;change (_*_)*(_*_) = (_*_)*(_*_);ac_rfl}
  let iso:=MulEquiv.ofBijective mult (complementary p q hq unique γ hγ)
  (expMulEquiv γ hγ).symm.toMonoidHom.comp ((MonoidHom.fst H T).comp iso.symm.toMonoidHom)

theorem proj_exp (x : ZMod q) :
    unitProjection γ hγ hq unique (γ^x.val)=Multiplicative.ofAdd x := by
  let H:=Subgroup.zpowers γ
  let T:=(powMonoidHom q : (ZMod p)ˣ →* (ZMod p)ˣ).range
  let a:H:=exponentEquiv γ q hγ x
  let t:T:=1
  have cross : (a:(ZMod p)ˣ)*(t:(ZMod p)ˣ)=γ^x.val:=by simpa only [t,Subgroup.coe_one,mul_one] using exponentEquiv_apply γ q hγ x
  rw [←cross]
  let mult:H×T →* (ZMod p)ˣ :=
    {toFun:=fun z=>z.1.val*z.2.val,map_one':=by simp,
     map_mul':=by intro s v;change (_*_)*(_*_) = (_*_)*(_*_);ac_rfl}
  let iso:=MulEquiv.ofBijective mult (complementary p q hq unique γ hγ)
  change (expMulEquiv γ hγ).symm ((iso.symm (iso (a,t))).1)=_
  rw [iso.symm_apply_apply]
  change (expMulEquiv γ hγ).symm ((expMulEquiv γ hγ) (Multiplicative.ofAdd x))=_
  exact (expMulEquiv γ hγ).symm_apply_apply _

theorem proj_trial (α : (ZMod p)ˣ) (v : Trial p q) :
    (unitProjection γ hγ hq unique (candidate γ α v)).toAdd =
       v.1+v.2.1*(unitProjection γ hγ hq unique α).toAdd := by
  let L:=unitProjection γ hγ hq unique
  change (L ((γ^v.1.val*α^v.2.1.val)*v.2.2^q)).toAdd=_
  rw [L.map_mul,L.map_mul,show L (γ^v.1.val)=Multiplicative.ofAdd v.1 from proj_exp γ hγ hq unique _,L.map_pow,L.map_pow]
  simp only [toAdd_mul,toAdd_pow,
    nsmul_eq_mul,ZMod.natCast_zmod_val,ZMod.natCast_self,zero_mul,add_zero,toAdd_ofAdd,L]

theorem log_output (α : (ZMod p)ˣ) (member:α∈Subgroup.zpowers γ) (u v:ZMod q) (nonzero:v≠0)
    (balance:u+v*(unitProjection γ hγ hq unique α).toAdd=0) :
    DLSuccess γ α q [1,((-u/v).val:ℤ)] := by
  let a:Subgroup.zpowers γ:=⟨α,member⟩
  let z:ZMod q:=(exponentEquiv γ q hγ).symm a
  have exp : γ^z.val=α:=by
    rw [←exponentEquiv_apply γ q hγ z]
    exact congrArg Subtype.val ((exponentEquiv γ q hγ).apply_symm_apply a)
  have got:(unitProjection γ hγ hq unique α).toAdd=z :=by rw [←exp,proj_exp];rfl
  have eq : -u/v=z:=by
    apply (div_eq_iff nonzero).mpr
    rw [got] at balance
    linear_combination -balance
  exact ⟨_,ZMod.val_lt _,eq ▸ exp,rfl⟩
end
end ANTLocal.Ch15.SEDLUnits
end
