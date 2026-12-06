/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLUniformHom
import Mathlib.Tactic
@[expose] public section
noncomputable section
open scoped ENNReal
namespace ANTLocal.Ch15.SEDLUnits
open ANTLocal.SmoothRelations

theorem uniform_equiv {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (e:A≃B) :
    (PMF.uniformOfFintype A).map e=PMF.uniformOfFintype B := by
  classical
  ext b
  rw [PMF.map_apply,tsum_fintype,Finset.sum_eq_single (e.symm b)]
  · simp [Fintype.card_congr e]
  · intro a _ ha
    rw [if_neg]
    exact fun h=>ha (by simpa only [e.symm_apply_apply] using congrArg e.symm h.symm)
  · simp

def exponentEquiv {G : Type*} [Group G] [Finite G] (g:G) (q:ℕ) [NeZero q]
    (h:orderOf g=q) : ZMod q ≃ Subgroup.zpowers g :=
  let r:ZMod q ≃ Fin q:={
    toFun:=fun x=>⟨x.val,ZMod.val_lt x⟩
    invFun:=fun x=>(x.val:ZMod q)
    left_inv:=ZMod.natCast_zmod_val
    right_inv:=fun x=>Fin.ext (ZMod.val_natCast_of_lt x.isLt)}
  r.trans ((finCongr h.symm).trans (finEquivZPowers (isOfFinOrder_of_finite g)))

theorem exponentEquiv_apply {G : Type*} [Group G] [Finite G] (g:G) (q:ℕ) [NeZero q]
    (h:orderOf g=q) (r:ZMod q) : (exponentEquiv g q h r:G)=g^r.val := by
  unfold exponentEquiv
  rw [Equiv.trans_apply,Equiv.trans_apply,finEquivZPowers_apply]
  rfl

theorem base_candidate_uniform (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hq:q∣p-1) (hqs:¬q^2∣p-1) (γ:(ZMod p)ˣ) (hγ:orderOf γ=q) :
    (PMF.uniformOfFintype (ZMod q × (ZMod p)ˣ)).map
      (fun x=>γ^x.1.val*x.2^q)=PMF.uniformOfFintype (ZMod p)ˣ := by
  classical
  letI:Fintype (Subgroup.zpowers γ):=Fintype.ofFinite _
  let e:ZMod q × (ZMod p)ˣ ≃ (Subgroup.zpowers γ) × (ZMod p)ˣ:=
    Equiv.prodCongr (exponentEquiv γ q hγ) (Equiv.refl _)
  let f:(Subgroup.zpowers γ) × (ZMod p)ˣ →* (ZMod p)ˣ:={
    toFun:=fun x=>(x.1:(ZMod p)ˣ)*x.2^q
    map_one':=by simp
    map_mul':=by
      intro x y
      change ((x.1:(ZMod p)ˣ)*(y.1:(ZMod p)ˣ))*(x.2*y.2)^q =
        ((x.1:(ZMod p)ˣ)*x.2^q)*((y.1:(ZMod p)ˣ)*y.2^q)
      rw [mul_pow];ac_rfl}
  have surj:Function.Surjective f:=by
    intro u
    obtain ⟨⟨a,d⟩,h⟩:=sample_surjective p q hq hqs γ hγ u
    refine ⟨(⟨γ^a.val,Subgroup.pow_mem _ (Subgroup.mem_zpowers γ) _⟩,d),h⟩
  have funEq:(fun x:ZMod q × (ZMod p)ˣ=>γ^x.1.val*x.2^q)=f∘e := by
    funext x
    change γ^x.1.val*x.2^q=(exponentEquiv γ q hγ x.1:(ZMod p)ˣ)*x.2^q
    rw [exponentEquiv_apply]
  rw [funEq,←PMF.map_comp,uniform_equiv]
  exact uniform_hom f surj

/-- The alpha exponent is held fixed in this marginal; the independent
q-th-power shift is essential to uniformity on all nonzero residues. -/
theorem conditional_candidate_uniform (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hq:q∣p-1) (hqs:¬q^2∣p-1) (γ α:(ZMod p)ˣ) (hγ:orderOf γ=q) (s:ZMod q) :
    (PMF.uniformOfFintype (ZMod q × (ZMod p)ˣ)).map
      (fun x=>γ^x.1.val*α^s.val*x.2^q)=PMF.uniformOfFintype (ZMod p)ˣ := by
  let e:(ZMod p)ˣ ≃ (ZMod p)ˣ:=Equiv.mulRight (α^s.val)
  have eq:(fun x:ZMod q × (ZMod p)ˣ=>γ^x.1.val*α^s.val*x.2^q)=
      e∘(fun x:ZMod q × (ZMod p)ˣ=>γ^x.1.val*x.2^q) := by funext x;dsimp [e];ac_rfl
  rw [eq,←PMF.map_comp,base_candidate_uniform p q hq hqs γ hγ]
  exact uniform_equiv e
end ANTLocal.Ch15.SEDLUnits
end
