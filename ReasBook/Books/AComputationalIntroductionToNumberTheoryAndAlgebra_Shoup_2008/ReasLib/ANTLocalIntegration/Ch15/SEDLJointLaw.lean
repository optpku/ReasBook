/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLCandidateLaw
import Mathlib.Tactic
@[expose] public section
noncomputable section
open scoped ENNReal
namespace ANTLocal.Ch15.SEDLUnits
open ANTLocal.SmoothRelations

/-- In one genuine source trial, the candidate and the alpha exponent
are independent and uniform. Conditioning on smoothness therefore does
not bias the alpha exponent used by Gaussian elimination. -/
theorem joint_candidate_uniform (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hq:q∣p-1) (hqs:¬q^2∣p-1) (γ α:(ZMod p)ˣ) (hγ:orderOf γ=q)
    (hα:α∈Subgroup.zpowers γ) :
    (trialLaw p q).map (fun t=>(candidate γ α t,t.2.1))=
      PMF.uniformOfFintype ((ZMod p)ˣ × ZMod q) := by
  classical
  let D:=Multiplicative (ZMod q) × Multiplicative (ZMod q) × (ZMod p)ˣ
  let H:=(ZMod p)ˣ × Multiplicative (ZMod q)
  have gamma:γ^q=1:=by rw [←hγ,pow_orderOf_eq_one]
  have alpha:α^q=1:=by
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [←hγ]
    exact orderOf_dvd_of_mem_zpowers hα
  let f:D→*H:={
    toFun:=fun t=>(γ^t.1.toAdd.val*α^t.2.1.toAdd.val*t.2.2^q,t.2.1)
    map_one':=by apply Prod.ext <;> simp <;> rfl
    map_mul':=by
      intro x y
      apply Prod.ext
      · change γ^(x.1.toAdd+y.1.toAdd).val*α^(x.2.1.toAdd+y.2.1.toAdd).val*(x.2.2*y.2.2)^q =
          (γ^x.1.toAdd.val*α^x.2.1.toAdd.val*x.2.2^q)*(γ^y.1.toAdd.val*α^y.2.1.toAdd.val*y.2.2^q)
        rw [ZMod.val_add,ZMod.val_add,←pow_eq_pow_mod _ gamma,←pow_eq_pow_mod _ alpha,pow_add,pow_add,mul_pow]
        simp only [mul_assoc,mul_left_comm,mul_comm]
      · rfl}
  have onto:Function.Surjective f:=by
    rintro ⟨u,s⟩
    obtain ⟨⟨r,d⟩,h⟩:=sample_surjective p q hq hqs γ hγ (u*(α^s.toAdd.val)⁻¹)
    dsimp only at h
    refine ⟨(Multiplicative.ofAdd (r.val:ZMod q),s,d),?_⟩
    apply Prod.ext
    · change γ^(r.val:ZMod q).val*α^s.toAdd.val*d^q=u
      rw [ZMod.val_natCast_of_lt r.isLt]
      calc
        _ = (γ^r.val*d^q)*α^s.toAdd.val := by ac_rfl
        _ = _ := by rw [h];simp
    · rfl
  let ed:Trial p q ≃ D:={
    toFun:=fun t=>(Multiplicative.ofAdd t.1,Multiplicative.ofAdd t.2.1,t.2.2)
    invFun:=fun t=>(t.1.toAdd,t.2.1.toAdd,t.2.2)
    left_inv:=fun t=>rfl
    right_inv:=fun t=>rfl}
  let eh:H ≃ (ZMod p)ˣ × ZMod q:={
    toFun:=fun t=>(t.1,t.2.toAdd)
    invFun:=fun t=>(t.1,Multiplicative.ofAdd t.2)
    left_inv:=fun t=>rfl
    right_inv:=fun t=>rfl}
  have h:(((PMF.uniformOfFintype (Trial p q)).map ed).map f).map eh =
      PMF.uniformOfFintype ((ZMod p)ˣ × ZMod q) := by
    rw [uniform_equiv,uniform_hom f onto,uniform_equiv]
  simpa [PMF.map_comp,Function.comp_def,ed,eh,f,trialLaw,candidate] using h
end ANTLocal.Ch15.SEDLUnits
end
