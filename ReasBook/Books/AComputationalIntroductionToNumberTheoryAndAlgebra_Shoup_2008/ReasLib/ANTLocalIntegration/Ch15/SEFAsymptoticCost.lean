/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.OptimalSmoothDensity
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.SourceSEFProgramSpecification
import Mathlib.Tactic
@[expose] public section
noncomputable section
open Filter
open scoped Topology ENNReal
namespace ANTLocal.Ch15.SEFMachine
open ANTLocal.SmoothRelations ANTLocal.SEDL AntStatements.Ch15

/-- The actual integer cutoff, interval density and bit work contribute
the sharp leading constant to the machine's cost. -/
theorem asymptotic_cost (C d:ℕ) (hC:0<C):
    ∃ error:ℕ→ℝ,Tendsto error atTop (𝓝 0) ∧ ∀ᶠ n:ℕ in atTop, SourceSEFValid n (smoothnessChoice n) →
    (C:ℝ)*(((smoothnessChoice n:ℝ)^2)*(((n-1:ℕ):ℝ)/(smoothCount (n-1) (smoothnessChoice n):ℝ))+
      (smoothnessChoice n:ℝ)^3)*(ANTLocal.IntRAM.bitLength (n:ℤ):ℝ)^d ≤
      Real.exp ((2*Real.sqrt 2+error n)*subexpScale n):=by
  obtain ⟨err,errZero,denBound⟩:=OptimalSmoothDensity.inverse_density_upper
  let y (p : ℕ):ℝ:=smoothnessChoice p
  let scale := subexpScale
  let b (p : ℕ):ℝ:=ANTLocal.IntRAM.bitLength (p:ℤ)
  let a (p : ℕ):ℝ:=2*Real.log (y p)/scale p+Real.sqrt 2+err p
  let c (p : ℕ):ℝ:=3*Real.log (y p)/scale p
  let z (p : ℕ):ℝ:=Real.log (2*C)/scale p+max (a p) (c p)+(d:ℝ)*(Real.log (b p)/scale p)
  have root: 2*(1/Real.sqrt 2)=Real.sqrt 2 := by
    have h:=Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
    have hp:0<Real.sqrt 2:=by positivity
    field_simp; nlinarith
  have al:Tendsto a atTop (𝓝 (2*Real.sqrt 2)) := by
    have h:=((RoundedSmoothness.rounded_log_ratio.const_mul 2).add_const (Real.sqrt 2)).add errZero
    rw [show 2*(1/Real.sqrt 2)+Real.sqrt 2+0=2*Real.sqrt 2 by rw [root];ring] at h
    simpa only [a,y,scale,mul_div_assoc] using h
  have cl:Tendsto c atTop (𝓝 (3*(1/Real.sqrt 2))) := by
    simpa [c,y,scale,mul_div_assoc] using RoundedSmoothness.rounded_log_ratio.const_mul 3
  have small:Tendsto (fun p=>Real.log (2*(C:ℝ))/scale p) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv,scale] using RoundedSmoothness.scale_tendsto.inv_tendsto_atTop.const_mul (Real.log (2*(C:ℝ)))
  have zl:Tendsto z atTop (𝓝 (2*Real.sqrt 2)) := by
    have le : 3*(1/Real.sqrt 2) ≤ 2*Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
    have h:=(small.add (al.max cl)).add (OptimalSmoothDensity.bit_length_log_ratio.const_mul (d:ℝ))
    simpa only [z,b,scale,max_eq_left le,zero_add,mul_zero,add_zero] using h
  refine ⟨fun n=>z n-2*Real.sqrt 2,by simpa using zl.sub_const (2*Real.sqrt 2),?_⟩
  filter_upwards [denBound,RoundedSmoothness.cutoff_eventually_ge_two,
    RoundedSmoothness.scale_tendsto.eventually_gt_atTop 0] with p hd htwo hs hp
  have yin:0<y p:=by dsimp [y];exact_mod_cast (show 0<smoothnessChoice p by omega)
  have bin:0<b p:=by dsimp [b];exact_mod_cast (show 0<ANTLocal.IntRAM.bitLength (p:ℤ) from lt_of_lt_of_le (by decide) (le_max_left _ _))
  have Cin:0<(C:ℝ):=by exact_mod_cast hC
  have notSmooth:¬Smooth (smoothnessChoice p) p:=fun ss=>hp.2.2.2.2.2 p.minFac
    (Nat.minFac_prime (by have:=hp.1;omega)) (ss.2 _ (Nat.minFac_prime (by have:=hp.1;omega)) (Nat.minFac_dvd _)) (Nat.minFac_dvd _)
  have db:=hd notSmooth
  have k2 : (y p)^2 = Real.exp (2*Real.log (y p)) := by
    simpa using ((Real.exp_nat_mul (Real.log (y p)) 2).trans (by rw [Real.exp_log yin])).symm
  have k3 : (y p)^3 = Real.exp (3*Real.log (y p)) := by
    simpa using ((Real.exp_nat_mul (Real.log (y p)) 3).trans (by rw [Real.exp_log yin])).symm
  have ab : 2*Real.log (y p)+(Real.sqrt 2+err p)*scale p = a p*scale p := by
    dsimp [a,scale];field_simp;ring
  have cb : 3*Real.log (y p)=c p*scale p := by dsimp [c,scale];field_simp
  have first : ((y p)^2)*
      (((p-1:ℕ):ℝ)/(smoothCount (p-1) (smoothnessChoice p):ℝ)) ≤
      Real.exp (max (a p) (c p)*scale p) := by
    calc
      _ ≤ Real.exp (2*Real.log (y p))*Real.exp ((Real.sqrt 2+err p)*scale p) :=
        mul_le_mul k2.le db (by positivity) (Real.exp_pos _).le
      _ = Real.exp (a p*scale p) := by rw [←Real.exp_add,ab]
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) hs.le)
  have second : (y p)^3 ≤ Real.exp (max (a p) (c p)*scale p) :=
    k3.le.trans (Real.exp_le_exp.mpr (by rw [cb];exact mul_le_mul_of_nonneg_right (le_max_right _ _) hs.le))
  calc
    _ ≤ (C:ℝ)*(2*Real.exp (max (a p) (c p)*scale p))*b p^d := by gcongr;linarith
    _ = Real.exp (z p*scale p) := by
      dsimp [z]
      rw [add_mul,add_mul]
      rw [div_mul_cancel₀ _ (by exact hs.ne'),show (d:ℝ)*(Real.log (b p)/scale p)*scale p=(d:ℝ)*Real.log (b p) by rw [mul_assoc,div_mul_cancel₀ _ (show scale p ≠0 from hs.ne')]]
      rw [Real.exp_add,Real.exp_add,Real.exp_log (by positivity : 0<2*(C:ℝ))]
      rw [Real.exp_nat_mul,Real.exp_log bin]
      ring
    _ = _:=by congr 2;ring
end ANTLocal.Ch15.SEFMachine
