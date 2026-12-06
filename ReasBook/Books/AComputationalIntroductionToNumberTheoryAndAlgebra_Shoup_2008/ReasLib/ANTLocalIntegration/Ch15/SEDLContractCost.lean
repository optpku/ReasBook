/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLOptimalCost
import Mathlib.Tactic
@[expose] public section
noncomputable section
open Filter
open scoped Topology ENNReal
namespace ANTLocal.Ch15.SEDLOptimalCost
open ANTLocal.SmoothRelations ANTLocal.SEDL ANTLocal.RandomIntRAM

theorem count_pos (n y : ℕ) (hn:0<n) : 0<smoothCount n y := by
  classical
  apply Finset.card_pos.mpr
  refine ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_refl _,hn⟩,by refine ⟨by decide,?_⟩;intro q hq hd;exact False.elim (hq.ne_one (Nat.dvd_one.mp hd))⟩⟩

theorem extended_bound (C d : ℕ) (hC : 0<C) (ε : ℝ) (he : 0<ε) :
    ∀ᶠ p : ℕ in atTop, p.Prime →
      (C:ℝ≥0∞)*(((primeBase (smoothnessChoice p)).card:ℝ≥0∞)^2 /
        smoothDensity (p-1) (smoothnessChoice p)+
        ((primeBase (smoothnessChoice p)).card:ℝ≥0∞)^3)*
        (ANTLocal.IntRAM.bitLength (p:ℤ):ℝ≥0∞)^d ≤
      ENNReal.ofReal (Real.exp ((2*Real.sqrt 2+ε)*subexpScale p)) := by
  filter_upwards [real_bound C d hC ε he] with p h hp
  have npos:0<p-1:=by have:=hp.two_le;omega
  have cpos:0<(smoothCount (p-1) (smoothnessChoice p):ℝ):=by exact_mod_cast count_pos (p-1) (smoothnessChoice p) npos
  have ef:=ENNReal.ofReal_le_ofReal (h hp)
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_div_of_pos cpos] at ef
  rw [ENNReal.ofReal_pow (show (0:ℝ) ≤ (primeBase (smoothnessChoice p)).card from Nat.cast_nonneg _) 2,
    ENNReal.ofReal_pow (show (0:ℝ) ≤ (primeBase (smoothnessChoice p)).card from Nat.cast_nonneg _) 3,
    ENNReal.ofReal_pow (show (0:ℝ) ≤ ANTLocal.IntRAM.bitLength (p:ℤ) from Nat.cast_nonneg _) d] at ef
  simp only [ENNReal.ofReal_natCast] at ef
  unfold smoothDensity
  rw [div_eq_mul_inv,ENNReal.inv_div (Or.inl (by simp)) (Or.inl (by exact_mod_cast npos.ne'))]
  exact ef

/-- Extract the complete optimal time bound from a verified implementation
contract. The actual finite program still has to establish Implements. -/
theorem time_of_implements (code : RandomIntRAM.Program) (hc : Implements code)
    (ε : ℝ) (he : 0<ε) :
    ∃ N : ℕ, ∀ p q : ℕ, N≤p → ∀ hp : p.Prime, ∀ hq : q.Prime,
      letI : Fact p.Prime:=⟨hp⟩
      letI : Fact q.Prime:=⟨hq⟩
      q∣p-1 → ¬q^2∣p-1 → ∀ γ α : (ZMod p)ˣ,
      orderOf γ=q → α∈Subgroup.zpowers γ →
      expectedTime code noOracles (input q (smoothnessChoice p) γ α) ≤
        ENNReal.ofReal (Real.exp ((2*Real.sqrt 2+ε)*subexpScale p)) := by
  obtain ⟨C,d,sC,sD,cp,h⟩:=hc
  have all:= (extended_bound C d cp ε he).and
    (RoundedSmoothness.cutoff_eventually_ge_two.and OptimalSmoothDensity.cutoff_lt_input)
  obtain ⟨N,hN⟩:=Filter.eventually_atTop.mp all
  refine ⟨N,?_⟩
  intro p q hnp hp hq
  letI : Fact p.Prime:=⟨hp⟩
  letI : Fact q.Prime:=⟨hq⟩
  intro hdiv hs γ α hg ha
  obtain ⟨cost,yge,ylt⟩:=hN p hnp
  exact (h p q hp hq hdiv hs γ α hg ha (smoothnessChoice p) yge ylt).1.2.2.1.trans (cost hp)
end ANTLocal.Ch15.SEDLOptimalCost
end
