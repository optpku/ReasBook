/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Theorem_9_161_Splitting
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

@[expose] public noncomputable section
namespace NFHalf
open NFQuarter
open NumberField
open scoped NumberField Pointwise
set_option backward.isDefEq.respectTransparency false
variable {K : Type*} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
variable (m : ℤ) [Fact (Squarefree m)] [Fact (m ≠ 1)]

set_option maxHeartbeats 1800000 in
lemma classify {p N : ℕ} [hp : Fact p.Prime] [NeZero N] (hn : N = m.natAbs)
    (hm : m < 0) (χ : DirichletCharacter ℂ N) (hg : NFSign.Good χ) (ho : χ (-1) = -1)
    (h : m % 4 = 1) (hd : ¬ (p : ℤ) ∣ m) :
    (root m p → χ p = 1) ∧ (¬ root m p → χ p = -1) := by
  by_cases e : p = 2
  · subst p
    rw [root_two m h,Nat.cast_ofNat,two_val m hn hm h χ hg]
    split <;> simp_all
  have hnz : (m:ZMod p) ≠ 0 := fun h0 => hd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
  rw [root_odd m e h,prime_val m hn hm χ hg ho e]
  exact ⟨fun hs => by rw [(quadraticChar_one_iff_isSquare hnz).mpr hs,Int.cast_one],
    fun hs => by rw [quadraticChar_neg_one_iff_not_isSquare.mpr hs];simp⟩

set_option maxHeartbeats 1800000 in
lemma factor {p N : ℕ} [hp : Fact p.Prime] [NeZero N] (hn : N = m.natAbs)
    (hm : m < 0) (χ : DirichletCharacter ℂ N) (hg : NFSign.Good χ) (ho : χ (-1) = -1)
    (x : K) (hx : x ^ 2 = (m : K)) (h : m % 4 = 1) (s : ℂ) :
    ((1 - ((p ^ ((ratp p).inertiaDegIn (𝓞 K)):ℕ):ℂ)^(-s))⁻¹)^
      ((ratp p).primesOver (𝓞 K)).ncard =
      (1 - (p:ℂ)^(-s))⁻¹ * (1 - χ p * (p:ℂ)^(-s))⁻¹ := by
  have hr := ram_one (p := p) m x hx h
  have hs := split_one (p := p) m x hx h
  rcases cases_two _ _ _ (count_two K (p := p)) with ⟨he,hf,hnc⟩|⟨he,hf,hnc⟩|⟨he,hf,hnc⟩
  · have hd : (p:ℤ) ∣ m := by by_contra e;rw [hr.mpr e] at he;contradiction
    have hc : χ p = 0 := by
      apply MulChar.map_nonunit
      rw [ZMod.isUnit_iff_coprime,hp.out.coprime_iff_not_dvd,not_not,hn]
      simpa using Int.natAbs_dvd_natAbs.mpr hd
    simp [hnc,hf,hc]
  · rw [(classify m hn hm χ hg ho h (hr.mp he)).1 (hs.mp hf)]
    simp [hf,hnc,sq]
  · have hnq : ¬ root m p := fun ha => by rw [hs.mpr ha] at hf;contradiction
    rw [(classify m hn hm χ hg ho h (hr.mp he)).2 hnq,
      hf,hnc,pow_one,sq,Nat.cast_mul,Complex.natCast_mul_natCast_cpow,← mul_inv]
    congr 1
    ring

set_option maxHeartbeats 1800000 in
lemma zeta_eq {N : ℕ} [NeZero N] (hn : N = m.natAbs)
    (hm : m < 0) (χ : DirichletCharacter ℂ N) (hg : NFSign.Good χ) (ho : χ (-1) = -1)
    (x : K) (hx : x ^ 2 = (m : K)) (h : m % 4 = 1) (s : ℝ) (hs : 1 < s) :
    dedekindZeta K s = riemannZeta s * DirichletCharacter.LFunction χ s := by
  have hh : 1 < (s:ℂ).re := hs
  rw [DirichletCharacter.LFunction_eq_LSeries χ hh]
  refine (grouped K s hs).unique (((riemannZeta_eulerProduct_hasProd hh).mul
    (DirichletCharacter.LSeries_eulerProduct_hasProd χ hh)).congr_fun ?_)
  intro p
  letI : Fact p.val.Prime := ⟨p.property⟩
  exact factor (p := p.val) m hn hm χ hg ho x hx h s

open NumberField.Units NumberField.InfinitePlace Filter Topology
open scoped Real
set_option maxHeartbeats 1800000 in
lemma class_res (x : K) (hx : x ^ 2 = (m : K)) (h : m % 4 = 1) (hm : m < -3) :
    dedekindZeta_residue K = π * classNumber K / Real.sqrt (↑m.natAbs) := by
  have hr : nrRealPlaces K = 0 := by
    apply nrRealPlaces_eq_zero_iff.mpr
    refine ⟨fun w => not_isReal_iff_isComplex.mp fun hw => ?_⟩
    have hh := congrArg (embedding_of_isReal hw) hx
    rw [map_pow,map_intCast] at hh
    exact (show (m:ℝ) < 0 by exact_mod_cast (show m < 0 by omega)).not_ge (hh ▸ sq_nonneg _)
  have hc := card_add_two_mul_card_eq_rank K
  rw [hr,Algebra.IsQuadraticExtension.finrank_eq_two ℚ K] at hc
  have hd : nrComplexPlaces K = 1 := by omega
  have hi : Fintype.card (InfinitePlace K) = 1 := by
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces,hr,hd,zero_add]
  have hsub : Subsingleton (InfinitePlace K) := Fintype.card_le_one_iff_subsingleton.mp hi.le
  have hreg : regulator K = 1 := by
    haveI (w : InfinitePlace K) : IsEmpty {v : InfinitePlace K // v ≠ w} :=
      ⟨fun v => v.property (hsub.elim _ _)⟩
    letI : DecidableEq (InfinitePlace K) := fun a b => Classical.propDecidable (a = b)
    rw [regulator_eq_det',Matrix.det_isEmpty,abs_one]
  rw [dedekindZeta_residue_def,hr,hd,hreg,torsion_two m x hx h hm,field_discr m x hx h,
    Nat.cast_natAbs]
  push_cast
  ring

set_option maxHeartbeats 1800000 in
lemma class_L {N : ℕ} [NeZero N] (hn : N = m.natAbs)
    (hm : m < -3) (χ : DirichletCharacter ℂ N) (hg : NFSign.Good χ) (ho : χ (-1) = -1)
    (x : K) (hx : x ^ 2 = (m : K)) (h : m % 4 = 1) :
    (π:ℂ) * classNumber K / Real.sqrt N = DirichletCharacter.LFunction χ 1 := by
  have hχ : χ ≠ 1 := by intro he;rw [he,show (-1:ZMod N) = ((-1:(ZMod N)ˣ):ZMod N) from rfl,MulChar.one_apply_coe] at ho;norm_num at ho
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 1) (𝓝 1) := by
    simpa using (Complex.continuous_ofReal.tendsto (1:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (1:ℝ)))
  have ht' : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ht,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using (show 1 < t from ht).ne'
  have hl := (riemannZeta_residue_one.comp ht').mul
    (((DirichletCharacter.differentiable_LFunction hχ 1).continuousAt.tendsto).comp ht)
  rw [one_mul] at hl
  have hz := tendsto_sub_one_mul_dedekindZeta_nhdsGT K
  rw [class_res m x hx h hm,← hn,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast] at hz
  refine tendsto_nhds_unique hz (hl.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Function.comp_apply,zeta_eq m hn (by omega) χ hg ho x hx h t ht,mul_assoc]
end NFHalf
