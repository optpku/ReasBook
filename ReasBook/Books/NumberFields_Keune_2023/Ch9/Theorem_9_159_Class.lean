/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Theorem_9_159_Factors
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

@[expose] public noncomputable section
namespace NFQuarter
open NumberField NumberField.Units NumberField.InfinitePlace Filter Topology
open scoped NumberField Real
set_option backward.isDefEq.respectTransparency false
variable (m : ℤ) [Fact (Squarefree m)] [Fact (m ≠ 1)]
    {K : Type*} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]

set_option maxHeartbeats 1400000 in
lemma class_res (x : K) (hx : x ^ 2 = (m : K)) (h : m % 4 ≠ 1) (hm : m < -1) :
    dedekindZeta_residue K = π * classNumber K / Real.sqrt (↑(4*m).natAbs) := by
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

set_option maxHeartbeats 1400000 in
lemma class_L {N : ℕ} [NeZero N] (hn : N = (4 * m).natAbs)
    (hm : m < -1) (χ : DirichletCharacter ℂ N) (hg : NFSign.Good χ) (ho : χ (-1) = -1)
    (x : K) (hx : x ^ 2 = (m : K)) (h : m % 4 ≠ 1) :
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
end NFQuarter
