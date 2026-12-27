/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.ContinuedFractions.ConvergentsEquiv
public import Mathlib.Algebra.ContinuedFractions.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

noncomputable section

open GenContFract Filter
open scoped Topology

namespace ContinuedFraction

def ofDigits (a : ℕ → ℤ) : GenContFract ℝ :=
  ⟨(a 0 : ℝ), Stream'.Seq.ofStream fun n ↦ (⟨1, (a (n + 1) : ℝ)⟩ : Pair ℝ)⟩

/-- Head-term projection of `ContinuedFraction.ofDigits`: the integer part of `⟨a₀, a₁, a₂, …⟩`
is the first digit, `(ofDigits a).h = a 0`. -/
@[simp]
theorem ofDigits_h (a : ℕ → ℤ) : (ofDigits a).h = (a 0 : ℝ) := rfl

@[simp]
theorem ofDigits_s (a : ℕ → ℤ) :
    (ofDigits a).s = Stream'.Seq.ofStream (fun n ↦ (⟨1, (a (n + 1) : ℝ)⟩ : Pair ℝ)) := rfl

noncomputable def cfValue (a : ℕ → ℤ) : ℝ :=
  Filter.limUnder Filter.atTop fun n ↦ (ofDigits a).convs n

/-- Unfolding of `ContinuedFraction.cfValue`: `⟨a₀, a₁, a₂, …⟩` is the limit of the convergents
`⟨a₀, …, aₙ⟩ = (ofDigits a).convs n` along `Filter.atTop`. Downstream items should rewrite with
this lemma instead of unfolding `cfValue`. -/
theorem cfValue_def (a : ℕ → ℤ) :
    cfValue a = Filter.limUnder Filter.atTop (fun n ↦ (ofDigits a).convs n) := rfl

private def shift (a : ℕ → ℤ) (n : ℕ) := a (n+1)

private abbrev Regular (a : ℕ → ℤ) := ∀ n, 0 < a (n+1)

private lemma shift_regular {a : ℕ → ℤ} (h : Regular a) : Regular (shift a) := fun n ↦ h (n+1)

private def truncate (a : ℕ → ℤ) (n : ℕ) := (ofDigits a).convs' n

private lemma truncate_zero (a : ℕ → ℤ) : truncate a 0=(a 0:ℝ) := by simp [truncate,GenContFract.convs',ofDigits,GenContFract.convs'Aux]

private lemma truncate_succ (a : ℕ → ℤ) (n : ℕ) :
    truncate a (n+1)=(a 0:ℝ)+(truncate (shift a) n)⁻¹ := by
  change (a 0:ℝ)+1/((a 1:ℝ)+_)=_
  rw [one_div]; rfl

private lemma truncate_eq_convs (a : ℕ → ℤ) (ha : Regular a) (n : ℕ) :
    truncate a n=(ofDigits a).convs n := by
  apply (GenContFract.convs_eq_convs' ?_).symm
  intro gp j hj he
  change some (⟨1,(a (j+1):ℝ)⟩ : GenContFract.Pair ℝ)=some gp at he
  cases he
  exact ⟨by norm_num,by change (0:ℝ)<(a (j+1):ℝ); exact_mod_cast ha j⟩

private lemma head_le_truncate (a : ℕ → ℤ) (ha : Regular a) (n : ℕ) : (a 0:ℝ) ≤ truncate a n := by
  induction n generalizing a with
  | zero => rw [truncate_zero]
  | succ n ih =>
    rw [truncate_succ]
    have hh := ih (shift a) (shift_regular ha)
    have hp : (0:ℝ)<a 1 := by exact_mod_cast ha 0
    have hp' : 0 < truncate (shift a) n := hp.trans_le hh
    linarith [inv_pos.mpr hp']

private lemma one_le_shift_truncate (a : ℕ → ℤ) (ha : Regular a) (n : ℕ) :
    1 ≤ truncate (shift a) n := by
  have h : (1:ℤ) ≤ a 1 := ha 0
  exact (show (1:ℝ) ≤ (shift a 0:ℝ) by exact_mod_cast h).trans
    (head_le_truncate _ (shift_regular ha) n)

private lemma two_steps_contract (a x y : ℝ) (ha : 1 ≤ a) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    4*|(a+x⁻¹)⁻¹-(a+y⁻¹)⁻¹| ≤ |x-y| := by
  have hx' : 0 < x := by linarith
  have hy' : 0 < y := by linarith
  have hdx : 0 < a*x+1 := by positivity
  have hdy : 0 < a*y+1 := by positivity
  have he : (a+x⁻¹)⁻¹-(a+y⁻¹)⁻¹=(x-y)/((a*x+1)*(a*y+1)) := by
    have hx₀ : 0 < a+x⁻¹ := by positivity
    have hy₀ : 0 < a+y⁻¹ := by positivity
    field_simp; ring
  rw [he,abs_div,abs_of_pos (mul_pos hdx hdy),mul_div_assoc',div_le_iff₀ (mul_pos hdx hdy)]
  have ha₁ := mul_le_mul_of_nonneg_right ha hx'.le
  have ha₂ := mul_le_mul_of_nonneg_right ha hy'.le
  have hd := mul_le_mul (show 2 ≤ a*x+1 by linarith) (show 2 ≤ a*y+1 by linarith)
    (by norm_num : (0:ℝ) ≤ 2) hdx.le
  nlinarith only [mul_nonneg (abs_nonneg (x-y)) (sub_nonneg.mpr hd)]

private lemma truncate_step_bound (a : ℕ → ℤ) (ha : Regular a) (n : ℕ) :
    dist (truncate a n) (truncate a (n+1)) ≤ 2*(1/2:ℝ)^n := by
  induction n using Nat.twoStepInduction generalizing a with
  | zero =>
    rw [truncate_succ,truncate_zero,Real.dist_eq,sub_add_cancel_left,abs_neg]
    have h := one_le_shift_truncate a ha 0
    rw [abs_of_nonneg (by positivity)]
    have := inv_anti₀ (by norm_num : (0:ℝ)<1) h
    norm_num at this ⊢; linarith
  | one =>
    rw [truncate_succ a 1,truncate_succ a 0,Real.dist_eq,add_sub_add_left_eq_sub]
    have hx := one_le_shift_truncate a ha 0
    have hy := one_le_shift_truncate a ha 1
    have hx' := inv_anti₀ (by norm_num : (0:ℝ)<1) hx
    have hy' := inv_anti₀ (by norm_num : (0:ℝ)<1) hy
    rw [abs_le]; norm_num at *; constructor <;> linarith [inv_nonneg.mpr (show 0 ≤ truncate (shift a) 0 by linarith),inv_nonneg.mpr (show 0 ≤ truncate (shift a) 1 by linarith)]
  | more n ih _ =>
    have hprev := ih (shift (shift a)) (shift_regular (shift_regular ha))
    have hc := two_steps_contract (shift a 0:ℝ) _ _ (by exact_mod_cast (show (1:ℤ)≤a 1 from ha 0))
      (one_le_shift_truncate _ (shift_regular ha) n) (one_le_shift_truncate _ (shift_regular ha) (n+1))
    simp only [Real.dist_eq] at hprev ⊢
    rw [truncate_succ a (n+1),truncate_succ a (n+2),add_sub_add_left_eq_sub,truncate_succ _ n,truncate_succ _ (n+1),pow_succ,pow_succ]
    linarith

theorem tendsto_convs_cfValue (a : ℕ → ℤ) (ha : ∀ n : ℕ, 0 < a (n + 1)) :
    Filter.Tendsto (fun n ↦ (ofDigits a).convs n) Filter.atTop (𝓝 (cfValue a)) := by
  have h : CauchySeq (truncate a) := cauchySeq_of_le_geometric (1/2) 2 (by norm_num)
    (truncate_step_bound a ha)
  have eq : truncate a = (ofDigits a).convs := funext (truncate_eq_convs a ha)
  rw [eq] at h
  exact h.tendsto_limUnder

theorem cfValue_eq_iff (a : ℕ → ℤ) (ha : ∀ n : ℕ, 0 < a (n + 1)) (x : ℝ) :
    cfValue a = x ↔ Filter.Tendsto (fun n ↦ (ofDigits a).convs n) Filter.atTop (𝓝 x) := by
  exact ⟨fun h ↦ h ▸ tendsto_convs_cfValue a ha,
    fun h ↦ tendsto_nhds_unique (tendsto_convs_cfValue a ha) h⟩

theorem cfValue_tail (a : ℕ → ℤ) (ha : ∀ n : ℕ, 0 < a (n + 1)) :
    cfValue a = (a 0 : ℝ) + (cfValue fun n ↦ a (n + 1))⁻¹ := by
  let s := shift a
  have hs := tendsto_convs_cfValue s (shift_regular ha)
  have ht : Tendsto (truncate s) atTop (𝓝 (cfValue s)) := by
    simpa only [show truncate s=(ofDigits s).convs from funext (truncate_eq_convs s (shift_regular ha))] using hs
  have hpos : 1 ≤ cfValue s := ge_of_tendsto' ht (one_le_shift_truncate a ha)
  have lim := (tendsto_const_nhds (x:=(a 0:ℝ))).add (ht.inv₀ (by linarith))
  have all := (tendsto_convs_cfValue a ha).comp (tendsto_add_atTop_nat 1)
  apply tendsto_nhds_unique all
  exact lim.congr fun j ↦ (truncate_succ a j).symm.trans (truncate_eq_convs a ha (j+1))

theorem one_lt_cfValue_tail (a : ℕ → ℤ) (ha : ∀ n : ℕ, 0 < a (n + 1)) :
    1 < cfValue fun n ↦ a (n + 1) := by
  have ht := tendsto_convs_cfValue (shift (shift a)) (shift_regular (shift_regular ha))
  have hg : 1 ≤ cfValue (shift (shift a)) := ge_of_tendsto' ht fun n ↦ by
    rw [←truncate_eq_convs _ (shift_regular (shift_regular ha))]
    exact one_le_shift_truncate _ (shift_regular ha) n
  change 1 < cfValue (shift a)
  rw [cfValue_tail _ (shift_regular ha)]
  change 1 < (a 1:ℝ)+(cfValue (shift (shift a)))⁻¹
  have h1 : (1:ℝ) ≤ a 1 := by exact_mod_cast (show (1:ℤ) ≤ a 1 from ha 0)
  linarith [inv_pos.mpr (show 0 < cfValue (shift (shift a)) by linarith)]

theorem cfValue_mem_Ioo (a : ℕ → ℤ) (ha : ∀ n : ℕ, 0 < a (n + 1)) :
    cfValue a ∈ Set.Ioo (a 0 : ℝ) ((a 0 : ℝ) + 1) := by
  have ht := one_lt_cfValue_tail a ha
  rw [cfValue_tail a ha]
  exact ⟨lt_add_of_pos_right _ (inv_pos.mpr (by linarith)),add_lt_add_right (inv_lt_one_of_one_lt₀ ht) _⟩

end ContinuedFraction
