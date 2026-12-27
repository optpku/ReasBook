/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Definition_4_105_GaussMap
public import Mathlib.Algebra.ContinuedFractions.Computation.Translations
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Data.Set.Operations
public import Mathlib.Logic.Function.Iterate

@[expose] public section

noncomputable section

namespace ContinuedFraction

def digits (x : ℝ) : ℕ → ℤ := fun n ↦ ⌊(Real.gaussMap^[n]) x⌋

def IsPurelyPeriodic (a : ℕ → ℤ) : Prop := ∃ n, 0 < n ∧ Function.Periodic a n

def HasPurelyPeriodicExpansion (x : ℝ) : Prop := IsPurelyPeriodic (digits x)

def pairStep (p : ℝ × ℝ) : ℝ × ℝ := (Real.gaussMap p.1, (p.2 - (⌊p.1⌋ : ℝ))⁻¹)

/-- The zeroth digit of `x` is its floor, `digits x 0 = ⌊x⌋`. -/
theorem digits_zero (x : ℝ) : digits x 0 = ⌊x⌋ := rfl

/-- The successor digits of `x` are the floors of the iterates of the shift applied to `φ x`:
`digits x (n + 1) = ⌊φ ^ n (φ x)⌋`. -/
theorem digits_succ (x : ℝ) (n : ℕ) :
    digits x (n + 1) = ⌊(Real.gaussMap^[n]) (Real.gaussMap x)⌋ := by rw [digits,Function.iterate_succ_apply]

/-- The digit sequence of the shifted number `φ x` is the tail of the digit sequence of `x`:
`digits (φ x) n = digits x (n + 1)`. This is the shift-invariance used to move a purely periodic
expansion to its tail. -/
theorem digits_step (x : ℝ) (n : ℕ) : digits (Real.gaussMap x) n = digits x (n + 1) := (digits_succ x n).symm

/-- The defining criterion of `ContinuedFraction.IsPurelyPeriodic`: a digit sequence is purely
periodic exactly when it has a positive period. -/
theorem isPurelyPeriodic_iff (a : ℕ → ℤ) :
    IsPurelyPeriodic a ↔ ∃ n, 0 < n ∧ Function.Periodic a n := Iff.rfl

/-- The defining criterion of `ContinuedFraction.HasPurelyPeriodicExpansion`: the expansion of `x`
is purely repeating exactly when its digit sequence has a positive period. -/
theorem hasPurelyPeriodicExpansion_iff (x : ℝ) :
    HasPurelyPeriodicExpansion x ↔ ∃ n, 0 < n ∧ Function.Periodic (digits x) n := Iff.rfl

/-- A purely repeating expansion stays purely repeating after one application of the shift `φ`,
because the digit sequence of `φ x` is the tail of the digit sequence of `x`. -/
theorem HasPurelyPeriodicExpansion.step {x : ℝ} (h : HasPurelyPeriodicExpansion x) :
    HasPurelyPeriodicExpansion (Real.gaussMap x) := by
  obtain ⟨n,hn,hp⟩ := h
  refine ⟨n,hn,fun j ↦ ?_⟩
  rw [digits_step,digits_step]
  convert hp (j+1) using 2
  omega

/-- The first component of the pair map is the shift, `(pairStep p).1 = φ p.1`. -/
theorem pairStep_fst (p : ℝ × ℝ) : (pairStep p).1 = Real.gaussMap p.1 := rfl

theorem pairStep_snd (p : ℝ × ℝ) : (pairStep p).2 = (p.2 - (⌊p.1⌋ : ℝ))⁻¹ := rfl

theorem injOn_pairStep : Set.InjOn pairStep {p : ℝ × ℝ | 1 < p.1 ∧ -1 < p.2 ∧ p.2 < 0} := by
  rintro ⟨x,y⟩ hx ⟨u,v⟩ hu h
  obtain ⟨_,hy0,hy1⟩ := hx
  obtain ⟨_,hv0,hv1⟩ := hu
  have he : (y-(⌊x⌋:ℝ))⁻¹ = (v-(⌊u⌋:ℝ))⁻¹ := congrArg Prod.snd h
  have he' := inv_injective he
  have h₁ : (⌊x⌋:ℝ)<(⌊u⌋:ℝ)+1 := by linarith
  have h₂ : (⌊u⌋:ℝ)<(⌊x⌋:ℝ)+1 := by linarith
  have h₁' : ⌊x⌋<⌊u⌋+1 := by exact_mod_cast h₁
  have h₂' : ⌊u⌋<⌊x⌋+1 := by exact_mod_cast h₂
  have hf : ⌊x⌋=⌊u⌋ := by omega
  have hxy : (x-(⌊x⌋:ℝ))⁻¹=(u-(⌊u⌋:ℝ))⁻¹ := congrArg Prod.fst h
  have hz := inv_injective hxy
  rw [hf] at hz he'
  exact Prod.ext (by linarith) (by linarith)

theorem of_s_get?_eq_some_digits {x : ℝ} (hx : Irrational x) (n : ℕ) :
    (GenContFract.of x).s.get? n = some ⟨1, (digits x (n + 1) : ℝ)⟩ := by
  have stream (j : ℕ) : GenContFract.IntFractPair.stream x j=
      some (GenContFract.IntFractPair.of ((Real.gaussMap^[j]) x)) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      apply GenContFract.IntFractPair.stream_succ_of_some ih
      intro h
      apply hx.gaussMap_iterate j
      refine ⟨⌊(Real.gaussMap^[j]) x⌋,?_⟩
      push_cast
      exact (sub_eq_zero.mp h).symm
  exact GenContFract.get?_of_eq_some_of_succ_get?_intFractPair_stream (stream (n+1))

end ContinuedFraction
