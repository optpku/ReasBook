/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomIntRAM
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-! Smoothness and the source's independent SEDL trial law. Smoothness is
tested on actual integer representatives, not on an unrelated interval count.
Conditional laws below are genuine normalized rejection laws. -/
@[expose] public section
noncomputable section
open scoped ENNReal
namespace ANTLocal.SmoothRelations
attribute [local instance] Classical.propDecidable
def Smooth (y m : ℕ) : Prop := 0<m ∧ ∀ q : ℕ, q.Prime → q∣m → q≤y
def primeBase (y : ℕ) : Finset ℕ := (Finset.range (y+1)).filter Nat.Prime
def smoothCount (x y : ℕ) : ℕ := ((Finset.Icc 1 x).filter (Smooth y)).card
def smoothDensity (x y : ℕ) : ℝ≥0∞ := (smoothCount x y : ℝ≥0∞)/x
abbrev Trial (p q : ℕ) := ZMod q × ZMod q × (ZMod p)ˣ
def candidate {p q : ℕ} (γ α : (ZMod p)ˣ) (t : Trial p q) : (ZMod p)ˣ :=
  γ^t.1.val * α^t.2.1.val * t.2.2^q
def trialLaw (p q : ℕ) [NeZero p] [NeZero q] : PMF (Trial p q) :=
  PMF.uniformOfFintype (Trial p q)
def acceptedTrial {p q : ℕ} [Fact p.Prime] [NeZero q]
    (γ α : (ZMod p)ˣ) (y : ℕ) : PMF (Trial p q) :=
  PMF.ofFintype (fun t => if Smooth y (candidate γ α t).val.val then
    (Nat.card {u : Trial p q // Smooth y (candidate γ α u).val.val} : ℝ≥0∞)⁻¹
    else 0) (by exact (by
        classical
        let E := {u : Trial p q // Smooth y (candidate γ α u).val.val}
        have he : Nonempty E := by
          let t : Trial p q := (0,0,1)
          refine ⟨⟨t, ?_⟩⟩
          have ht : candidate γ α t = 1 := by simp [candidate, t]
          rw [ht]
          change Smooth y (1 : ZMod p).val
          rw [ZMod.val_one'' (Fact.out : p.Prime).ne_one]
          refine ⟨by decide, ?_⟩
          intro d hd hv
          have he := Nat.dvd_one.mp hv
          exact (hd.ne_one he).elim
        letI : Nonempty E := he
        have hpos : Fintype.card E ≠ 0 := Fintype.card_ne_zero
        simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        rw [← Fintype.card_subtype]
        change (Fintype.card E : ℝ≥0∞) * (Nat.card E : ℝ≥0∞)⁻¹ = 1
        rw [Nat.card_eq_fintype_card]
        exact ENNReal.mul_inv_cancel (by exact_mod_cast hpos) (by simp)))
def sedlExponent (x y : ℝ) : ℝ :=
  max (Real.log x/Real.log y*Real.log (Real.log x)+2*Real.log y) (3*Real.log y)
def quadraticSieveExponent (x y : ℝ) : ℝ :=
  max ((1/4:ℝ)*(Real.log x/Real.log y)*Real.log (Real.log x)+Real.log y) (3*Real.log y)
def subexpScale (n : ℕ) : ℝ := Real.sqrt (Real.log n * Real.log (Real.log n))
def DLSuccess {p : ℕ} (γ α : (ZMod p)ˣ) (bound : ℕ) (out : List ℤ) : Prop :=
  ∃ e : ℕ, e<bound ∧ γ^e=α ∧ out=[1,(e:ℤ)]
def DLAttempt {p : ℕ} (γ α : (ZMod p)ˣ) (bound : ℕ) (out : List ℤ) : Prop :=
  out=[0] ∨ DLSuccess γ α bound out
end ANTLocal.SmoothRelations
