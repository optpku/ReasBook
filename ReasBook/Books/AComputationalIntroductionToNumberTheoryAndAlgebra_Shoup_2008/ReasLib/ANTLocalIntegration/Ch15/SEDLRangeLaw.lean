/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLTripleDraw
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.SmoothRelations
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Nat.Size
import Mathlib.Tactic

/-! The three finite binary words accepted by the range checks encode precisely
the two exponents and one nonzero field element of a source SEDL trial. -/
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEDLSampler
open ANTLocal.SmoothRelations

def InRange (p q : ℕ) {w v : ℕ} (x : Words w v) : Prop :=
  x.1.val < q ∧ x.2.1.val < q ∧ 0 < x.2.2.val ∧ x.2.2.val < p

theorem unit_value_pos {p : ℕ} [Fact p.Prime] (h : (ZMod p)ˣ) : 0 < h.val.val := by
  by_contra! hz
  apply h.ne_zero
  rw [← ZMod.natCast_zmod_val h.val, show h.val.val = 0 by omega, Nat.cast_zero]

def decodeRange {p q w v : ℕ} [Fact p.Prime] (x : {x : Words w v // InRange p q x}) :
    Trial p q :=
  (x.val.1.val, x.val.2.1.val, Units.mk0 (x.val.2.2.val : ZMod p) (by
    intro h
    have e := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt x.property.2.2.2, ZMod.val_zero] at e
    exact (Nat.ne_of_gt x.property.2.2.1) e))

def rangeEquiv {p q w v : ℕ} [Fact p.Prime] [Fact q.Prime]
    (qfits : q ≤ 2^w) (pfits : p ≤ 2^v) : {x : Words w v // InRange p q x} ≃ Trial p q where
  toFun := decodeRange
  invFun t :=
    ⟨(⟨t.1.val, (ZMod.val_lt _).trans_le qfits⟩, ⟨t.2.1.val, (ZMod.val_lt _).trans_le qfits⟩,
      ⟨t.2.2.val.val, (ZMod.val_lt _).trans_le pfits⟩),
      ZMod.val_lt _, ZMod.val_lt _, unit_value_pos _, ZMod.val_lt _⟩
  left_inv := by
    intro x
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext
      exact ZMod.val_natCast_of_lt x.property.1
    · apply Prod.ext
      · apply Fin.ext
        exact ZMod.val_natCast_of_lt x.property.2.1
      · apply Fin.ext
        exact ZMod.val_natCast_of_lt x.property.2.2.2
  right_inv := by
    rintro ⟨u,v,h⟩
    apply Prod.ext
    · exact ZMod.natCast_zmod_val u
    · apply Prod.ext
      · exact ZMod.natCast_zmod_val v
      · exact Units.ext (ZMod.natCast_zmod_val h.val)

theorem range_card (p q w v : ℕ) [Fact p.Prime] [Fact q.Prime]
    (qfits : q ≤ 2^w) (pfits : p ≤ 2^v) :
    Nat.card {x : Words w v // InRange p q x} = q*(q*(p-1)) := by
  rw [Nat.card_congr (rangeEquiv qfits pfits)]
  simp [Trial, Nat.card_eq_fintype_card, Nat.totient_prime (Fact.out : p.Prime)]

/-- Ordinary rejection of words outside the three intervals gives exactly
the joint trial law, including independence of the two exponents and the unit. -/
theorem uniform_in_range (p q w v : ℕ) [Fact p.Prime] [Fact q.Prime]
    (qfits : q ≤ 2^w) (pfits : p ≤ 2^v) :
    let e := rangeEquiv qfits pfits
    letI : Fintype {x : Words w v // InRange p q x} := Fintype.ofEquiv _ e.symm
    letI : Nonempty {x : Words w v // InRange p q x} := e.symm.nonempty_congr.mp inferInstance
    (PMF.uniformOfFintype {x : Words w v // InRange p q x}).map e = trialLaw p q := by
  let e := rangeEquiv qfits pfits
  letI : Fintype {x : Words w v // InRange p q x} := Fintype.ofEquiv _ e.symm
  letI : Nonempty {x : Words w v // InRange p q x} := e.symm.nonempty_congr.mp inferInstance
  exact transport_uniform e

private theorem width_le (n : ℕ) (hn : 0 < n) : 2^n.size ≤ 2*n := by
  have hs := Nat.size_pos.mpr hn
  have low : 2^(n.size-1) ≤ n := Nat.lt_size.mp (by omega)
  calc 2^n.size = 2^(n.size-1)*2 := by conv_lhs => rw [show n.size = (n.size-1)+1 by omega, pow_succ]
       _ ≤ 2*n := by omega

/-- The widths encode the cutoffs themselves as well as the samples.
At least one word in sixteen passes all four comparisons, even for p=2. -/
theorem range_fraction_bound (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    Nat.card (Words q.size p.size) ≤ 16 * Nat.card {x : Words q.size p.size // InRange p q x} := by
  have qp := (Fact.out : q.Prime).two_le
  have pp := (Fact.out : p.Prime).two_le
  rw [range_card _ _ _ _ (Nat.lt_size_self q).le (Nat.lt_size_self p).le]
  have a := width_le q (by omega)
  have b : 2^p.size ≤ 4*(p-1) := (width_le p (by omega)).trans (by omega)
  simp only [Words, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
  calc _ ≤ (2*q)*((2*q)*(4*(p-1))) := Nat.mul_le_mul a (Nat.mul_le_mul a b)
       _ = _ := by ring

end ANTLocal.Ch15.SEDLSampler
