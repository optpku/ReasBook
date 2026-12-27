/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.LinearAlgebra.FreeModule.ModN
public import Mathlib.SetTheory.Cardinal.NatCard

@[expose] public section

noncomputable section

universe u

/-- The `2`-rank of a commutative group `A`: the dimension of the quotient `A / A ^ 2` over
`ZMod 2`, namely `Module.finrank (ZMod 2) (ModN (Additive A) 2)`. For a finite commutative
group this is the number of invariant factors of `A` divisible by `2`. -/
def twoRank (A : Type u) [CommGroup A] : ℕ :=
  Module.finrank (ZMod 2) (ModN (Additive A) 2)

/-- Unfolding of `twoRank`: the `2`-rank is the `ZMod 2`-dimension of `A / A ^ 2`, that is
`Module.finrank (ZMod 2) (ModN (Additive A) 2)`. -/
theorem twoRank_def (A : Type u) [CommGroup A] :
    twoRank A = Module.finrank (ZMod 2) (ModN (Additive A) 2) := rfl

/-- The cardinality reading of the `2`-rank: for a finite commutative group `A` the order of
`A / A ^ 2` is `2 ^ twoRank A`, that is `2 ^ twoRank A = Nat.card (ModN (Additive A) 2)`. -/
theorem pow_twoRank_eq_natCard (A : Type u) [CommGroup A] [Finite A] :
    2 ^ twoRank A = Nat.card (ModN (Additive A) 2) := by
  haveI : Finite (Additive A) := ‹Finite A›
  haveI : Finite (ModN (Additive A) 2) := Quotient.finite _
  simpa only [Nat.card_zmod, twoRank] using
    (Module.natCard_eq_pow_finrank (K := ZMod 2) (V := ModN (Additive A) 2)).symm

/-- The `2`-rank is an invariant of the isomorphism class: isomorphic commutative groups have
the same `2`-rank, `twoRank A = twoRank B` for a multiplicative equivalence `A ≃* B`. -/
theorem twoRank_eq_of_mulEquiv {A B : Type u} [CommGroup A] [CommGroup B] (e : A ≃* B) :
    twoRank A = twoRank B := by
  let f : ModN (Additive A) 2 ≃+ ModN (Additive B) 2 :=
    QuotientAddGroup.equivQuotientZSMulOfEquiv e.toAdditive 2
  exact (LinearEquiv.ofBijective (f.toAddMonoidHom.toZModLinearMap 2) f.bijective).finrank_eq
