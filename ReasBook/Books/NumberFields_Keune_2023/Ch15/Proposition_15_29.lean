/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_29_GlobalCount
public import NumberFields_Keune_2023.Ch15.Remark_15_28_NthPowerOneMod
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # Proposition 15.19 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField
open IsDedekindDomain

namespace NumberField

universe u

open Modulus NFPowersGlobal
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1600000 in
/-- For a fixed finite support containing the primes above `n`, the power
and ray-unit quotient has order `n^(2s)` once the finite exponents are
large enough. The count `s` includes every infinite place. -/
theorem natCard_nthPowerOneModQuotient {K : Type u} [Field K] [NumberField K]
    {n : ℕ} (hn : 0 < n) (hζ : (primitiveRoots n K).Nonempty)
    (S : Set (HeightOneSpectrum (𝓞 K))) (hS : S.Finite)
    (hdiv : ∀ p : HeightOneSpectrum (𝓞 K), (n : 𝓞 K) ∈ p.asIdeal → p ∈ S) :
    ∃ r : ℕ, ∀ m : Modulus K, m.infinitePart = Set.univ →
      (∀ p : HeightOneSpectrum (𝓞 K), p.asIdeal ∣ m.finitePart ↔ p ∈ S) →
      (∀ p ∈ S, r ≤ m.finiteExponent p) →
        Nat.card (Modulus.nthPowerOneModQuotient n m) =
          n ^ (2 * (S.ncard + Fintype.card (InfinitePlace K))) := by
  classical
  by_cases h1 : n = 1
  · subst n
    refine ⟨0,fun m _ _ _ => ?_⟩
    have ht : (Modulus.nthPowerSubgroup 1 : Subgroup Kˣ) = ⊤ := by
      apply top_unique
      intro a _
      exact ⟨a,Subgroup.mem_top _,pow_one _⟩
    change (nthPowerOneMod 1 m).index = _
    simp [nthPowerOneMod,ht]
  have hn' : 1 < n := by omega
  let s := hS.toFinset
  obtain ⟨r,hr,hdeep⟩ := deep s n hn hζ
  refine ⟨r,fun m hm hs ht => ?_⟩
  have ht' (p) (hp : p ∈ s) : r ≤ m.finiteExponent p :=
    ht p (hS.mem_toFinset.mp hp)
  obtain ⟨hf,hk⟩ := finite_map (S := s) (m := m) (n := n)
    (fun p hp => hr.trans (ht' p hp))
    (fun p => (hs p).trans hS.mem_toFinset.symm)
    (fun p hp => hdeep p hp _ (ht' p hp))
  rw [with_signs hn' hζ hf hk,sign_count hm,finite_count hn hζ
    (fun p h => hS.mem_toFinset.mpr (hdiv p h)),Set.ncard_eq_toFinset_card S hS]
  exact combine hn' hζ s.card

end NumberField
