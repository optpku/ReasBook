/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Definition_4_105_GaussMap
public import Mathlib.Tactic

@[expose] public noncomputable section
namespace RealQuadratic

set_option maxHeartbeats 1600000 in
lemma unit_period_pow {x : ℝ} {n k : ℕ} (hn : 0 < n)
    (hp : (Real.gaussMap^[n]) x = x)
    (hmin : ∀ j : ℕ, 0 < j → j < n → (Real.gaussMap^[j]) x ≠ x)
    (hk : 0 < k)
    (hret : (Real.gaussMap^[k]) x = x)
    (v : ℝ)
    (hv : v = ∏ i ∈ Finset.range k, (Real.gaussMap^[i+1]) x) :
    ∃ l : ℕ, 0 < l ∧ v = (∏ i : Fin n, (Real.gaussMap^[i.val]) x)^l := by
  -- Every multiple of n is a return time.
  have hblock (q : ℕ) : (Real.gaussMap^[n * q]) x = x := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, Function.iterate_add_apply, hp, ih]
  -- The remainder upon division by n is also a return time.
  have hrem : (Real.gaussMap^[k % n]) x = x := by
    calc
      (Real.gaussMap^[k % n]) x =
          (Real.gaussMap^[k % n + n * (k / n)]) x := by
            rw [Function.iterate_add_apply, hblock]
      _ = (Real.gaussMap^[k]) x := by rw [Nat.mod_add_div]
      _ = x := hret
  -- Minimality forces the remainder to vanish.
  have hz : k % n = 0 := by
    by_contra h
    exact hmin (k % n) (Nat.pos_of_ne_zero h) (Nat.mod_lt k hn) hrem
  have heq : k = n * (k / n) := by
    simpa only [hz, zero_add] using (Nat.mod_add_div k n).symm
  have hdvd : n ∣ k := ⟨k / n, heq⟩
  obtain ⟨l, hl⟩ := hdvd
  have hlpos : 0 < l := by
    by_contra h
    have hlzero : l = 0 := by omega
    rw [hlzero, Nat.mul_zero] at hl
    omega
  -- Write the orbit as a sequence indexed by natural numbers.
  let a : ℕ → ℝ := fun i => (Real.gaussMap^[i]) x
  have hshift (q i : ℕ) : a (n * q + (i + 1)) = a (i + 1) := by
    unfold a
    rw [Nat.add_comm (n * q), Function.iterate_add_apply, hblock]
  -- The products over 1,...,n and 0,...,n-1 coincide.
  have hcycle : (∏ i ∈ Finset.range n, a (i + 1)) =
      ∏ i ∈ Finset.range n, a i := by
    obtain ⟨m, hm⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    have hend : a (m + 1) = a 0 := by
      rw [← hm]
      exact hp
    rw [hm, Finset.prod_range_succ (fun i => a (i + 1)),
      Finset.prod_range_succ' a]
    simp only [hend, mul_comm]
  -- Split a product over q periods into q identical blocks.
  have hprod (q : ℕ) :
      (∏ i ∈ Finset.range (n * q), a (i + 1)) =
        (∏ i ∈ Finset.range n, a i) ^ q := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, Finset.prod_range_add, ih, pow_succ]
      have htail : (∏ i ∈ Finset.range n, a (n * q + i + 1)) =
          ∏ i ∈ Finset.range n, a i := by
        calc
          (∏ i ∈ Finset.range n, a (n * q + i + 1)) =
              ∏ i ∈ Finset.range n, a (i + 1) := by
                apply Finset.prod_congr rfl
                intro i _
                rw [Nat.add_assoc, hshift]
          _ = ∏ i ∈ Finset.range n, a i := hcycle
      rw [htail]
  -- Convert the range product into the product indexed by Fin n.
  refine ⟨l, hlpos, ?_⟩
  calc
    v = ∏ i ∈ Finset.range k, a (i + 1) := hv
    _ = ∏ i ∈ Finset.range (n * l), a (i + 1) := by rw [hl]
    _ = (∏ i ∈ Finset.range n, a i) ^ l := hprod l
    _ = (∏ i : Fin n, (Real.gaussMap^[i.val]) x) ^ l := by
      change (∏ i ∈ Finset.range n, a i) ^ l =
        (∏ i : Fin n, a i.val) ^ l
      rw [Fin.prod_univ_eq_prod_range]

end RealQuadratic
