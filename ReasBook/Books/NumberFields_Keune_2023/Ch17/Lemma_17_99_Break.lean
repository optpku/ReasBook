/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Lemma_17_98
public import NumberFields_Keune_2023.Ch17.Lemma_17_107_PsiRatio
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public noncomputable section
universe u
open scoped BigOperators
open IsLocalRing NumberFieldText.Ch17
namespace NumberField.Ramification.NormSteps
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation
local notation "O[" K "]" => Valuation.valuationSubring (v₀ K)
local notation "P[" K "]" => maximalIdeal O[K]

open Set Filter Topology

set_option maxHeartbeats 1500000 in
lemma one_break (f : ℝ → ℝ) (a b t : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hl : ∀ y ≤ t, f y = a * (y - t) + t)
    (hr : ∀ y ≥ t, f y = b * (y - t) + t) (x : ℝ) :
    derivWithin f (Ici x) x / derivWithin f (Iic x) x = if x = t then b/a else 1 := by
  have hd (c : ℝ) : HasDerivAt (fun y : ℝ => c * (y - t) + t) c x := by
    simpa only [mul_one] using ((((hasDerivAt_id' x).sub_const t).const_mul c).add_const t)
  rcases lt_trichotomy x t with h|h|h
  · have d : HasDerivAt f a x :=
      (hd a).congr_of_eventuallyEq (eventually_of_mem (gt_mem_nhds h) fun y hy => hl y (le_of_lt hy))
    rw [d.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _),
      d.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic _),div_self ha, if_neg h.ne]
  · subst x
    have d : HasDerivWithinAt f b (Ici t) t :=
      (hd b).hasDerivWithinAt.congr_of_mem hr self_mem_Ici
    have e : HasDerivWithinAt f a (Iic t) t :=
      (hd a).hasDerivWithinAt.congr_of_mem hl self_mem_Iic
    rw [d.derivWithin (uniqueDiffWithinAt_Ici _), e.derivWithin (uniqueDiffWithinAt_Iic _),if_pos rfl]
  · have d : HasDerivAt f b x :=
      (hd b).congr_of_eventuallyEq (eventually_of_mem (lt_mem_nhds h) fun y hy => hr y (le_of_lt hy))
    rw [d.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _),
      d.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic _),div_self hb, if_neg h.ne']

variable (F E : Type u) [Field F] [Field E] [Algebra F E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [(v₀ F).HasExtension (v₀ E)]
    [FiniteDimensional F E] [IsGalois F E]
variable (ℓ : ℕ) (hℓ : ℓ.Prime) (hd : Module.finrank F E = ℓ)
  (t : ℤ) (ht : IsChainJump (ramificationFiltration F E) t)

set_option maxHeartbeats 1500000 in
include hℓ hd ht in
lemma derivative [IsCyclic Gal(E/F)] (i : ℤ) :
    let f := psi (herbrandPhiHomeomorph F E)
    derivWithin f (Ici (i:ℝ)) i / derivWithin f (Iic (i:ℝ)) i =
      if i = t then (ℓ : ℝ) else 1 := by
  let f := psi (herbrandPhiHomeomorph F E)
  have h := inverse_herbrand_cyclic_prime F E ℓ hℓ hd t ht
  have hn : (ℓ:ℝ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  by_cases ht' : t = -1
  · subst t
    obtain ⟨hl,hr⟩ := h.2.1 rfl
    have he := one_break f (1/(ℓ:ℝ)) 1 (-1) (one_div_ne_zero hn) one_ne_zero
      (fun y hy => by simpa [f, sub_eq_add_neg] using hl y hy)
      (fun y hy => by rw [show f y = y from hr y hy]; ring) i
    have heq : (i:ℝ) = -1 ↔ i = -1 := by norm_cast
    simpa only [one_div,inv_inv,heq] using he
  have ht0 := ht.1
  obtain ⟨hl,hr⟩ := h.2.2 (by omega)
  simpa only [div_one,Int.cast_inj] using
    (one_break f 1 (ℓ:ℝ) t one_ne_zero hn
      (fun y hy => by rw [show f y = y from hl y hy]; ring) hr i)

end NumberField.Ramification.NormSteps
