/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.ReasLib.NumberTheory.NumberField.CyclicDensity
public import NumberFields_Keune_2023.Ch8.Proposition_8_80
public import NumberFields_Keune_2023.Ch8.Corollary_8_90
public import NumberFields_Keune_2023.Ch13.Theorem_13_101_Level

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative
open IsDedekindDomain Filter Topology
namespace NumberField.Modulus.NFDensity
set_option backward.isDefEq.respectTransparency false
variable {K : Type u} [Field K] [NumberField K] (M : Modulus K)

set_option maxHeartbeats 1800000 in
lemma density_union {P Q : Set (Ideal (𝓞 K))} {a b : ℝ}
    (hPQ : Disjoint P Q) (ha : HasDirichletDensity K P a)
    (hb : HasDirichletDensity K Q b) : HasDirichletDensity K (P ∪ Q) (a+b) := by
  unfold HasDirichletDensity at ha hb ⊢
  refine (ha.add hb).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  let f : Ideal (𝓞 K) → ℝ := fun p => (Ideal.absNorm p : ℝ) ^ (-s)
  have h : Summable f := summable_inverse_absNorm_rpow K hs
  have hu : primeDirichletSeries K (P ∪ Q) s =
      primeDirichletSeries K P s + primeDirichletSeries K Q s := by
    change (∑' p : {I : Ideal (𝓞 K) // I ∈ P ∪ Q}, f p) = (∑' p : P, f p) + (∑' p : Q, f p)
    simp_rw [_root_.tsum_subtype]
    rw [Set.indicator_union_of_disjoint hPQ, (h.indicator P).tsum_add (h.indicator Q)]
  rw [hu,add_div]

lemma outside (p : Ideal (𝓞 K)) (hp : p.IsMaximal) (hn : ¬ p ∣ M.finitePart) :
    FractionalIdeal.mk0 K (⟨p,mem_nonZeroDivisors_iff_ne_zero.mpr (NeZero.ne p)⟩ :
      (Ideal (𝓞 K))⁰) ∈ M.coprimeSubgroup := by
  have hc : IsCoprime p M.finitePart := by
    apply Ideal.isCoprime_iff_sup_eq.mpr
    by_contra h
    apply hn
    exact Ideal.dvd_iff_le.mpr (le_sup_right.trans (hp.eq_of_le h le_sup_left).ge)
  exact coeIdeal_mem_coprime_of_isCoprime _ p (NeZero.ne p) hc

set_option maxHeartbeats 1800000 in
open scoped Classical in
lemma away {P Q : Set (Ideal (𝓞 K))} {a : ℝ} (ha : HasDirichletDensity K P a)
    (hp : ∀ p ∈ P, p.IsMaximal) (hq : ∀ p ∈ Q, p.IsMaximal)
    (he : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ p ∣ M.finitePart → (p ∈ P ↔ p ∈ Q)) :
    HasDirichletDensity K Q a := by
  have hb : {p : Ideal (𝓞 K) | p.IsMaximal ∧ p ∣ M.finitePart}.Finite := by
    apply ((Ideal.finite_factors M.finitePart_ne_bot).image HeightOneSpectrum.asIdeal).subset
    intro p h
    letI := h.1
    exact ⟨⟨p,h.1.isPrime,NeZero.ne p⟩,h.2,rfl⟩
  have h1 := hasDirichletDensity_zero_of_finite (P \ Q) (fun p h => hp p h.1)
    (hb.subset fun p h => ⟨hp p h.1,Classical.byContradiction fun hn => h.2 ((he p (hp p h.1) hn).mp h.1)⟩)
  have h2 := hasDirichletDensity_zero_of_finite (Q \ P) (fun p h => hq p h.1)
    (hb.subset fun p h => ⟨hq p h.1,Classical.byContradiction fun hn => h.2 ((he p (hq p h.1) hn).mpr h.1)⟩)
  have h3 := CyclicCount.density_diff K (show P \ Q ⊆ P from fun _ h => h.1) ha h1
  have h4 := density_union (Set.disjoint_left.mpr fun _ h g => g.2 h.1) h3 h2
  rw [show (P \ (P \ Q)) ∪ (Q \ P) = Q by ext; simp only [Set.mem_union,Set.mem_sdiff]; tauto,
    sub_zero,add_zero] at h4
  exact h4

end NumberField.Modulus.NFDensity
