/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Lemma_14_13
public import Mathlib.Topology.Algebra.IsOpenUnits
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Algebra.Group.OpenMapping

@[expose] public noncomputable section
universe u v
open scoped NumberField Topology
open IsDedekindDomain Filter Set WithZero
namespace NumberField.NFHasse
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1200000 in
lemma open_range {G : Type u} {H : Type v} [CommGroup G] [TopologicalSpace G]
    [SigmaCompactSpace G] [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [BaireSpace H] (f : G →* H) (hf : Continuous f)
    [Finite (H ⧸ f.range)] : IsOpen (f.range : Set H) := by
  let q := QuotientGroup.mk' f.range
  let r := Function.surjInv (QuotientGroup.mk'_surjective f.range)
  have hr (a) : q (r a) = a := Function.surjInv_eq _ a
  let A (i : ℕ × (H ⧸ f.range)) := (fun x => r i.2 * f x) '' compactCovering G i.1
  have hc (i) : IsClosed (A i) :=
    ((isCompact_compactCovering G i.1).image (continuous_const.mul hf)).isClosed
  have hu : ⋃ i, A i = univ := by
    apply eq_univ_iff_forall.mpr
    intro x
    have he : x / r (q x) ∈ f.range := by
      apply (QuotientGroup.eq_one_iff _).mp
      change q (x / r (q x)) = 1
      rw [map_div, hr, div_self']
    obtain ⟨y,hy⟩ := he
    obtain ⟨n,hn⟩ := exists_mem_compactCovering y
    exact mem_iUnion.mpr ⟨(n,q x),y,hn,show r (q x) * f y = x by
      rw [hy,mul_comm,div_mul_cancel]⟩
  obtain ⟨i,x,hx⟩ := nonempty_interior_of_iUnion_of_closed hc hu
  apply f.range.isOpen_of_mem_nhds (g := (r i.2)⁻¹ * x)
  have h := (continuous_const.mul continuous_id : Continuous (fun z : H => r i.2 * z)).continuousAt (x := (r i.2)⁻¹ * x)
  have hm : A i ∈ 𝓝 (r i.2 * ((r i.2)⁻¹ * x)) := by
    rw [mul_inv_cancel_left]
    exact mem_interior_iff_mem_nhds.mp hx
  apply mem_of_superset (h.preimage_mem_nhds hm)
  rintro z ⟨y,_,hy⟩
  exact ⟨y,mul_left_cancel hy⟩

variable {K : Type u} [Field K] [NumberField K] (p : HeightOneSpectrum (𝓞 K))

set_option maxHeartbeats 1200000 in
lemma high_units (H : Subgroup (p.adicCompletion K)ˣ) (h : IsOpen (H : Set (p.adicCompletion K)ˣ)) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ t ≥ n, (p.adicCompletionIntegers K).higherPrincipalUnitGroup t ≤ H := by
  let E := p.adicCompletion K
  let V : Valuation E ℤᵐ⁰ := Valued.v
  have ho : IsOpen (Units.val '' (H : Set Eˣ)) :=
    IsOpenUnits.isOpenEmbedding_unitsVal.isOpenMap _ h
  have h1 : (1 : E) ∈ Units.val '' (H : Set Eˣ) := ⟨1,H.one_mem,rfl⟩
  obtain ⟨u,hu⟩ := Valued.mem_nhds.mp (ho.mem_nhds h1)
  let γ : (ℤᵐ⁰)ˣ := Units.map (MonoidWithZeroHom.ValueGroup₀.embedding
    (f := MonoidWithZeroHom.ofClass V)).toMonoidHom u
  obtain ⟨n,hn⟩ := WithZero.exists_exp_neg_natCast_lt (Units.ne_zero γ)
  refine ⟨n+1,by omega,?_⟩
  intro t ht x hx
  have hv := (Modulus.NFLocalRay.principal p t (by omega) x).mp hx
  have hl : V (x.val - 1) < γ.val :=
    lt_of_le_of_lt (hv.trans (exp_le_exp.mpr (by omega))) hn
  obtain ⟨y,hy,he⟩ := hu ((Valuation.restrict_lt_iff_lt_embedding V).mpr hl)
  exact (Units.ext he : y = x) ▸ hy
end NumberField.NFHasse
