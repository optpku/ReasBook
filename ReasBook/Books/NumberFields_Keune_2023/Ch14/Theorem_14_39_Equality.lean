/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Theorem_14_39_Fixed
public import NumberFields_Keune_2023.Ch14.Theorem_14_39_Orbits
public import NumberFields_Keune_2023.Ch14.Theorem_14_39_Measure

@[expose] public noncomputable section
universe u
open scoped NumberField Pointwise nonZeroDivisors
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FractionalIdeal
namespace NumberField.NFHasse
open NFGlobal
set_option backward.isDefEq.respectTransparency false
attribute [local instance] IsCyclic.commGroup Units.mulDistribMulActionRight
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)]
  {s : Finset (HeightOneSpectrum (𝓞 K))} {t : Finset (HeightOneSpectrum (𝓞 L))}

set_option maxHeartbeats 2400000 in
open scoped Classical in
lemma unit_index (ht : ∀ q, q ∈ t ↔ under (𝓞 K) q ∈ s)
    (hs : ∀ I : (FractionalIdeal (𝓞 K)⁰ K)ˣ, ∃ b : Kˣ, outside s I = divisor s b)
    (hu : ∀ p ∉ s, Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal)
    (Q : HeightOneSpectrum (𝓞 K) → HeightOneSpectrum (𝓞 L))
    (hQ : ∀ p, under (𝓞 K) (Q p) = p) :
    ((divisor t).ker.map (Units.map (Algebra.norm K : L →* K))).relIndex (divisor s).ker *
      Module.finrank K L =
      (∏ p ∈ s,Nat.card (MulAction.stabilizer Gal(L/K) (Q p).asIdeal)) *
        2 ^ Nat.card {v : InfinitePlace K // ¬ v.IsUnramifiedIn L} := by
  letI := onPrimes ht
  obtain ⟨σ,hσ⟩ := IsCyclic.exists_generator (α := Gal(L/K))
  obtain ⟨hx,hx'⟩ := orbit_finite ht σ hσ Q hQ
  obtain ⟨hy,hy'⟩ := orbit_infinite σ hσ
  obtain ⟨a,ha,hi,hf⟩ := infinite_basis K L (MulEquiv.refl Gal(L/K)) (fun _ _ => rfl)
  let i := (regular_enlarged t).comp (lattice a)
  have hi' : Function.Injective i := (enlarged_inj t).comp hi
  have hi0 (b) : projection t (i b) = 0 := by
    apply (show i b ∈ (projection t).ker → projection t (i b) = 0 from fun h => h)
    rw [← enlarged_exact]
    exact ⟨lattice a b,rfl⟩
  have hiG (g : Gal(L/K)) (b) :
      (rotation ht g (i b).1,(i b).2) = i (act g b) := by
    let r : Additive (𝓞 L)ˣ →+ Additive (𝓞 L)ˣ :=
      (MulDistribMulAction.toMonoidHom (𝓞 L)ˣ g).toAdditive
    have e := lattice_act a g r (ha g) b
    exact (congrArg (regular_enlarged t) e).symm
  obtain ⟨n,hn,y,hy0⟩ := lift_coordinates t
  let y' := y.prod (0 : (t → ℤ) →+ ℤ)
  have h := measure (rotation ht) σ (rotation_mul ht) (projection t) (equivariant ht)
    i hi' hi0 (infinite_index t _ hf) hiG n hn y' hy0 hx hy
    (rotation_delta ht hs hu σ hσ)
  rw [fixed_index ht hu σ hσ,← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,hx',hy'] at h
  exact h
end NumberField.NFHasse
