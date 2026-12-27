/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Theorem_12_59_Units
public import NumberFields_Keune_2023.Ch12.Theorem_12_59_Equivariant

@[expose] public noncomputable section
universe u v w
namespace NFGlobal
set_option backward.isDefEq.respectTransparency false

open NumberField NumberField.InfinitePlace NumberField.Units
open scoped NumberField
variable (K : Type) (L : Type v) [Field K] [Field L] [Algebra K L] [NumberField K] [NumberField L]
variable {G : Type v} [CommGroup G] [Fintype G]

variable [IsGalois K L] [FiniteDimensional K L] [Fintype Gal(L/K)] [IsCyclic Gal(L/K)]
set_option maxHeartbeats 1200000 in
lemma global_units [MulDistribMulAction G (𝓞 L)ˣ] (e : G ≃* Gal(L/K))
    (he : ∀ (g : G) (u : (𝓞 L)ˣ), ((g • u : (𝓞 L)ˣ) : L) = e g (u : L))
    (σ : G) (hσ : ∀ g : G,g ∈ Subgroup.zpowers σ) :
    Rep.FiniteCyclicGroup.herbrandQuotient (Rep.ofMulDistribMulAction G (𝓞 L)ˣ) σ =
      (Module.finrank K L : ℚ) /
        (2 : ℚ) ^ Nat.card {v : InfinitePlace K // ¬ v.IsUnramifiedIn L} := by
  classical
  letI : CommGroup Gal(L/K) := IsCyclic.commGroup
  let p (w : InfinitePlace L) := w.comap (algebraMap K L)
  let S (v : InfinitePlace K) := ¬ v.IsUnramifiedIn L
  have hp : Function.Surjective p := comap_surjective
  have ho (x y : InfinitePlace L) : p x = p y ↔ ∃ g : Gal(L/K),g • x = y :=
    (InfinitePlace.mem_orbit_iff (k := K) (w := x) (w' := y)).symm
  have hs (w : InfinitePlace L) :
      Nat.card (MulAction.stabilizer Gal(L/K) w) = if S (p w) then 2 else 1 := by
    rw [card_stabilizer]
    unfold S p
    simp only [isUnramifiedIn_comap,ite_not]
  have hg (g) : g ∈ Subgroup.zpowers (e σ) := by
    obtain ⟨s,rfl⟩ := e.surjective g
    obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp (hσ s)
    exact Subgroup.mem_zpowers_iff.mpr ⟨k,(map_zpow e σ k).symm⟩
  obtain ⟨ht,hn⟩ := perm_size (e σ) hg p hp ho S hs
  obtain ⟨a,ha,hi,hf⟩ := unit_family K L e he
  have hpos : 0 < size (total (X := InfinitePlace L) Gal(L/K)) (gap (e σ)) := by
    rw [hn];exact pow_pos (by decide) _
  have h := lattice_formula e (Rep.ofMulDistribMulAction G (𝓞 L)ˣ) σ a ha hi hf ht hpos
  have hc : Fintype.card G = Module.finrank K L := by
    rw [← Nat.card_eq_fintype_card,Nat.card_congr e.toEquiv,IsGalois.card_aut_eq_finrank]
  rw [h,hn,hc]
  simp [S]

end NFGlobal
