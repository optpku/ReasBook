/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Theorem_14_39_Action
public import NumberFields_Keune_2023.Ch14.Theorem_14_39_Product

@[expose] public noncomputable section
universe u
open scoped NumberField Pointwise nonZeroDivisors
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FractionalIdeal
namespace NumberField.NFHasse
open NFGlobal InfinitePlace
set_option backward.isDefEq.respectTransparency false
attribute [local instance] IsCyclic.commGroup

variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)]
  {s : Finset (HeightOneSpectrum (𝓞 K))} {t : Finset (HeightOneSpectrum (𝓞 L))}
  (ht : ∀ q, q ∈ t ↔ under (𝓞 K) q ∈ s)
  (σ : Gal(L/K)) (hσ : ∀ g : Gal(L/K), g ∈ Subgroup.zpowers σ)

set_option maxHeartbeats 1700000 in
open scoped Classical in
include hσ in
lemma orbit_finite (Q : HeightOneSpectrum (𝓞 K) → HeightOneSpectrum (𝓞 L))
    (hQ : ∀ p, under (𝓞 K) (Q p) = p) :
    letI := onPrimes ht
    size (gap (X := t) σ) (total Gal(L/K)) = 1 ∧
    size (total (X := t) Gal(L/K)) (gap σ) =
      ∏ p ∈ s, Nat.card (MulAction.stabilizer Gal(L/K) (Q p).asIdeal) := by
  letI := onPrimes ht
  let f (q : t) : s := ⟨under (𝓞 K) q.val,(ht _).mp q.property⟩
  let r (p : s) := Nat.card (MulAction.stabilizer Gal(L/K) (Q p.val).asIdeal)
  have hf : Function.Surjective f := by
    intro p
    exact ⟨⟨Q p.val,(ht _).mpr (by rw [hQ];exact p.property)⟩,Subtype.ext (hQ p.val)⟩
  have ho (q w : t) : f q = f w ↔ ∃ g : Gal(L/K),g • q = w := by
    rw [Subtype.ext_iff]
    exact (transit (K := K) q.val w.val).trans (exists_congr fun g => ⟨fun h => Subtype.ext h,fun h => congrArg (fun z : t => z.val) h⟩)
  have he (q : t) : Nat.card (MulAction.stabilizer Gal(L/K) q) = r (f q) := by
    obtain ⟨g,hg⟩ := (transit (K := K) q.val (Q (f q).val)).mp (hQ _).symm
    have h : MulAction.stabilizer Gal(L/K) q =
        MulAction.stabilizer Gal(L/K) (Q (f q).val).asIdeal := by
      ext k
      rw [MulAction.mem_stabilizer_iff,MulAction.mem_stabilizer_iff,← hg]
      change k • q = q ↔ (k • g • q.val).asIdeal = (g • q.val).asIdeal
      rw [← HeightOneSpectrum.ext_iff,← mul_smul,mul_comm k g,mul_smul,
        (MulAction.injective g).eq_iff]
      exact Subtype.ext_iff
    exact congrArg (fun H : Subgroup Gal(L/K) => Nat.card H) h
  have h := weighted_size σ hσ f hf ho r (fun _ => Nat.card_pos) he
  exact ⟨h.1,h.2.trans (Finset.prod_coe_sort s (fun p => Nat.card
    (MulAction.stabilizer Gal(L/K) (Q p).asIdeal)))⟩

set_option maxHeartbeats 1700000 in
open scoped Classical in
include hσ in
lemma orbit_infinite :
    size (gap (X := InfinitePlace L) σ) (total Gal(L/K)) = 1 ∧
    size (total (X := InfinitePlace L) Gal(L/K)) (gap σ) =
      2 ^ Nat.card {v : InfinitePlace K // ¬ v.IsUnramifiedIn L} := by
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
  exact perm_size σ hσ p hp ho S hs
end NumberField.NFHasse
