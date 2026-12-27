/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Theorem_14_39_InfiniteBasis
public import NumberFields_Keune_2023.Ch14.Theorem_14_39_Descent

@[expose] public noncomputable section
universe u
open scoped NumberField Pointwise nonZeroDivisors
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FractionalIdeal
namespace NumberField.NFHasse
open NFGlobal
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Units.mulDistribMulActionRight

variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  {s : Finset (HeightOneSpectrum (𝓞 K))} {t : Finset (HeightOneSpectrum (𝓞 L))}
  (ht : ∀ q, q ∈ t ↔ under (𝓞 K) q ∈ s)

@[implicit_reducible]
def onPrimes (ht : ∀ q, q ∈ t ↔ under (𝓞 K) q ∈ s) : MulAction Gal(L/K) t where
  smul g q := ⟨g • q.val,(ht _).mpr (by rw [down_eq];exact (ht _).mp q.property)⟩
  one_smul q := Subtype.ext (one_smul _ _)
  mul_smul g h q := Subtype.ext (mul_smul g h q.val)

def rotation (ht : ∀ q, q ∈ t ↔ under (𝓞 K) q ∈ s) (g : Gal(L/K)) :
    Additive (divisor t).ker →+ Additive (divisor t).ker :=
  (((Units.map g.toMonoidHom).comp (divisor t).ker.subtype).codRestrict (divisor t).ker
    (fun a => (unit_criterion _ _).mpr (by
      intro q hq
      have hn : g⁻¹ • q ∉ t := by rw [ht,down_eq];exact mt (ht q).mpr hq
      have he := ord_move g (g⁻¹ • q) a.val
      rw [smul_inv_smul] at he
      exact he.trans ((unit_criterion t _).mp a.property _ hn)))).toAdditive

lemma rotation_mul (g h : Gal(L/K)) (a : Additive (divisor t).ker) :
    rotation ht (g*h) a = rotation ht g (rotation ht h a) := rfl

attribute [local instance] IsCyclic.commGroup in
lemma equivariant [IsCyclic Gal(L/K)] (g : Gal(L/K)) (b : Additive (divisor t).ker × ℤ) :
    letI := onPrimes ht
    projection t (rotation ht g b.1,b.2) = act g (projection t b) := by
  letI := onPrimes ht
  funext q
  have h := ord_move g (g⁻¹ • q.val) b.1.toMul.val
  rw [smul_inv_smul] at h
  exact congrArg Multiplicative.toAdd h

set_option maxHeartbeats 1600000 in
lemma rotation_sum (a : Additive (divisor t).ker) :
    ((∑ g : Gal(L/K),rotation ht g) a).toMul.val =
      Units.map (algebraMap K L).toMonoidHom (Units.map (Algebra.norm K : L →* K) a.toMul.val) := by
  apply Units.ext
  rw [AddMonoidHom.finsetSum_apply,toMul_sum]
  change (((divisor t).ker.subtype (∏ g : Gal(L/K), (rotation ht g a).toMul)) : L) = _
  rw [map_prod,Units.coe_prod]
  change (∏ g : Gal(L/K),g (a.toMul.val:L)) = algebraMap K L (Algebra.norm K (a.toMul.val:L))
  rw [Algebra.norm_eq_prod_automorphisms]

set_option maxHeartbeats 1600000 in
lemma rotation_delta [IsCyclic Gal(L/K)]
    (hs : ∀ I : (FractionalIdeal (𝓞 K)⁰ K)ˣ, ∃ b : Kˣ, outside s I = divisor s b)
    (hu : ∀ p ∉ s, Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal)
    (σ : Gal(L/K)) (hσ : ∀ g : Gal(L/K),g ∈ Subgroup.zpowers σ) :
    size (rotation ht σ - AddMonoidHom.id _) (∑ g,rotation ht g) = 1 := by
  apply AddSubgroup.relIndex_eq_one.mpr
  intro a ha
  have h := rotation_sum ht a
  rw [show (∑ g,rotation ht g) a = 0 from ha] at h
  have hn : Algebra.norm K (a.toMul.val:L) = 1 := by
    apply (algebraMap K L).injective
    rw [map_one]
    exact congrArg Units.val h.symm
  obtain ⟨z,hz,he⟩ := hilbert_units hs ht hu σ hσ a.toMul.val a.toMul.property hn
  exact ⟨Additive.ofMul (⟨z,hz⟩ : (divisor t).ker),Additive.toMul.injective (Subtype.ext he)⟩

end NumberField.NFHasse
