/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Theorem_14_39_Valuations
public import NumberFields_Keune_2023.Ch12.Theorem_12_46_Hilbert
public import Mathlib.Algebra.Group.Shrink

@[expose] public noncomputable section
universe u
open scoped NumberField Pointwise nonZeroDivisors
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FractionalIdeal
namespace NumberField.NFHasse
open Modulus
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Units.mulDistribMulActionRight

variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  {s : Finset (HeightOneSpectrum (𝓞 K))} {t : Finset (HeightOneSpectrum (𝓞 L))}

set_option maxHeartbeats 1600000 in
open scoped Classical in
lemma upstairs (L : Type u) [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
    (s : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ t : Finset (HeightOneSpectrum (𝓞 L)), ∀ q, q ∈ t ↔ under (𝓞 K) q ∈ s := by
  letI : Module.Finite (𝓞 K) (𝓞 L) := IsIntegralClosure.finite (𝓞 K) K L (𝓞 L)
  let B (p : HeightOneSpectrum (𝓞 K)) :=
    {q : HeightOneSpectrum (𝓞 L) | under (𝓞 K) q = p}
  have hf (p) : (B p).Finite := by
    letI := p.isMaximal
    let f (q : B p) : p.asIdeal.primesOver (𝓞 L) :=
      ⟨q.val.asIdeal,q.val.isPrime,⟨congrArg asIdeal (show under (𝓞 K) q.val = p from q.property).symm⟩⟩
    exact Set.finite_coe_iff.mp (Finite.of_injective f
      (fun _ _ h => Subtype.ext (HeightOneSpectrum.ext (congrArg Subtype.val h))))
  refine ⟨s.biUnion (fun p => (hf p).toFinset),?_⟩
  intro q
  simp [B]

lemma down_eq (g : Gal(L/K)) (q : HeightOneSpectrum (𝓞 L)) :
    under (𝓞 K) (g • q) = under (𝓞 K) q :=
  HeightOneSpectrum.ext (HeightOneSpectrum.under_smul (R := 𝓞 K) g q)

set_option maxHeartbeats 1600000 in
lemma transit (q w : HeightOneSpectrum (𝓞 L)) :
    under (𝓞 K) q = under (𝓞 K) w ↔ ∃ g : Gal(L/K), g • q = w := by
  constructor
  · intro he
    let p := under (𝓞 K) w
    letI : q.asIdeal.LiesOver p.asIdeal := ⟨congrArg asIdeal he.symm⟩
    letI : w.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
    obtain ⟨g,hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup p.asIdeal q.asIdeal w.asIdeal Gal(L/K)
    exact ⟨g,HeightOneSpectrum.ext hg⟩
  · rintro ⟨g,rfl⟩
    exact (down_eq g q).symm

set_option maxHeartbeats 1600000 in
open scoped Classical in
lemma match_outside (hs : ∀ I : (FractionalIdeal (𝓞 K)⁰ K)ˣ, ∃ b : Kˣ, outside s I = divisor s b)
    (x : Lˣ) (hinv : ∀ g : Gal(L/K), ∀ q : HeightOneSpectrum (𝓞 L), under (𝓞 K) q ∉ s →
      ord (g • q) x = ord q x) :
    ∃ b : Kˣ, ∀ q : HeightOneSpectrum (𝓞 L), under (𝓞 K) q ∉ s → ord (under (𝓞 K) q) b = ord q x := by
  choose Q hQ using NFSup.above (K := K) L
  let c := (countEquiv L (toPrincipalIdeal (𝓞 L) L x)).toAdd
  let d := c.comapDomain Q (Function.LeftInverse.injective hQ).injOn
  let I := (countEquiv K).symm (Multiplicative.ofAdd d)
  obtain ⟨b,hb⟩ := hs I
  refine ⟨b,?_⟩
  intro q hq
  let p := under (𝓞 K) q
  have he := congrArg (fun J => count K p J.val) hb
  change count K p (outside s I) = count K p (outside s (toPrincipalIdeal (𝓞 K) K b)) at he
  rw [outside_count,outside_count,if_pos hq,if_pos hq,← countEquiv_apply] at he
  simp only [I,MulEquiv.apply_symm_apply,toAdd_ofAdd,d,Finsupp.comapDomain_apply] at he
  obtain ⟨g,hg⟩ := (transit (K := K) q (Q p)).mp (hQ p).symm
  have hf := hinv g q hq
  rw [hg] at hf
  exact (show ord p b = ord (Q p) x from congrArg Multiplicative.ofAdd he.symm).trans hf

set_option maxHeartbeats 1600000 in
lemma hilbert_units [IsCyclic Gal(L/K)]
    (hs : ∀ I : (FractionalIdeal (𝓞 K)⁰ K)ˣ, ∃ b : Kˣ, outside s I = divisor s b)
    (ht : ∀ q, q ∈ t ↔ under (𝓞 K) q ∈ s)
    (hu : ∀ p ∉ s, Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal)
    (σ : Gal(L/K)) (hσ : ∀ g : Gal(L/K),g ∈ Subgroup.zpowers σ)
    (a : Lˣ) (ha : a ∈ (divisor t).ker) (hn : Algebra.norm K a.val = 1) :
    ∃ z ∈ (divisor t).ker, (σ • z) / z = a := by
  letI : CommGroup Gal(L/K) := IsCyclic.commGroup
  let G := Shrink.{0} Gal(L/K)
  let e : G ≃* Gal(L/K) := Shrink.mulEquiv
  letI : Fintype G := Fintype.ofEquiv _ e.symm.toEquiv
  letI : MulSemiringAction G L := MulSemiringAction.compHom L e.toMonoidHom
  letI : IsGaloisGroup G K L := IsGaloisGroup.of_mulEquiv e (fun _ _ => rfl)
  have hg (g : G) : g ∈ Subgroup.zpowers (e.symm σ) := by
    obtain ⟨n,hn'⟩ := Subgroup.mem_zpowers_iff.mp (hσ (e g))
    exact Subgroup.mem_zpowers_iff.mpr ⟨n,e.injective (by rw [map_zpow,e.apply_symm_apply,hn'])⟩
  have he : a ∈ (NFLocal.delta (E := L) (e.symm σ)).range := by
    rw [NFLocal.hilbert K _ hg,← NFLocal.norm_inc K]
    change NFLocal.inc K (Units.map (Algebra.norm K) a) = (1 : Lˣ)
    rw [show Units.map (Algebra.norm K) a = 1 from Units.ext hn,map_one]
  obtain ⟨x,hx'⟩ := he
  have hx : (σ • x) / x = a := by
    change (e (e.symm σ) • x) / x = a at hx'
    rwa [e.apply_symm_apply] at hx'
  have hi (g : Gal(L/K)) (q : HeightOneSpectrum (𝓞 L)) (hq : under (𝓞 K) q ∉ s) :
      ord (g • q) x = ord q x := by
    have hz (w : HeightOneSpectrum (𝓞 L)) (hw : under (𝓞 K) w ∉ s) :
        ord (σ • w) x = ord w x := by
      have he := (unit_criterion t a).mp ha (σ • w) (by rw [ht,down_eq];exact hw)
      rw [← hx,map_div,div_eq_one] at he
      exact he.symm.trans (ord_move σ w x)
    obtain ⟨n,rfl⟩ := Subgroup.mem_zpowers_iff.mp (hσ g)
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [zpow_add,zpow_one,mul_comm,mul_smul,hz _ (by rw [down_eq];exact hq),ih]
    | pred n ih =>
      rw [← hz _ (by rw [down_eq];exact hq),← mul_smul]
      rw [show σ * σ ^ (-(n:ℤ) - 1) = σ ^ (-(n:ℤ)) by
        rw [zpow_sub,zpow_one,mul_left_comm,mul_inv_cancel,mul_one]]
      exact ih
  obtain ⟨b,hb⟩ := match_outside hs x hi
  let c := Units.map (algebraMap K L).toMonoidHom b
  refine ⟨x/c,(unit_criterion t _).mpr ?_,?_⟩
  · intro q hq
    have h := mt (ht q).mpr hq
    haveI hqp : q.asIdeal.LiesOver (under (𝓞 K) q).asIdeal := ⟨rfl⟩
    change ord q (x / Units.map (algebraMap K L).toMonoidHom b) = 1
    rw [map_div,div_eq_one]
    have eq := ord_base q b
    rw [(hu _ h).ramificationIdx_eq_one hqp,pow_one,hb q h] at eq
    exact eq.symm
  · rw [smul_div',show σ • c = c from Units.ext (σ.commutes (b:K)),div_div_div_cancel_right,hx]

end NumberField.NFHasse
