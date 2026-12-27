/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch7.Proposition_7_116_Coordinate
public import Mathlib.RingTheory.Filtration
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.Sylow

/-! # Theorem 7.61 · Keune, *Number Fields* -/

@[expose] public section

open scoped Pointwise

namespace NumberFieldText.Ch7
open scoped Classical in
theorem wildInertia_p_group_sylow_and_decomposition_solvable
    {R S G : Type*} [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]
    [CommRing S] [IsDedekindDomain S] [Algebra R S] [Module.Finite R S]
    [Group G] [Finite G] [MulSemiringAction G S] [IsGaloisGroup G R S]
    (p : Ideal R) [p.IsMaximal] (hp : p ≠ ⊥) (q : Ideal S) [q.IsMaximal] [q.LiesOver p]
    (ℓ : ℕ) [CharP (R ⧸ p) ℓ] :
    IsPGroup ℓ ((q ^ 2).inertia G) ∧
      (∃ P : Sylow ℓ (q.inertia G), (P : Subgroup (q.inertia G)) =
        ((q ^ 2).inertia G).subgroupOf (q.inertia G)) ∧
      IsSolvable (MulAction.stabilizer G q) := by
  classical
  letI : Field (R ⧸ p) := Ideal.Quotient.field p
  letI : Field (S ⧸ q) := Ideal.Quotient.field q
  letI : Finite (R ⧸ p) := Ring.HasFiniteQuotients.finiteQuotient hp
  haveI : Module.Finite (R ⧸ p) (S ⧸ q) := Module.Finite.of_restrictScalars_finite R _ _
  letI : Finite (S ⧸ q) := Module.finite_of_finite (R ⧸ p)
  letI : Fintype (S ⧸ q) := Fintype.ofFinite _
  letI : CharP (S ⧸ q) ℓ :=
    charP_of_injective_algebraMap (algebraMap (R ⧸ p) (S ⧸ q)).injective ℓ
  obtain ⟨d, hprime, hcard⟩ := FiniteField.card (S ⧸ q) ℓ
  haveI : Fact ℓ.Prime := ⟨hprime⟩
  letI : FaithfulSMul G S := IsGaloisGroup.faithful R
  letI : SMulCommClass G R S := IsGaloisGroup.commutes
  have hle {i j : ℕ} (hij : i ≤ j) : (q^j).inertia G ≤ (q^i).inertia G :=
    fun g hg x ↦ Ideal.pow_le_pow_right hij (hg x)
  -- Faithfulness and the Krull intersection theorem make the finite ramification filtration end.
  have hsep (g : G) (hg : ∀ i, g ∈ (q^i).inertia G) : g = 1 := by
    apply eq_of_smul_eq_smul (α := S)
    intro x
    simp only [one_smul]
    apply sub_eq_zero.mp
    have h : g • x - x ∈ ⨅ i : ℕ, q^i := Ideal.mem_iInf.mpr (fun i ↦ hg i x)
    rwa [Ideal.iInf_pow_eq_bot_of_isDomain q (Ideal.IsMaximal.ne_top inferInstance), Ideal.mem_bot] at h
  have hex (g : G) : ∃ i : ℕ, g ∈ (q^i).inertia G → g = 1 := by
    by_contra! h
    exact (h 0).2 (hsep g (fun i ↦ (h i).1))
  choose n hn using hex
  letI : Fintype G := Fintype.ofFinite G
  let N := 2 + Finset.univ.sup n
  have hN : (q^N).inertia G = ⊥ := by
    apply le_antisymm _ bot_le
    intro g hg
    have hh : n g ≤ N := by
      have := Finset.le_sup (f := n) (Finset.mem_univ g)
      dsimp [N]
      omega
    exact Subgroup.mem_bot.mpr (hn g (hle hh hg))
  -- Consecutive higher quotients have exponent dividing the residue characteristic.
  have hAdd : IsPGroup ℓ (Multiplicative (S ⧸ q)) := by
    intro g
    refine ⟨1, ?_⟩
    rw [pow_one]
    change (Multiplicative.ofAdd (g.toAdd)) ^ ℓ = 1
    rw [← ofAdd_nsmul]
    simp [nsmul_eq_mul]
  have hstep (i : ℕ) (hi : 2 ≤ i) (hnext : IsPGroup ℓ ((q^(i+1)).inertia G)) :
      IsPGroup ℓ ((q^i).inertia G) := by
    by_cases hq : q = ⊥
    · have he : q^i = q^(i+1) := by rw [hq, Ideal.bot_pow (by omega : i ≠ 0), Ideal.bot_pow (by omega : i+1 ≠ 0)]
      rwa [he]
    let v : IsDedekindDomain.HeightOneSpectrum S := ⟨q,inferInstance,hq⟩
    obtain ⟨π,hπ⟩ := v.intValuation_exists_uniformizer
    obtain ⟨f,hker⟩ := Ideal.exists_inertiaAddHom_generic (G := G) q (v := v) rfl π hπ i hi
    have hK : IsPGroup ℓ f.ker := hker ▸ hnext.comap_subtype
    have hAll : IsPGroup ℓ ((⊤ : Subgroup (Multiplicative (S ⧸ q))).comap f) :=
      (hAdd.to_subgroup _).comap_of_ker_isPGroup f hK
    rw [Subgroup.comap_top] at hAll
    exact hAll.of_equiv Subgroup.topEquiv
  have hWild : IsPGroup ℓ ((q^2).inertia G) := by
    have hN' : 2 ≤ N := by dsimp [N]; omega
    have hend : IsPGroup ℓ ((q^N).inertia G) := hN.symm ▸ IsPGroup.of_bot
    exact Nat.decreasingInduction' (fun i _ hi ih ↦ hstep i hi ih) hN' hend
  obtain ⟨f,hker⟩ : ∃ f : q.inertia G →* (S ⧸ q)ˣ,
      f.ker = ((q^2).inertia G).subgroupOf (q.inertia G) := by
    by_cases hq : q = ⊥
    · refine ⟨1, ?_⟩
      have he : q^2 = q := by simp [hq]
      simp [he]
    · let v : IsDedekindDomain.HeightOneSpectrum S := ⟨q,inferInstance,hq⟩
      obtain ⟨π,hπ⟩ := v.intValuation_exists_uniformizer
      obtain ⟨f,_,hker⟩ := Ideal.inertiaUnitsHom_generic (G := G) q (v := v) rfl π hπ
      exact ⟨f,hker⟩
  have hK : IsPGroup ℓ f.ker := hker ▸ hWild.comap_subtype
  have hn : ¬ ℓ ∣ f.ker.index := by
    rw [Subgroup.index_ker]
    intro h
    have hdvd : ℓ ∣ Nat.card ((S ⧸ q)ˣ) := dvd_trans h (Subgroup.card_subgroup_dvd_card f.range)
    rw [Nat.card_eq_fintype_card, Fintype.card_units, hcard] at hdvd
    have hpos : 0 < (d : ℕ) := d.pos
    have hdiv : ℓ ∣ ℓ ^ (d : ℕ) := dvd_pow_self _ (by omega)
    have hbad : ℓ ∣ 1 := by
      have he : ℓ^(d : ℕ) - (ℓ^(d : ℕ)-1) = 1 := by
        have := pow_pos hprime.pos (d : ℕ)
        omega
      exact he ▸ Nat.dvd_sub hdiv hdvd
    exact hprime.not_dvd_one hbad
  refine ⟨hWild, ⟨hK.toSylow hn, hker⟩, ?_⟩
  haveI : Group.IsNilpotent (↥f.ker) := hK.isNilpotent
  haveI : IsSolvable (q.inertia G) :=
    solvable_of_ker_le_range f.ker.subtype f (by simp)
  let g := Ideal.Quotient.stabilizerHom q p G
  have hcomm : IsSolvable ((S ⧸ q) ≃ₐ[R ⧸ p] (S ⧸ q)) :=
    isSolvable_of_comm (fun x y ↦ (IsCyclic.commGroup (α := ((S ⧸ q) ≃ₐ[R ⧸ p] (S ⧸ q)))).mul_comm x y)
  letI := hcomm
  apply solvable_of_ker_le_range (Subgroup.inclusion (Ideal.inertia_le_stabilizer q)) g
  rw [Ideal.Quotient.ker_stabilizerHom]
  intro a ha
  exact ⟨⟨a,ha⟩, Subtype.ext rfl⟩

end NumberFieldText.Ch7
