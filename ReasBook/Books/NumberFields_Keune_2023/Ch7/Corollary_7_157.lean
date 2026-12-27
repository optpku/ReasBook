/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.NumberTheory.RamificationInertia.Unramified
public import NumberFields_Keune_2023.Ch7.Definition_7_159

/-! # Corollary 7.76 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

namespace Ideal

universe u v w x

variable {R : Type u} {K : Type v} {L : Type w} {S : Type x}
  [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L] [FiniteDimensional K L]
  [IsAbelianGalois K L]
  [CommRing S] [Algebra R S] [Algebra S L] [IsScalarTower R S L] [IsIntegralClosure S R L]
  [MulSemiringAction Gal(L/K) S] [SMulCommClass Gal(L/K) R S]
  [Algebra.IsInvariant R S Gal(L/K)]

theorem arithFrobAt_congr_map (𝔭 : Ideal R) [𝔭.IsMaximal] [Finite (R ⧸ 𝔭)]
    (h𝔭 : Algebra.IsUnramifiedIn S 𝔭) (hp : 𝔭 ≠ ⊥) (q : Ideal S) [q.IsMaximal] [q.LiesOver 𝔭]
    [Finite (S ⧸ q)] (α : S) :
    (arithFrobAt R Gal(L/K) q : Gal(L/K)) • α - α ^ Nat.card (R ⧸ 𝔭) ∈
      𝔭.map (algebraMap R S) := by
  classical
  letI : IsDomain S := Function.Injective.isDomain (algebraMap S L)
    (IsIntegralClosure.algebraMap_injective S R L)
  letI : Module.Finite R S := IsIntegralClosure.finite R K L S
  letI : Algebra.IsIntegral R S := by apply Algebra.IsIntegral.of_finite
  letI : FaithfulSMul R S := FaithfulSMul.of_field_isFractionRing R S K L
  letI : IsDedekindDomain S := IsIntegralClosure.isDedekindDomain R K L S
  letI : Module.IsTorsionFree R S := inferInstance
  letI : Algebra.FiniteType R S := inferInstance
  let t := IsDedekindDomain.primesOverFinset 𝔭 S
  have ht (P : Ideal S) (hP : P ∈ t) : P ∈ 𝔭.primesOver S :=
    (IsDedekindDomain.mem_primesOverFinset_iff hp S).mp hP
  have hm (P : Ideal S) (hP : P ∈ t) : P.IsMaximal := by
    obtain ⟨hpr, hlo⟩ := ht P hP
    exact Ideal.IsMaximal.of_liesOver_isMaximal P 𝔭
  have hmap : 𝔭.map (algebraMap R S) = ∏ P ∈ t, id P := by
    rw [Ideal.map_algebraMap_eq_finsetProd_pow (R := S) hp]
    have ht' : (𝔭.primesOver S).toFinset = t := by
      ext P
      exact Set.mem_toFinset.trans ((IsDedekindDomain.mem_primesOverFinset_iff hp S).symm)
    rw [ht']
    refine Finset.prod_congr rfl ?_
    intro P hP
    obtain ⟨hpr, hlo⟩ := ht P hP
    haveI : P.IsMaximal := hm P hP
    haveI := h𝔭 P inferInstance inferInstance
    have hr : P.ramificationIdx R = 1 := by
      apply Ideal.ramificationIdx_eq_one_of_isUnramifiedAt (R := R) (p := P)
    rw [hr, pow_one]
    rfl
  rw [hmap, Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := t) (J := id) (by
    intro P hP Q hQ hPQ
    haveI : P.IsMaximal := hm P hP
    haveI : Q.IsMaximal := hm Q hQ
    change IsCoprime P Q
    exact Ideal.isCoprime_of_isMaximal hPQ)]
  simp only [id_eq, Submodule.mem_iInf]
  intro P hP
  obtain ⟨hpr, hlo⟩ := ht P hP
  haveI : P.IsMaximal := hm P hP
  letI : Module.Finite (R ⧸ 𝔭) (S ⧸ P) :=
    Module.Finite.of_restrictScalars_finite R (R ⧸ 𝔭) (S ⧸ P)
  letI : Finite (S ⧸ P) := by apply Module.finite_of_finite (R ⧸ 𝔭)
  have hu : 𝔭 = P.under R := Ideal.over_def P 𝔭
  have he : arithFrobAt R Gal(L/K) q = arithFrobAt R Gal(L/K) P := by
    obtain ⟨g, hg⟩ := isConj_arithFrobAt R Gal(L/K) q P
      ((Ideal.over_def q 𝔭).symm.trans hu)
    change (g : Gal(L/K)) * arithFrobAt R Gal(L/K) q =
      arithFrobAt R Gal(L/K) P * (g : Gal(L/K)) at hg
    rw [mul_comm' (g : Gal(L/K)) (arithFrobAt R Gal(L/K) q)] at hg
    exact mul_right_cancel hg
  have hc : Nat.card (R ⧸ 𝔭) = Nat.card (R ⧸ P.under R) :=
    congrArg (fun I : Ideal R => Nat.card (R ⧸ I)) hu
  rw [he, hc]
  have hf := IsArithFrobAt.arithFrobAt R Gal(L/K) P
  exact hf α

theorem frobenius_congr_map (𝔭 : Ideal R) [𝔭.IsMaximal] [Finite (R ⧸ 𝔭)]
    (h𝔭 : Algebra.IsUnramifiedIn S 𝔭) (hp : 𝔭 ≠ ⊥) (α : S) :
    (frobenius 𝔭 h𝔭 : Gal(L/K)) • α - α ^ Nat.card (R ⧸ 𝔭) ∈ 𝔭.map (algebraMap R S) := by
  classical
  letI : IsDomain S := Function.Injective.isDomain (algebraMap S L)
    (IsIntegralClosure.algebraMap_injective S R L)
  letI : Module.Finite R S := IsIntegralClosure.finite R K L S
  letI : Algebra.IsIntegral R S := by apply Algebra.IsIntegral.of_finite
  letI : FaithfulSMul R S := FaithfulSMul.of_field_isFractionRing R S K L
  letI : IsDedekindDomain S := IsIntegralClosure.isDedekindDomain R K L S
  obtain ⟨⟨Q, hQ⟩⟩ := Ideal.nonempty_primesOver (S := S) 𝔭
  obtain ⟨hpr, hlo⟩ := hQ
  haveI : Q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q 𝔭
  letI : Module.Finite (R ⧸ 𝔭) (S ⧸ Q) :=
    Module.Finite.of_restrictScalars_finite R (R ⧸ 𝔭) (S ⧸ Q)
  letI : Finite (S ⧸ Q) := by apply Module.finite_of_finite (R ⧸ 𝔭)
  rw [frobenius_eq_arithFrobAt (K := K) (L := L) 𝔭 h𝔭 Q]
  exact arithFrobAt_congr_map (K := K) (L := L) 𝔭 h𝔭 hp Q α

end Ideal
