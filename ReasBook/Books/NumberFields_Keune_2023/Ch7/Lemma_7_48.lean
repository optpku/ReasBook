/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch7.Theorem_7_46
public import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
public import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Lemma 7.27 · Keune, *Number Fields* -/

@[expose] public section

namespace NumberFieldText.Ch7
variable {R S K L : Type*} [CommRing R] [ded : IsDedekindDomain R]
  [Field K] [Algebra R K] [frac : IsFractionRing R K]
  [Field L] [Algebra K L] [Algebra R L] [towerK : IsScalarTower R K L]
  [finiteKL : FiniteDimensional K L] [sepKL : Algebra.IsSeparable K L]
  [CommRing S] [Algebra R S] [Algebra S L] [towerS : IsScalarTower R S L]
  [integralS : IsIntegralClosure S R L]
include ded frac towerK finiteKL sepKL towerS integralS

theorem prime_dvd_discriminant_iff_basis_discr_mem
    (p : Ideal R) [p.IsMaximal] (a : Fin (Module.finrank K L) → S)
    (b : Module.Basis (Fin (Module.finrank K L)) (R ⧸ p)
      (S ⧸ p.map (algebraMap R S)))
    (hb : ∀ i, b i = Ideal.Quotient.mk _ (a i)) (d : R)
    (hd : algebraMap R K d = Algebra.discr K (fun i => algebraMap S L (a i))) :
    p ∣ Ideal.discriminant R K L ↔ d ∈ p := by
  classical
  let n := Module.finrank K L
  let q := p.map (algebraMap R S)
  let T := Algebra.intTraceAux R K L S
  let G (v : Fin n → S) : Matrix (Fin n) (Fin n) R := fun i j => T (v i * v j)
  have gram (v : Fin n → S) :
      algebraMap R K (G v).det = Algebra.discr K (fun i => algebraMap S L (v i)) := by
    rw [RingHom.map_det, Algebra.discr_def]
    congr 1
    ext i j
    exact (Algebra.map_intTraceAux (K := K) (L := L) _).trans (by rw [map_mul]; rfl)
  have descend {x y : S} (h : Ideal.Quotient.mk q x = Ideal.Quotient.mk q y) :
      Ideal.Quotient.mk p (T x) = Ideal.Quotient.mk p (T y) := by
    apply Ideal.Quotient.eq.mpr
    rw [← map_sub]
    have hm : x-y ∈ p • (⊤ : Submodule R S) := by
      rw [Ideal.smul_top_eq_map]
      exact Ideal.Quotient.eq.mp h
    refine Submodule.smul_induction_on hm (fun r hr z _ => ?_) (fun x y hx hy => ?_)
    · rw [map_smul, smul_eq_mul]
      exact p.mul_mem_right _ hr
    · rw [map_add]
      exact p.add_mem hx hy
  rw [Ideal.dvd_iff_le]
  constructor
  · intro H
    obtain ⟨r,hr,he⟩ := Ideal.exists_mem_discriminant_of_integral_family (R := R) (K := K)
      (fun i => algebraMap S L (a i)) (fun i => (IsIntegralClosure.isIntegral_iff (A := S)).2 ⟨a i,rfl⟩)
      (Fintype.card_fin _)
    exact (IsFractionRing.injective R K (he.trans hd.symm)) ▸ H hr
  · intro hdmem
    apply Ideal.span_le.mpr
    rintro r ⟨c,hc,hdisc⟩
    choose y hy using fun i => (IsIntegralClosure.isIntegral_iff (A := S)).mp (hc i)
    have hcoord (i j : Fin n) : ∃ k : R, Ideal.Quotient.mk p k = b.repr (Ideal.Quotient.mk q (y j)) i :=
      Ideal.Quotient.mk_surjective _
    choose k hk using hcoord
    let C : Matrix (Fin n) (Fin n) R := fun i j => k i j
    let u (j : Fin n) := ∑ i, C i j • a i
    have hu (j : Fin n) : Ideal.Quotient.mk q (u j) = Ideal.Quotient.mk q (y j) := by
      rw [← b.sum_repr (Ideal.Quotient.mk q (y j))]
      change Ideal.Quotient.mk q (∑ i, C i j • a i) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← hk i j, hb i]
      rfl
    have hmat : (Ideal.Quotient.mk p).mapMatrix (G u) = (Ideal.Quotient.mk p).mapMatrix (G y) := by
      ext i j
      apply descend
      rw [map_mul,map_mul,hu,hu]
    have hu' : (fun j => algebraMap S L (u j)) =
        Matrix.vecMul (fun i => algebraMap S L (a i)) (((algebraMap R K).mapMatrix C).map (algebraMap K L)) := by
      funext j
      simp only [u, map_sum, Algebra.smul_def, map_mul, Matrix.vecMul, dotProduct, Matrix.map_apply,
        RingHom.mapMatrix_apply, ← IsScalarTower.algebraMap_apply]
      apply Finset.sum_congr rfl
      intro i _
      exact mul_comm _ _
    have hdet : (G u).det = C.det ^ 2 * d := by
      apply IsFractionRing.injective R K
      rw [gram,hu', Algebra.discr_of_matrix_vecMul, map_mul,map_pow, RingHom.map_det,hd]
    have hdet' : (G y).det = r := by
      apply IsFractionRing.injective R K
      rw [gram, hdisc]
      simp only [hy]
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [← hdet',RingHom.map_det,← hmat, ← RingHom.map_det, hdet, map_mul,
      Ideal.Quotient.eq_zero_iff_mem.mpr hdmem, mul_zero]

end NumberFieldText.Ch7
