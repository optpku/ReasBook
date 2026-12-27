/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Lemma_15_80
public import NumberFields_Keune_2023.Ch13.Theorem_13_116
public import NumberFields_Keune_2023.Ch20.Proposition_20_66_CompletionProduct
public import NumberFields_Keune_2023.Ch20.Remark_20_54_IdeleExtension
public import NumberFields_Keune_2023.Ch20.Notation_20_22
public import NumberFields_Keune_2023.Ch20.Theorem_20_42_IdealMap
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

noncomputable section
open scoped NumberField nonZeroDivisors BigOperators WithZero IsMulCommutative
open IsDedekindDomain Filter Topology
universe u

namespace NumberField.IdeleNormDescent
open Modulus AdeleDescent
set_option backward.isDefEq.respectTransparency false

variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [FiniteDimensional K L]

set_option maxHeartbeats 1650000 in
/-- The residue formula determines the Frobenius element since the prime is
unramified. In particular the kernel theorem for coprime ideals applies. -/
theorem artin_of_residue [IsAbelianGalois K L] (m : Modulus K)
    (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K))
    (hφ : m.IsFor L φ) (hφsurj : Function.Surjective φ)
    (hfrob : ∀ (p : FinPl K), Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal →
      ∀ q : Ideal.primesOver p.asIdeal (𝓞 L), ∀ x : 𝓞 L, ∃ y : 𝓞 L,
        (y : L) = φ (HeightOneSpectrum.primeIdealUnit K (R := 𝓞 K) p) (x : L) ∧
        y - x ^ Ideal.absNorm p.asIdeal ∈ q.val) : m.IsArtinMapFor L φ := by
  classical
  refine ⟨hφ,hφsurj,?_⟩
  intro p hp
  letI : Module.Finite (𝓞 K) (𝓞 L) := IsIntegralClosure.finite (𝓞 K) K L (𝓞 L)
  let Q : Ideal.primesOver p.asIdeal (𝓞 L) := Classical.choice (Ideal.nonempty_primesOver p.asIdeal)
  letI : Finite (𝓞 L ⧸ Q.val) := Ring.HasFiniteQuotients.finiteQuotient
    (Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot Q.val)
  letI : PerfectField p.asIdeal.ResidueField := by
    letI : Finite ((𝓞 K) ⧸ p.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient p.ne_bot
    letI : Field ((𝓞 K) ⧸ p.asIdeal) := Ideal.Quotient.field p.asIdeal
    letI : Finite p.asIdeal.ResidueField :=
      Finite.of_surjective _ p.asIdeal.bijective_algebraMap_quotient_residueField.surjective
    infer_instance
  let σ := φ (HeightOneSpectrum.primeIdealUnit K p)
  have hσ : IsArithFrobAt (𝓞 K) σ Q.val := by
    intro x
    obtain ⟨y,hy,hm⟩ := hfrob p hp Q x
    change σ • x - x ^ Nat.card (𝓞 K ⧸ Q.val.under (𝓞 K)) ∈ Q.val
    rw [← Q.2.2.over,show σ • x = y from RingOfIntegers.coe_injective hy.symm]
    exact hm
  have hcard : Nat.card (Q.val.inertia Gal(L/K)) = 1 :=
    (Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(L/K)) p.asIdeal Q.val).trans
      ((Ideal.ramificationIdxIn_eq_ramificationIdx p.asIdeal Q.val Gal(L/K)).trans
        (hp.ramificationIdx_eq_one (𝔓:=Q.val) inferInstance))
  have h := hσ.mul_inv_mem_inertia (IsArithFrobAt.arithFrobAt (𝓞 K) Gal(L/K) Q.val)
  rw [Subgroup.eq_bot_of_card_eq _ hcard,Subgroup.mem_bot] at h
  rw [generalizedFrobenius_eq_arithFrobAt K L p Q]
  exact congrArg Abelianization.of (mul_inv_eq_one.mp h)

/-- Canonical local norm on finite components. -/
def finNorm (p : FinPl K) (q : FinPl L) [q.asIdeal.LiesOver p.asIdeal] :
    (q.adicCompletion L)ˣ →* (p.adicCompletion K)ˣ :=
  letI := (finMap p q).toAlgebra
  Units.map (Algebra.norm (p.adicCompletion K))

section Finite
variable (p : FinPl K) (q : FinPl L) [q.asIdeal.LiesOver p.asIdeal]
@[implicit_reducible]
def finAlg : Algebra (p.adicCompletion K) (q.adicCompletion L) :=
  (finMap p q).toAlgebra
attribute [local instance] finAlg
theorem finSMul : ContinuousSMul (p.adicCompletion K) (q.adicCompletion L) :=
  ⟨((finMap_spec p q).1.comp continuous_fst).mul continuous_snd⟩
theorem finTower : IsScalarTower K (p.adicCompletion K) (q.adicCompletion L) :=
  IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply K L (q.adicCompletion L)]
    exact ((finMap_spec p q).2 a).symm

attribute [local instance] finSMul finTower

lemma norm_ord (a : (q.adicCompletion L)ˣ) :
    NFUnram.ord p (finNorm p q a) = (NFUnram.ord q a) ^ q.asIdeal.inertiaDeg (𝓞 K) :=
  NFUnram.norm_order p q a

set_option maxHeartbeats 1650000 in
lemma norm_mem_unit (a : (q.adicCompletion L)ˣ) :
    Valued.v (finNorm p q a).val = 1 ↔ Valued.v a.val = 1 := by
  letI : Module.Finite (𝓞 K) (𝓞 L) := IsIntegralClosure.finite (𝓞 K) K L (𝓞 L)
  have hf := q.asIdeal.inertiaDeg_pos (𝓞 K)
  have he := congrArg Multiplicative.toAdd (norm_ord p q a)
  rw [toAdd_pow,Int.nsmul_eq_mul] at he
  change - WithZero.log (Valued.v (finNorm p q a).val) =
    (q.asIdeal.inertiaDeg (𝓞 K) : ℤ) * (-WithZero.log (Valued.v a.val)) at he
  have eq1 {F : Type u} [Field F] [Valued F ℤᵐ⁰] (z : Fˣ) :
      Valued.v z.val = 1 ↔ -WithZero.log (Valued.v z.val) = 0 := by
    rw [neg_eq_zero]
    constructor
    · intro e; rw [e,WithZero.log_one]
    · intro h
      rw [← WithZero.exp_log (show Valued.v z.val ≠ 0 from (map_ne_zero _).mpr z.ne_zero),h,WithZero.exp_zero]
  rw [eq1,eq1 a,he,mul_eq_zero]
  exact or_iff_right (Int.natCast_ne_zero.mpr hf.ne')

lemma continuous_finNorm : Continuous (finNorm p q) :=
  Units.continuous_map (NFLocal.norm_cont p q)

lemma local_unram [IsAbelianGalois K L] (hp : Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal)
    (a : (p.adicCompletion K)ˣ) (ha : Valued.v a.val = 1) : a ∈ (finNorm p q).range := by
  letI := NFLocalRay.local_finite p q
  apply (isUnramifiedIn_iff_completionUnits_le_normGroup p q).mp hp
  rw [← HeightOneSpectrum.adicValuation_eq_zero_iff K p,HeightOneSpectrum.adicValuation,ha,
    WithZero.log_one,neg_zero]

lemma local_deep [IsAbelianGalois K L] (θ : (p.adicCompletion K)ˣ →* Gal(L/K))
    (hθ : IsFiniteArtinAt p θ) : θ.ker = (finNorm p q).range :=
  ker_of_isFiniteArtinAt (𝔮:=q) θ hθ

end Finite

set_option maxHeartbeats 1650000 in
/-- Pick a common ray level, enlarging the finite part at the finitely
many exceptional primes and imposing positivity at all real places. -/
theorem norm_level [IsAbelianGalois K L] (m : Modulus K)
    (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K)) (hφ : m.IsArtinMapFor L φ) :
    ∃ n : Modulus K, m ≤ n ∧ n.IsArtinMapFor L φ ∧ n.infinitePart = Set.univ ∧
      ∀ (p : FinPl K) (q : FinPl L) [hq : q.asIdeal.LiesOver p.asIdeal] (a : (p.adicCompletion K)ˣ),
        Valued.v a.val = 1 →
        (0 < n.finiteExponent p → Valued.v (a.val - 1) ≤ WithZero.exp (-(n.finiteExponent p : ℤ))) →
        a ∈ (finNorm p q).range := by
  classical
  have hex (p : FinPl K) : ∃ t : ℕ, 0 < t ∧
      ∀ (q : FinPl L) [hq : q.asIdeal.LiesOver p.asIdeal], localRayUnits p t ≤ (finNorm p q).range := by
    obtain ⟨θ,hθ⟩ := NFIndex.exists_symbol L p
    obtain ⟨w,P,ψ,hw,h,_⟩ := id hθ
    exact ⟨P.t,P.ht,fun q _ => h.trans (local_deep p q θ hθ).le⟩
  choose t ht hu using hex
  have hfinite : {p : FinPl K | 0 < m.finiteExponent p}.Finite := by
    apply (Ideal.finite_factors (show m.finitePart ≠ 0 from m.finitePart_ne_bot)).subset
    intro p hp
    exact (Associates.count_ne_zero_iff_dvd m.finitePart_ne_bot p.irreducible).mp (Nat.ne_of_gt hp)
  let s := hfinite.toFinset
  let n : Modulus K := ⟨m.finitePart * ∏ p ∈ s, p.asIdeal ^ t p,
    mul_ne_zero m.finitePart_ne_bot
      (Finset.prod_ne_zero_iff.mpr fun p _ => pow_ne_zero _ p.ne_bot),Set.univ⟩
  have hmn : m ≤ n := ⟨dvd_mul_right _ _,Set.subset_univ _⟩
  have hn : n.IsArtinMapFor L φ :=
    ⟨⟨fun p hp => (hφ.1.1 p hp).trans hmn.1,
      (Subgroup.map_mono (oneModSubgroup_antitone_of_le hmn)).trans hφ.1.2⟩,hφ.2⟩
  refine ⟨n,hmn,hn,rfl,?_⟩
  intro p q hq a hunit hclose
  by_cases hp : 0 < m.finiteExponent p
  · have hs : p ∈ s := hfinite.mem_toFinset.mpr hp
    have hle : t p ≤ n.finiteExponent p := (NFIndex.power_bound n p _).mp
      (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun r : FinPl K => r.asIdeal ^ t r) hs) _)
    apply hu p q
    rw [mem_localRayUnits_iff_of_pos p (ht p)]
    exact (hclose ((ht p).trans_le hle)).trans (WithZero.exp_le_exp.mpr (by omega))
  · exact local_unram p q (by
      by_contra h
      exact hp ((m.finiteExponent_pos_iff_dvd p).mpr (hφ.1.1 p h))) a hunit

open InfinitePlace.Completion

def archNorm (v : InfinitePlace K) (w : InfinitePlace L) [w.1.LiesOver v.1] :
    w.Completionˣ →* v.Completionˣ :=
  letI := (LiesOver.completionMap (v := v) (w := w)).toAlgebra
  Units.map (Algebra.norm v.Completion)

set_option maxHeartbeats 1650000 in
/-- Positive real elements and arbitrary nonzero complex elements have
roots of every positive order in their own completion. -/
lemma arch_root (v : InfinitePlace K) (x : v.Completionˣ)
    (hx : ∀ hv : v.IsReal, 0 < extensionEmbeddingOfIsReal hv x.val)
    (d : ℕ) (hd : 0 < d) : ∃ b : v.Completionˣ, b ^ d = x := by
  have hex : ∃ y : v.Completion, y^d = x.val := by
    rcases v.isReal_or_isComplex with h|h
    · let e := ringEquivRealOfIsReal h
      have hp : 0 < e x.val := hx h
      refine ⟨e.symm ((e x.val)^((d : ℝ)⁻¹)),e.injective ?_⟩
      rw [map_pow,e.apply_symm_apply,← Real.rpow_mul_natCast hp.le,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd.ne'),Real.rpow_one]
    · let e := ringEquivComplexOfIsComplex h
      obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (e x.val) hd
      exact ⟨e.symm z,e.injective (by rw [map_pow,e.apply_symm_apply,hz])⟩
  obtain ⟨y,hy⟩ := hex
  have hy0 : y ≠ 0 := by
    intro h
    exact x.ne_zero (by rw [← hy,h,zero_pow hd.ne'])
  exact ⟨Units.mk0 y hy0,Units.ext (by rw [Units.val_pow_eq_pow_val];exact hy)⟩

set_option maxHeartbeats 1650000 in
open scoped NumberField.LiesOver in
lemma local_inf (v : InfinitePlace K) (w : InfinitePlace L)
    [w.1.LiesOver v.1] (x : v.Completionˣ)
    (hx : ∀ hv : v.IsReal, 0 < extensionEmbeddingOfIsReal hv x.val) :
    x ∈ (archNorm v w).range := by
  have h : 1 < ‖((WithAbs.toAbs v.1 ((2 : ℕ) : K) : WithAbs v.1) : v.Completion)‖ := by
    rw [InfinitePlace.Completion.norm_coe]
    change 1 < v ((2 : ℕ) : K)
    rw [v.map_natCast]
    norm_num
  letI : NontriviallyNormedField v.Completion := ⟨⟨_,h⟩⟩
  letI : IsScalarTower K L w.Completion := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hd : DenseRange (algebraMap L w.Completion) := by
    apply (denseRange_coe w).mono
    rintro _ ⟨a,rfl⟩
    exact ⟨WithAbs.equiv w.1 a,rfl⟩
  letI := NumberField.HeightOneSpectrum.finiteDimensional_of_dense_global_image (K:=K)
    (E:=v.Completion) hd
  obtain ⟨y,hy⟩ := arch_root v x hx (Module.finrank v.Completion w.Completion) Module.finrank_pos
  refine ⟨Units.map (algebraMap v.Completion w.Completion).toMonoidHom y, Units.ext ?_⟩
  change Algebra.norm v.Completion (algebraMap v.Completion w.Completion y.val) = x.val
  rw [Algebra.norm_algebraMap,← Units.val_pow_eq_pow_val,hy]

set_option maxHeartbeats 1650000 in
/-- Lift a tuple through fiberwise products. On each fiber only one
component is needed. -/
theorem glue {I J : Type*} {A : I → Type*} {B : J → Type*}
    [∀ i, CommGroup (A i)] [∀ j, CommGroup (B j)] (R : I → J → Prop)
    (cover : ∀ i, ∃ j, R i j) (below : ∀ j, ∃! i, R i j)
    (F : ∀ i, (j : {j // R i j}) → B j.val →* A i) (x : ∀ i, A i)
    (hx : ∀ i (j : {j // R i j}), x i ∈ (F i j).range) :
    ∃ b : ∀ j, B j, (∀ i, ∏ᶠ j, F i j (b j.val) = x i) ∧
      ∀ i (j : {j // R i j}), b j.val = 1 ∨ F i j (b j.val) = x i := by
  classical
  have hloc (i : I) : ∃ c : ∀ j : {j // R i j}, B j.val,
      (∏ᶠ j, F i j (c j) = x i) ∧ ∀ j, c j = 1 ∨ F i j (c j) = x i := by
    obtain ⟨v,hv⟩ := cover i
    let u : {j // R i j} := ⟨v,hv⟩
    obtain ⟨a,ha⟩ := hx i u
    let c : ∀ j : {j // R i j}, B j.val := Function.update (fun _ => 1) u a
    refine ⟨c,?_,?_⟩
    · rw [finprod_eq_single _ u (fun j hj => by simp [c,Function.update_of_ne hj])]
      simpa [c] using ha
    · intro j
      by_cases hj : j = u
      · subst j; exact Or.inr (by simpa [c] using ha)
      · exact Or.inl (Function.update_of_ne hj _ _)
  choose c hc hs using hloc
  let b (j : J) := c (below j).exists.choose ⟨j,(below j).exists.choose_spec⟩
  have hb (i : I) (j : {j // R i j}) : b j.val = c i j := by
    have h := (below j.val).unique (below j.val).exists.choose_spec j.property
    rcases j with ⟨j,hj⟩
    change (below j).exists.choose = i at h
    subst i
    rfl
  refine ⟨b,fun i => ?_,fun i j => ?_⟩
  · exact (finprod_congr (fun j => congrArg (F i j) (hb i j))).trans (hc i)
  · rw [hb i j]
    exact hs i j

abbrev Fiber (p : FinPl K) (L : Type u) [Field L] [NumberField L] [Algebra K L] :=
  {q : FinPl L // q.asIdeal.LiesOver p.asIdeal}

theorem finite_fiber (p : FinPl K) (L : Type u) [Field L] [NumberField L] [Algebra K L] :
    Finite (Fiber p L) :=
  Finite.of_injective (fun q : Fiber p L => (⟨q.val.asIdeal,q.val.isPrime,q.property⟩ :
    Ideal.primesOver p.asIdeal (𝓞 L))) (fun _ _ h => Subtype.ext (HeightOneSpectrum.ext
      (congrArg Subtype.val h)))

theorem above_fin (L : Type u) [Field L] [NumberField L] [Algebra K L] (p : FinPl K) :
    ∃ q : FinPl L, q.asIdeal.LiesOver p.asIdeal := by
  obtain ⟨q,rfl⟩ := surj_under K L p
  exact ⟨q,over_fin K q⟩

theorem below_fin (K : Type u) [Field K] [NumberField K] [Algebra K L] (q : FinPl L) :
    ∃! p : FinPl K, q.asIdeal.LiesOver p.asIdeal :=
  ⟨q.under (𝓞 K),over_fin K q,fun _ h => HeightOneSpectrum.ext h.over⟩

theorem above_inf (L : Type u) [Field L] [NumberField L] [Algebra K L] (v : InfinitePlace K) :
    ∃ w : InfinitePlace L, w.1.LiesOver v.1 := by
  obtain ⟨w,rfl⟩ := InfinitePlace.comap_surjective (K:=L) v
  exact ⟨w,over_inf K w⟩

theorem below_inf (K : Type u) [Field K] [NumberField K] [Algebra K L] (w : InfinitePlace L) :
    ∃! v : InfinitePlace K, w.1.LiesOver v.1 :=
  ⟨w.comap (algebraMap K L),over_inf K w,fun v h =>
    (InfinitePlace.LiesOver.comap_eq w v).symm⟩

lemma exponent_induce (m : Modulus K) (p : FinPl K) (q : FinPl L)
    (h : q.asIdeal.LiesOver p.asIdeal) :
    0 < (m.induce L).finiteExponent q ↔ 0 < m.finiteExponent p := by
  rw [finiteExponent_pos_iff_dvd,finiteExponent_pos_iff_dvd,induce_finitePart,
    Ideal.dvd_iff_le,Ideal.dvd_iff_le,Ideal.map_le_iff_le_comap]
  exact iff_of_eq (congrArg (fun I => m.finitePart ≤ I) h.over.symm)

open Multiplicative

def ordI (p : FinPl K) : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Multiplicative ℤ where
  toFun a := ofAdd (FractionalIdeal.count K p a.val)
  map_one' := by rw [Units.val_one,FractionalIdeal.count_one];rfl
  map_mul' a b := by
    rw [Units.val_mul,FractionalIdeal.count_mul K p a.ne_zero b.ne_zero]
    rfl

lemma ordI_prime (p r : FinPl K) [Decidable (r = p)] :
    ordI p (HeightOneSpectrum.primeIdealUnit K r) = if r = p then ofAdd 1 else 1 := by
  change ofAdd (FractionalIdeal.count K p (r.asIdeal : FractionalIdeal (𝓞 K)⁰ K)) = _
  rw [FractionalIdeal.count_maximal]
  split <;> rfl

set_option maxHeartbeats 1650000 in
/-- The order of the relative norm at a prime is the sum, written
multiplicatively here, of the orders weighted by residue degrees. -/
lemma ordI_relNorm (p : FinPl K) (a : (FractionalIdeal (𝓞 L)⁰ L)ˣ) :
    ordI p (relNorm K L a) =
      ∏ᶠ q : Fiber p L, ordI q.val a ^ q.val.asIdeal.inertiaDeg (𝓞 K) := by
  classical
  letI : Module.Finite (𝓞 K) (𝓞 L) := IsIntegralClosure.finite (𝓞 K) K L (𝓞 L)
  letI := finite_fiber p L
  letI := Fintype.ofFinite (Fiber p L)
  let F := (ordI p).comp (relNorm K L)
  let H : (FractionalIdeal (𝓞 L)⁰ L)ˣ →* Multiplicative ℤ :=
    { toFun x := ∏ᶠ q : Fiber p L, ordI q.val x ^ q.val.asIdeal.inertiaDeg (𝓞 K)
      map_one' := by simp
      map_mul' x y := by
        simp only [finprod_eq_prod_of_fintype, map_mul, mul_pow, Finset.prod_mul_distrib] }
  change F a = H a
  let exps := (FractionalIdeal.countEquiv L a).toAdd
  have hfac : a = ∏ᶠ q : FinPl L, HeightOneSpectrum.primeIdealUnit L q ^ exps q :=
    ((FractionalIdeal.countEquiv L).symm_apply_apply a).symm
  rw [hfac]
  refine finprod_induction (fun x => F x = H x) (by simp)
    (fun x y hx hy => by rw [map_mul,map_mul,hx,hy]) ?_
  intro r
  rw [map_zpow,map_zpow]
  apply congrArg (fun z : Multiplicative ℤ => z ^ exps r)
  let u := r.under (𝓞 K)
  letI : r.asIdeal.LiesOver u.asIdeal := over_fin K r
  have he : relNorm K L (HeightOneSpectrum.primeIdealUnit L r) =
      HeightOneSpectrum.primeIdealUnit K u ^ r.asIdeal.inertiaDeg (𝓞 K) := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,HeightOneSpectrum.coe_primeIdealUnit]
    refine (relNorm_coeIdeal K L r.asIdeal r.ne_bot).trans ?_
    rw [Ideal.relNorm_eq_pow_of_isMaximal r.asIdeal u.asIdeal,FractionalIdeal.coeIdeal_pow]
  change ordI p (relNorm K L (HeightOneSpectrum.primeIdealUnit L r)) =
    ∏ᶠ q : Fiber p L, ordI q.val (HeightOneSpectrum.primeIdealUnit L r) ^
      q.val.asIdeal.inertiaDeg (𝓞 K)
  rw [he,map_pow,ordI_prime]
  by_cases hu : u = p
  · rw [if_pos hu]
    let Q : Fiber p L := ⟨r, by rw [← hu];exact over_fin K r⟩
    rw [finprod_eq_single _ Q]
    · simp [ordI_prime,Q]
    intro q hq
    have hn : r ≠ q.val := fun e => hq (Subtype.ext e.symm)
    rw [ordI_prime,if_neg hn,one_pow]
  · rw [if_neg hu,one_pow]
    symm
    apply finprod_eq_one_of_forall_eq_one
    intro q
    have hn : r ≠ q.val := by
      intro h
      exact hu (by change r.under (𝓞 K) = p;rw [h];exact HeightOneSpectrum.ext q.property.over.symm)
    rw [ordI_prime,if_neg hn,one_pow]

set_option maxHeartbeats 1650000 in
/-- A sufficiently small neighborhood upstairs maps into the required
congruence neighborhood downstairs. -/
lemma deep_norm (p : FinPl K) (q : FinPl L) [q.asIdeal.LiesOver p.asIdeal] (t : ℕ) :
    ∃ r : ℕ, 0 < r ∧ ∀ a : (q.adicCompletion L)ˣ,
      Valued.v (a.val-1) ≤ WithZero.exp (-(r : ℤ)) →
      Valued.v ((finNorm p q a).val-1) ≤ WithZero.exp (-(t : ℤ)) := by
  let V := (fun a : (q.adicCompletion L)ˣ => (finNorm p q a).val) ⁻¹'
    NFLocalRay.closeSet p t 1
  have hvo : IsOpen V := (NFLocalRay.close_open p t 1).preimage
    (Units.continuous_val.comp (continuous_finNorm p q))
  have hv : 1 ∈ V := by
    simp only [V,Set.mem_preimage,map_one]
    exact NFLocalRay.close_self p t 1
  obtain ⟨U,hU,he⟩ := Units.isEmbedding_val₀.isInducing.isOpen_iff.mp hvo
  have h1 : (1 : q.adicCompletion L) ∈ U := (show (1 : (q.adicCompletion L)ˣ) ∈
    Units.val ⁻¹' U from he.symm ▸ hv)
  obtain ⟨γ,hγ⟩ := Valued.mem_nhds.mp (hU.mem_nhds h1)
  let v : Valuation (q.adicCompletion L) ℤᵐ⁰ := Valued.v
  let g : ℤᵐ⁰ := MonoidWithZeroHom.ValueGroup₀.embedding γ.val
  have hg : g ≠ 0 := (map_ne_zero _).mpr γ.ne_zero
  let k := WithZero.log g
  refine ⟨k.natAbs + 1,Nat.succ_pos _,fun a ha => ?_⟩
  have hv' : a ∈ V := by
    rw [← he]
    apply hγ
    rw [Set.mem_setOf_eq,v.restrict_lt_iff_lt_embedding]
    apply ha.trans_lt
    change WithZero.exp (-(↑(k.natAbs+1) : ℤ)) < g
    rw [← WithZero.exp_log hg,WithZero.exp_lt_exp]
    change -(↑(k.natAbs + 1) : ℤ) < k
    omega
  simpa only [Units.val_one,div_one] using hv'.2

set_option maxHeartbeats 1650000 in
/-- Raise the level upstairs at the finite set of places over the modulus. -/
lemma lift_level (m : Modulus K) (L : Type u) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] :
    ∃ d : Modulus L, m.induce L ≤ d ∧ d.infinitePart = Set.univ ∧
      ∀ (p : FinPl K) (q : FinPl L) [hq : q.asIdeal.LiesOver p.asIdeal],
        0 < m.finiteExponent p → ∀ a : (q.adicCompletion L)ˣ,
        Valued.v (a.val-1) ≤ WithZero.exp (-(d.finiteExponent q : ℤ)) →
        finNorm p q a ∈ localRayUnits p (m.finiteExponent p) := by
  classical
  let f := m.induce L
  have hr (q : FinPl L) : ∃ r : ℕ, 0 < r ∧
      ∀ (p : FinPl K) [hq : q.asIdeal.LiesOver p.asIdeal], 0 < m.finiteExponent p →
        ∀ a : (q.adicCompletion L)ˣ, Valued.v (a.val-1) ≤ WithZero.exp (-(r : ℤ)) →
          finNorm p q a ∈ localRayUnits p (m.finiteExponent p) := by
    let p := q.under (𝓞 K)
    letI : q.asIdeal.LiesOver p.asIdeal := over_fin K q
    obtain ⟨r,hr,h⟩ := deep_norm p q (m.finiteExponent p)
    refine ⟨r,hr,?_⟩
    intro v hv hp a ha
    have he : v = p := HeightOneSpectrum.ext hv.over
    subst v
    exact (mem_localRayUnits_iff_of_pos p hp _).mpr (h a ha)
  choose r hr hu using hr
  have hfinite : {q : FinPl L | 0 < f.finiteExponent q}.Finite := by
    apply (Ideal.finite_factors (show f.finitePart ≠ 0 from f.finitePart_ne_bot)).subset
    intro q hq
    exact (Associates.count_ne_zero_iff_dvd f.finitePart_ne_bot q.irreducible).mp (Nat.ne_of_gt hq)
  let s := hfinite.toFinset
  let d : Modulus L := ⟨f.finitePart * ∏ q ∈ s, q.asIdeal ^ r q,
    mul_ne_zero f.finitePart_ne_bot
      (Finset.prod_ne_zero_iff.mpr fun q _ => pow_ne_zero _ q.ne_bot),Set.univ⟩
  refine ⟨d,⟨dvd_mul_right _ _,Set.subset_univ _⟩,rfl,?_⟩
  intro p q hq hp a ha
  have hs : q ∈ s := hfinite.mem_toFinset.mpr ((exponent_induce m p q hq).mpr hp)
  have hle : r q ≤ d.finiteExponent q := (NFIndex.power_bound d q _).mp
    (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun v : FinPl L => v.asIdeal ^ r v) hs) _)
  exact hu q p hp a (ha.trans (WithZero.exp_le_exp.mpr (by omega)))

set_option maxHeartbeats 1650000 in
/-- A tuple of local units with order zero at all finite places defines
an idèle by assembling both the tuple and its inverse. -/
lemma assemble (a : ∀ q : FinPl L, (q.adicCompletion L)ˣ) (b : ∀ w : InfinitePlace L, w.Completionˣ)
    (ha : ∀ q, Valued.v (a q).val = 1) :
    ∃ y : IdeleGroup L, (∀ q, y.val.2 q = (a q).val) ∧ ∀ w, y.val.1 w = (b w).val := by
  let f : FiniteAdeleRing (𝓞 L) L := ⟨fun q => (a q).val,Eventually.of_forall fun q => by
    change Valued.v (a q).val ≤ 1
    rw [ha]⟩
  let g : FiniteAdeleRing (𝓞 L) L := ⟨fun q => ((a q)⁻¹).val,Eventually.of_forall fun q => by
    change Valued.v ((a q)⁻¹).val ≤ 1
    rw [Units.val_inv_eq_inv_val,map_inv₀,ha,inv_one]⟩
  let x : AdeleRing (𝓞 L) L := (fun w => (b w).val,f)
  let z : AdeleRing (𝓞 L) L := (fun w => ((b w)⁻¹).val,g)
  have hx : x*z = 1 := Prod.ext (funext fun w => (b w).val_inv)
    (DFunLike.ext _ _ fun q => (a q).val_inv)
  exact ⟨⟨x,z,hx,(mul_comm z x).trans hx⟩,fun _ => rfl,fun _ => rfl⟩

set_option maxHeartbeats 1650000 in
lemma arch_norm_positive (v : InfinitePlace K) (w : InfinitePlace L)
    [w.1.LiesOver v.1] (x : w.Completionˣ)
    (hx : ∀ hw : w.IsReal, 0 < extensionEmbeddingOfIsReal hw x.val) :
    archNorm v w x ∈ infiniteRayUnits v := by
  obtain ⟨a,ha⟩ := arch_root w x hx 2 (by decide)
  intro hv
  rw [← ha,map_pow,Units.val_pow_eq_pow_val,map_pow]
  exact sq_pos_of_ne_zero ((map_ne_zero _).mpr (archNorm v w a).ne_zero)

end NumberField.IdeleNormDescent
