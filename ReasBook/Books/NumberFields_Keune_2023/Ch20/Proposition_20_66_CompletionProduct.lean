/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch10.Assumption_10_109
public import NumberFields_Keune_2023.Ch10.Proposition_10_111
public import NumberFields_Keune_2023.Ch20.Lemma_20_40
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public section

open scoped NumberField Topology WithZero
open IsDedekindDomain Filter
noncomputable section
universe u

namespace NumberField.AdeleDescent

set_option backward.isDefEq.respectTransparency false

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]

abbrev FinPl (K : Type u) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)
abbrev Arch (K : Type u) [Field K] [NumberField K] := ∀ w : InfinitePlace K, w.Completion
abbrev Nonarch (K : Type u) [Field K] [NumberField K] := ∀ p : FinPl K, p.adicCompletion K
abbrev All (K : Type u) [Field K] [NumberField K] := Arch K × Nonarch K

set_option maxHeartbeats 1100000 in
/-- Diagonal elements are dense for the product topology, which is weaker
than the restricted product topology on the adèles. -/
theorem dense_diag (K : Type u) [Field K] [NumberField K] :
    DenseRange (algebraMap K (All K)) := by
  rintro ⟨a,b⟩
  rw [mem_closure_iff]
  intro U hU hu
  obtain ⟨A,B,hA,hB,ha,hb,hs⟩ := isOpen_prod_iff.mp hU a b hu
  obtain ⟨V,hV,hVA⟩ := isOpen_pi_iff'.mp hA a ha
  obtain ⟨S,F,hF,hFB⟩ := isOpen_pi_iff.mp hB b hb
  obtain ⟨x,hx,hy⟩ := Modulus.exists_mixed_approx K S F V (fun p hp => (hF p hp).1)
    (fun p hp => ⟨_,(hF p hp).2⟩) (fun v => (hV v).1) (fun v => ⟨_,(hV v).2⟩)
  refine ⟨algebraMap K (All K) x,hs ⟨?_,?_⟩,x,rfl⟩
  · exact hVA (fun v _ => hy v)
  · exact hFB (fun p hp => hx p hp)

section Ext
variable [Algebra K L]

/-- All nonzero primes have a prime over them. -/
theorem surj_under (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] : Function.Surjective (fun q : FinPl L => q.under (𝓞 K)) := by
  intro p
  obtain ⟨Q,hQ,hq⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S:=𝓞 L) p.asIdeal
  exact ⟨⟨Q,hQ.isPrime,Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot Q⟩,HeightOneSpectrum.ext hq.over.symm⟩

set_option maxHeartbeats 1100000 in
/-- Only finitely many places lie over any one finite place. -/
theorem cofinite_under (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] :
    Tendsto (fun q : FinPl L => q.under (𝓞 K)) cofinite cofinite := by
  apply Tendsto.cofinite_of_finite_preimage_singleton
  intro p
  apply ((IsDedekindDomain.primesOver_finite p.asIdeal (𝓞 L)).preimage
    (f:=fun q : FinPl L => q.asIdeal)
    (fun _ _ _ _ h => HeightOneSpectrum.ext h)).subset
  intro q hq
  change q.under (𝓞 K) = p at hq
  subst p
  exact ⟨q.isPrime,⟨rfl⟩⟩

/-- Choose the canonical map given by continuity and agreement on the base field. -/
def finMap (p : FinPl K) (q : FinPl L) [q.asIdeal.LiesOver p.asIdeal] :
    p.adicCompletion K →+* q.adicCompletion L :=
  (NumberField.HeightOneSpectrum.exists_injective_adicCompletionMap p q).choose

theorem finMap_spec (p : FinPl K) (q : FinPl L) [q.asIdeal.LiesOver p.asIdeal] :
    Continuous (finMap p q) ∧ ∀ a : K,
      finMap p q (algebraMap K (p.adicCompletion K) a) =
        algebraMap L (q.adicCompletion L) (algebraMap K L a) :=
  (NumberField.HeightOneSpectrum.exists_injective_adicCompletionMap p q).choose_spec.2

lemma closed_map_field {A B : Type*} [NontriviallyNormedField A] [CompleteSpace A]
    [Field B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B] (f : A →+* B)
    (h : Continuous f) : Topology.IsClosedEmbedding f := by
  letI : Algebra A B := f.toAlgebra
  letI : ContinuousSMul A B := ⟨(h.comp continuous_fst).mul continuous_snd⟩
  exact LinearMap.isClosedEmbedding_of_injective (f:=Algebra.linearMap A B)
    (LinearMap.ker_eq_bot.mpr f.injective)

set_option maxHeartbeats 1100000 in
theorem finMap_mem (p : FinPl K) (q : FinPl L) [q.asIdeal.LiesOver p.asIdeal]
    (x : p.adicCompletion K) :
    finMap p q x ∈ q.adicCompletionIntegers L ↔ x ∈ p.adicCompletionIntegers K := by
  letI : Algebra (p.adicCompletion K) (q.adicCompletion L) := (finMap p q).toAlgebra
  letI : ContinuousSMul (p.adicCompletion K) (q.adicCompletion L) :=
    ⟨((finMap_spec p q).1.comp continuous_fst).mul continuous_snd⟩
  letI : IsScalarTower K (p.adicCompletion K) (q.adicCompletion L) :=
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [IsScalarTower.algebraMap_apply K L (q.adicCompletion L)]
      exact ((finMap_spec p q).2 a).symm
  have he : p.asIdeal.ramificationIdx' q.asIdeal ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver q.asIdeal p.ne_bot
  rw [HeightOneSpectrum.mem_adicCompletionIntegers,HeightOneSpectrum.mem_adicCompletionIntegers]
  change Valued.v (algebraMap (p.adicCompletion K) (q.adicCompletion L) x) ≤ 1 ↔ _
  rw [NumberField.HeightOneSpectrum.completion_valuation_pow p q]
  exact pow_le_one_iff_of_nonneg zero_le he

theorem over_fin (K : Type u) [Field K] [NumberField K] [Algebra K L] (q : FinPl L) :
    q.asIdeal.LiesOver (q.under (𝓞 K)).asIdeal := ⟨rfl⟩
theorem over_inf (K : Type u) [Field K] [NumberField K] [Algebra K L] (w : InfinitePlace L) :
    w.1.LiesOver (w.comap (algebraMap K L)).1 := ⟨by ext x; rfl⟩

attribute [local instance] over_fin over_inf

def fullMap (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] : All K →+* All L :=
  ((RingHom.pi (fun w : InfinitePlace L => (LiesOver.completionMap
    (w:=w) (v:=w.comap (algebraMap K L))).comp
    (Pi.evalRingHom _ (w.comap (algebraMap K L))))).comp (RingHom.fst _ _)).prod
  ((RingHom.pi (fun q : FinPl L => (finMap (q.under (𝓞 K)) q).comp
    (Pi.evalRingHom _ (q.under (𝓞 K))))).comp (RingHom.snd _ _))

theorem fullMap_continuous : Continuous (fullMap K L) :=
  (continuous_pi fun w : InfinitePlace L => (LiesOver.continuous_completionMap (w:=w) (v:=w.comap (algebraMap K L))).comp
    ((continuous_apply (w.comap (algebraMap K L))).comp continuous_fst)).prodMk
  (continuous_pi fun q : FinPl L => (finMap_spec (q.under (𝓞 K)) q).1.comp
    ((continuous_apply (q.under (𝓞 K))).comp continuous_snd))

open scoped NumberField.LiesOver in
theorem fullMap_diag (x : K) : fullMap K L (algebraMap K (All K) x) =
    algebraMap L (All L) (algebraMap K L x) := by
  refine Prod.ext (funext fun w => ?_) (funext fun q => (finMap_spec (q.under (𝓞 K)) q).2 x)
  let v := w.comap (algebraMap K L)
  letI : w.1.LiesOver v.1 := over_inf K w
  change algebraMap v.Completion w.Completion (algebraMap K v.Completion x) =
    algebraMap L w.Completion (algebraMap K L x)
  rw [← IsScalarTower.algebraMap_apply K v.Completion w.Completion]
  rfl

lemma recover_limit {A B X : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {F : Filter X} [F.NeBot] {j : A → B} (hj : Topology.IsClosedEmbedding j)
    (f : X → A) {y : B} (h : Tendsto (fun a => j (f a)) F (𝓝 y)) :
    ∃ x : A, Tendsto f F (𝓝 x) := by
  obtain ⟨b,rfl⟩ := hj.isClosed_range.mem_of_tendsto h (Eventually.of_forall fun a => ⟨f a,rfl⟩)
  exact ⟨b,hj.isInducing.tendsto_nhds_iff.mpr h⟩

set_option maxHeartbeats 1100000 in
lemma closed_inf (v : InfinitePlace K) (w : InfinitePlace L) [w.1.LiesOver v.1] :
    Topology.IsClosedEmbedding (LiesOver.completionMap (w:=w) (v:=v)) := by
  have h : 1 < ‖((WithAbs.toAbs v.1 ((2 : ℕ) : K) : WithAbs v.1) : v.Completion)‖ := by
    rw [InfinitePlace.Completion.norm_coe]
    change 1 < v ((2 : ℕ) : K)
    rw [v.map_natCast]
    norm_num
  letI : NontriviallyNormedField v.Completion := ⟨⟨_,h⟩⟩
  exact closed_map_field _ LiesOver.continuous_completionMap

lemma closed_fin (p : FinPl K) (q : FinPl L) [q.asIdeal.LiesOver p.asIdeal] :
    Topology.IsClosedEmbedding (finMap p q) := by
  letI := Valued.toNontriviallyNormedField (p.adicCompletion K) ℤᵐ⁰
  exact closed_map_field _ (finMap_spec p q).1

set_option maxHeartbeats 1100000 in
/-- The unrestricted product of local embeddings has closed image. Recover
each limit by choosing one place above the given place in the base. -/
theorem isClosed_range_fullMap (K L : Type u) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] : IsClosed (Set.range (fullMap K L)) := by
  classical
  apply isClosed_of_closure_subset
  intro y hy
  let F := comap (fullMap K L) (𝓝 y)
  haveI : F.NeBot := comap_neBot_iff.mpr (by
    intro V hV
    obtain ⟨_,ha,a,rfl⟩ := mem_closure_iff_nhds.mp hy V hV
    exact ⟨a,ha⟩)
  have ht : Tendsto (fullMap K L) F (𝓝 y) := tendsto_comap
  have ha (v : InfinitePlace K) : ∃ x : v.Completion, Tendsto (fun a : All K => a.1 v) F (𝓝 x) := by
    obtain ⟨w,rfl⟩ := InfinitePlace.comap_surjective (K:=L) v
    refine recover_limit (y:=y.1 w) (closed_inf (w.comap (algebraMap K L)) w)
      (fun a : All K => a.1 (w.comap (algebraMap K L))) ?_
    exact tendsto_pi_nhds.mp ((continuous_fst.tendsto y).comp ht) w
  have hb (p : FinPl K) : ∃ x : p.adicCompletion K, Tendsto (fun a : All K => a.2 p) F (𝓝 x) := by
    obtain ⟨q,rfl⟩ := surj_under K L p
    refine recover_limit (y:=y.2 q) (closed_fin (q.under (𝓞 K)) q) (fun a : All K => a.2 (q.under (𝓞 K))) ?_
    exact tendsto_pi_nhds.mp ((continuous_snd.tendsto y).comp ht) q
  choose a ha using ha
  choose b hb using hb
  have hx : Tendsto (fun a : All K => a) F (𝓝 (a,b)) :=
    (tendsto_pi_nhds.mpr ha).prodMk_nhds (tendsto_pi_nhds.mpr hb)
  exact ⟨(a,b),tendsto_nhds_unique (fullMap_continuous.continuousAt.tendsto.comp hx) ht⟩

set_option maxHeartbeats 1100000 in
theorem injective_fullMap (K L : Type u) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] : Function.Injective (fullMap K L) := by
  intro a b h
  refine Prod.ext (funext fun v => ?_) (funext fun p => ?_)
  · obtain ⟨w,rfl⟩ := InfinitePlace.comap_surjective (K:=L) v
    exact (LiesOver.completionMap (w:=w) (v:=w.comap (algebraMap K L))).injective
      (congrArg (fun y : All L => y.1 w) h)
  · obtain ⟨q,rfl⟩ := surj_under K L p
    exact (finMap (q.under (𝓞 K)) q).injective (congrArg (fun y : All L => y.2 q) h)

end Ext

attribute [local instance] over_fin over_inf

/-- Forget the almost-everywhere-integral condition. -/
def incl (K : Type u) [Field K] [NumberField K] : AdeleRing (𝓞 K) K →+* All K where
  toFun a := (a.1,fun p => a.2 p)
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

lemma incl_injective (K : Type u) [Field K] [NumberField K] : Function.Injective (incl K) :=
  fun _ _ h => Prod.ext (congrArg (fun y : All K => y.1) h) (DFunLike.ext _ _
    (fun p => congrArg (fun y : All K => y.2 p) h))

lemma incl_range (x : All K) :
    x ∈ Set.range (incl K) ↔ ∀ᶠ p in cofinite, x.2 p ∈ p.adicCompletionIntegers K := by
  constructor
  · rintro ⟨a,rfl⟩
    exact a.2.2
  · intro h
    exact ⟨(x.1,⟨x.2,h⟩),rfl⟩

set_option maxHeartbeats 1100000 in
lemma fullMap_restrict_iff [Algebra K L] (x : All K) :
    fullMap K L x ∈ Set.range (incl L) ↔ x ∈ Set.range (incl K) := by
  rw [incl_range,incl_range]
  have hm (q : FinPl L) : (fullMap K L x).2 q ∈ q.adicCompletionIntegers L ↔
      x.2 (q.under (𝓞 K)) ∈ (q.under (𝓞 K)).adicCompletionIntegers K :=
    finMap_mem (q.under (𝓞 K)) q _
  simp_rw [hm]
  exact ⟨fun h => (surj_under K L).le_map_cofinite
      (show {p : FinPl K | x.2 p ∈ p.adicCompletionIntegers K} ∈
        map (fun q : FinPl L => q.under (𝓞 K)) cofinite from h),
    fun h => (cofinite_under K L).eventually h⟩

set_option maxHeartbeats 1100000 in
/-- The adèle embedding, obtained by restricting the map on all completions. -/
def embed (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] : AdeleRing (𝓞 K) K →+* AdeleRing (𝓞 L) L :=
  let f := (fullMap K L).comp (incl K)
  let h : ∀ x, f x ∈ Set.range (incl L) :=
    fun x => (fullMap_restrict_iff (L:=L) (incl K x)).mpr ⟨x,rfl⟩
  { toFun x := (h x).choose
    map_one' := incl_injective L (by rw [(h 1).choose_spec,map_one,map_one])
    map_zero' := incl_injective L (by rw [(h 0).choose_spec,map_zero,map_zero])
    map_mul' x y := incl_injective L (by
      rw [(h (x*y)).choose_spec,map_mul,map_mul,(h x).choose_spec,(h y).choose_spec])
    map_add' x y := incl_injective L (by
      rw [(h (x+y)).choose_spec,map_add,map_add,(h x).choose_spec,(h y).choose_spec]) }

theorem incl_embed [Algebra K L] (a : AdeleRing (𝓞 K) K) :
    incl L (embed K L a) = fullMap K L (incl K a) :=
  ((fullMap_restrict_iff (L:=L) (incl K a)).mpr ⟨a,rfl⟩).choose_spec

theorem embed_injective (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] : Function.Injective (embed K L) := by
  intro x y h
  apply incl_injective K
  apply injective_fullMap K L
  rw [← incl_embed,← incl_embed,h]

theorem embed_integral [Algebra K L] (a : AdeleRing (𝓞 K) K)
    (p : FinPl K) (q : FinPl L) (h : q.asIdeal.LiesOver p.asIdeal) :
    (embed K L a).2 q ∈ q.adicCompletionIntegers L ↔ a.2 p ∈ p.adicCompletionIntegers K := by
  have e : p = q.under (𝓞 K) := HeightOneSpectrum.ext h.over
  subst p
  change (incl L (embed K L a)).2 q ∈ q.adicCompletionIntegers L ↔ _
  rw [incl_embed]
  exact finMap_mem (q.under (𝓞 K)) q _

/-- Transport along a specified field map, including a nontrivial automorphism. -/
def liftFull (f : K →+* L) : All K →+* All L :=
  letI := f.toAlgebra
  fullMap K L

def liftAdele (f : K →+* L) : AdeleRing (𝓞 K) K →+* AdeleRing (𝓞 L) L :=
  letI := f.toAlgebra
  embed K L

lemma incl_liftAdele (f : K →+* L) (x : AdeleRing (𝓞 K) K) :
    incl L (liftAdele f x) = liftFull f (incl K x) := by
  letI := f.toAlgebra
  exact incl_embed x

lemma liftFull_continuous (f : K →+* L) : Continuous (liftFull f) := by
  letI := f.toAlgebra
  exact fullMap_continuous

lemma liftFull_diag (f : K →+* L) (a : K) :
    liftFull f (algebraMap K (All K) a) = algebraMap L (All L) (f a) := by
  letI := f.toAlgebra
  exact fullMap_diag a

lemma liftFull_id (a : All K) : liftFull (RingHom.id K) a = a := by
  refine congrFun ((dense_diag K).equalizer (liftFull_continuous (RingHom.id K)) continuous_id ?_) a
  exact funext fun x => liftFull_diag _ x

lemma liftFull_comp {M : Type u} [Field M] [NumberField M]
    (g : L →+* M) (f : K →+* L) (a : All K) :
    liftFull (g.comp f) a = liftFull g (liftFull f a) := by
  refine congrFun ((dense_diag K).equalizer (liftFull_continuous (g.comp f))
    ((liftFull_continuous g).comp (liftFull_continuous f)) ?_) a
  funext x
  simp only [Function.comp_apply,liftFull_diag,RingHom.comp_apply]

lemma liftAdele_id (a : AdeleRing (𝓞 K) K) : liftAdele (RingHom.id K) a = a := by
  apply incl_injective K
  rw [incl_liftAdele,liftFull_id]

lemma liftAdele_comp {M : Type u} [Field M] [NumberField M]
    (g : L →+* M) (f : K →+* L) (a : AdeleRing (𝓞 K) K) :
    liftAdele (g.comp f) a = liftAdele g (liftAdele f a) := by
  apply incl_injective M
  rw [incl_liftAdele,incl_liftAdele,incl_liftAdele,liftFull_comp]

lemma liftAdele_diag (f : K →+* L) (a : K) :
    liftAdele f (algebraMap K (AdeleRing (𝓞 K) K) a) =
      algebraMap L (AdeleRing (𝓞 L) L) (f a) := by
  apply incl_injective L
  rw [incl_liftAdele]
  exact liftFull_diag f a

section Galois
variable [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

set_option maxHeartbeats 1100000 in
/-- The sum of the conjugates belongs to the closed image of the full base
product. Check this on the dense diagonal and extend by continuity. -/
theorem conjugate_sum_mem (K : Type u) [Field K] [NumberField K]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (y : All L) :
    (∑ σ : Gal(L/K), liftFull σ.toRingEquiv.toRingHom y) ∈ Set.range (fullMap K L) := by
  let T := fun a : All L => ∑ σ : Gal(L/K), liftFull σ.toRingEquiv.toRingHom a
  have hc : Continuous T := continuous_finsetSum _ (fun i _ => liftFull_continuous _)
  refine (dense_diag L).induction_on (p:=fun a => T a ∈ Set.range (fullMap K L)) y
    ((isClosed_range_fullMap K L).preimage hc) ?_
  intro x
  have h : (∑ σ : Gal(L/K), σ x) ∈ Set.range (algebraMap K L) := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro τ
    rw [map_sum]
    exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ : Gal(L/K) => σ x)
  obtain ⟨a,ha⟩ := h
  refine ⟨algebraMap K (All K) a,?_⟩
  rw [fullMap_diag,ha,map_sum]
  exact Finset.sum_congr rfl fun σ _ => (liftFull_diag σ.toRingEquiv.toRingHom x).symm

set_option maxHeartbeats 1100000 in
theorem fixed_full_iff (y : All L) :
    (∀ σ : Gal(L/K), liftFull σ.toRingEquiv.toRingHom y = y) ↔ y ∈ Set.range (fullMap K L) := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := conjugate_sum_mem K y
    let d := Fintype.card Gal(L/K)
    have hd : (d : L) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos.ne')
    simp only [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ha
    refine ⟨algebraMap K (All K) (d : K)⁻¹ * a,?_⟩
    rw [map_mul,fullMap_diag,ha,map_inv₀,map_natCast,← mul_assoc]
    change algebraMap L (All L) (d : L)⁻¹ * (d : All L) * y = y
    rw [← map_natCast (algebraMap L (All L)),← map_mul,inv_mul_cancel₀ hd,map_one,one_mul]
  · rintro ⟨a,rfl⟩ σ
    refine (dense_diag K).induction_on (p:=fun x => liftFull σ.toRingEquiv.toRingHom
      (fullMap K L x) = fullMap K L x) a (isClosed_eq
        ((liftFull_continuous _).comp fullMap_continuous) fullMap_continuous) ?_
    intro x
    rw [fullMap_diag,liftFull_diag]
    exact congrArg _ (σ.commutes x)

set_option maxHeartbeats 1100000 in
theorem fixed_adele_iff (y : AdeleRing (𝓞 L) L) :
    (∀ σ : Gal(L/K), liftAdele σ.toRingEquiv.toRingHom y = y) ↔ y ∈ (embed K L).range := by
  have h : (∀ σ : Gal(L/K), liftAdele σ.toRingEquiv.toRingHom y = y) ↔
      incl L y ∈ Set.range (fullMap K L) := by
    rw [← fixed_full_iff]
    exact forall_congr' fun σ => by rw [← incl_liftAdele,(incl_injective L).eq_iff]
  rw [h]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨a,rfl⟩ := (fullMap_restrict_iff (L:=L) x).mp (hx.symm ▸ Set.mem_range_self y)
    exact ⟨a,incl_injective L ((incl_embed a).trans hx)⟩
  · rintro ⟨x,rfl⟩
    exact ⟨incl K x,(incl_embed x).symm⟩

end Galois
end NumberField.AdeleDescent
