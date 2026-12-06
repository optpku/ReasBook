/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Lemma_21_3_4
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Definition_21_3_7
public import Mathlib.Data.ZMod.Units
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fintype.Powerset
import Mathlib.GroupTheory.OrderOfElement
/-! Lemma 21.10: the lower bound for S=τ(D(n)). All standing (A0)
parameters and the definitions of t, S, (A2), (A3) are explicit below. -/
@[expose] public section
namespace ANTLocal.Ch21
universe u
def generatedGroup (p n r : ℕ) (hp : Nat.Coprime p r) (hn : Nat.Coprime n r) :
    Subgroup (ZMod r)ˣ :=
  Subgroup.closure {ZMod.unitOfCoprime p hp, ZMod.unitOfCoprime n hn}
namespace AKSLower

open Polynomial
open scoped BigOperators

/-- The book's product over a chosen subset of the distinct linear factors. -/
noncomputable def subsetProduct (p m : ℕ) (s : Finset (Fin m)) : (ZMod p)[X] :=
  ∏ j ∈ s, (X + C ((j.val + 1 : ℕ) : ZMod p))

theorem subsetProduct_natDegree (p m : ℕ) [Fact p.Prime] (s : Finset (Fin m)) :
    (subsetProduct p m s).natDegree = s.card := by
  unfold subsetProduct
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_add_C _)]
  simp_rw [Polynomial.natDegree_X_add_C]
  simp

private theorem factorParameter_injective (p m : ℕ) (hm : m < p) :
    Function.Injective (fun j : Fin m => ((j.val + 1 : ℕ) : ZMod p)) := by
  intro i j e
  have hi : i.val + 1 < p := (Nat.succ_le_of_lt i.isLt).trans_lt hm
  have hj : j.val + 1 < p := (Nat.succ_le_of_lt j.isLt).trans_lt hm
  have h := congrArg ZMod.val e
  rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at h
  exact Fin.ext (Nat.succ.inj h)

/-- Distinct subsets yield distinct polynomials, as witnessed by evaluation
at the negative of any factor parameter belonging to just one subset. -/
theorem subsetProduct_injective (p m : ℕ) [Fact p.Prime] (hm : m < p) :
    Function.Injective (subsetProduct p m) := by
  intro s t e
  have forward (s t : Finset (Fin m)) (e : subsetProduct p m s = subsetProduct p m t) :
      s ⊆ t := by
    intro i hi
    let ai : ZMod p := ((i.val + 1 : ℕ) : ZMod p)
    have ev (u : Finset (Fin m)) : (subsetProduct p m u).eval (-ai) =
        ∏ j ∈ u, (-ai + ((j.val + 1 : ℕ) : ZMod p)) := by
      unfold subsetProduct
      rw [Polynomial.eval_prod]
      simp
    have h0 : (subsetProduct p m s).eval (-ai) = 0 := by
      rw [ev]
      exact Finset.prod_eq_zero hi (neg_add_cancel ai)
    rw [e, ev] at h0
    obtain ⟨j,hj,hzero⟩ := Finset.prod_eq_zero_iff.mp h0
    have heq : ((j.val + 1 : ℕ) : ZMod p) = ai :=
      (eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg, add_comm] using hzero))
    have hji : j = i := factorParameter_injective p m hm heq
    simpa only [hji] using hj
  exact Finset.Subset.antisymm (forward s t e) (forward t s e.symm)

theorem card_properSubsets (m : ℕ) :
    Nat.card {s : Finset (Fin m) // s ≠ Finset.univ} = 2 ^ m - 1 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_finset, Fintype.card_fin, Fintype.card_subtype_eq]

/-- If two proper-subset products agree at at least m distinct points in an
extension field, they are the same subset. This is the root-counting
injection used in the original Lemma 21.10. -/
theorem properSubset_eq_of_many_evaluations (p m : ℕ) [Fact p.Prime] (hm : m < p)
    {F : Type*} [Field F] [Algebra (ZMod p) F] (points : Finset F) (hp : m ≤ points.card)
    {s t : Finset (Fin m)} (hs : s ≠ Finset.univ) (ht : t ≠ Finset.univ)
    (he : ∀ x ∈ points, aeval x (subsetProduct p m s) = aeval x (subsetProduct p m t)) :
    s = t := by
  classical
  by_contra h
  let diff := subsetProduct p m s - subsetProduct p m t
  have hd : diff ≠ 0 := sub_ne_zero.mpr (fun e => h (subsetProduct_injective p m hm e))
  let P := diff.map (algebraMap (ZMod p) F)
  have hP : P ≠ 0 :=
    (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective (ZMod p) F)).mpr hd
  have degS : s.card < m := by
    simpa using (Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hs))
  have degT : t.card < m := by
    simpa using (Finset.card_lt_card (Finset.ssubset_univ_iff.mpr ht))
  have hdeg : P.natDegree < m := by
    apply (Polynomial.natDegree_map_le : P.natDegree ≤ diff.natDegree).trans_lt
    exact (Polynomial.natDegree_sub_le ..).trans_lt
      (by rw [subsetProduct_natDegree, subsetProduct_natDegree]; exact max_lt degS degT)
  have hroots : points ⊆ P.roots.toFinset := by
    intro x hx
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hP).mpr
    unfold Polynomial.IsRoot
    change (diff.map (algebraMap (ZMod p) F)).eval x = 0
    rw [Polynomial.eval_map, ← Polynomial.aeval_def, map_sub, he x hx, sub_self]
  have hn : points.card ≤ P.natDegree :=
    (Finset.card_le_card hroots).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
  omega

private theorem substitution_root (p r k : ℕ) (hr : 0 < r) :
    substitution p r k hr (ξ p r) = (ξ p r)^k :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

private theorem subsetProduct_member_D (p n r m : ℕ) [Fact p.Prime]
    (hr : 0 < r) (hnr : Nat.Coprime n r)
    (A3 : ∀ j : ℕ, 1≤j → j≤m → (ξ p r+j)^n=(ξ p r)^n+j)
    (s : Finset (Fin m)) :
    AdjoinRoot.mk (modulus p r) (subsetProduct p m s) ∈ D p r n hr hnr := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    change σ p r n hr hnr (AdjoinRoot.mk (modulus p r) (subsetProduct p m ∅)) =
      AdjoinRoot.mk (modulus p r) (subsetProduct p m ∅) ^ n
    simp [subsetProduct]
  | insert j s hj ih =>
    rw [show subsetProduct p m (insert j s) =
        (X + C ((j.val + 1 : ℕ) : ZMod p)) * subsetProduct p m s by
          unfold subsetProduct; rw [Finset.prod_insert hj], map_mul]
    apply D_mul p r n hr hnr _ _ _ ih
    let j₁ := j.val+1
    have hξ : σ p r n hr hnr (ξ p r) = (ξ p r)^n :=
      substitution_root p r n hr
    have form : AdjoinRoot.mk (modulus p r) (X + C ((j₁ : ℕ) : ZMod p)) = ξ p r + j₁ := by
      rw [map_add, map_natCast (C : ZMod p →+* _) j₁, map_natCast]
      rfl
    rw [show j.val+1 = j₁ from rfl, form]
    change σ p r n hr hnr (ξ p r + (j₁ : ℕ)) = _
    rw [map_add, hξ, map_natCast]
    exact (A3 j₁ (by dsimp [j₁]; omega) (Nat.succ_le_of_lt j.isLt)).symm

private theorem algHom_ext_root (p r : ℕ) {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    (f g : E p r →ₐ[ZMod p] A) (h : f (ξ p r) = g (ξ p r)) : f = g := by
  apply AlgHom.ext
  intro x
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [← AdjoinRoot.aeval_eq]
  change (f.comp (aeval (ξ p r))) q = (g.comp (aeval (ξ p r))) q
  congr 1
  apply Polynomial.algHom_ext
  simpa using h

private theorem substitution_comp (p r a b : ℕ) (hr : 0 < r) :
    substitution p r (a*b) hr = (substitution p r a hr).comp (substitution p r b hr) := by
  apply algHom_ext_root
  simp only [AlgHom.comp_apply, substitution_root, map_pow, pow_mul]

private theorem substitution_npow (p r k j : ℕ) (hr : 0 < r) (x : E p r)
    (hx : substitution p r k hr x = x^k) :
    substitution p r (k^j) hr x = x^(k^j) := by
  induction j with
  | zero =>
    have e : substitution p r 1 hr = AlgHom.id (ZMod p) (E p r) := by
      apply algHom_ext_root
      simp [substitution_root]
    simp [e]
  | succ j ih =>
    rw [pow_succ k j, substitution_comp, AlgHom.comp_apply, hx, map_pow, ih, ← pow_mul]

private theorem substitution_np (p n r u v : ℕ) [Fact p.Prime] (hr : 0 < r)
    (hnr : Nat.Coprime n r) (x : E p r) (hx : x ∈ D p r n hr hnr) :
    substitution p r (n^u*p^v) hr x = x^(n^u*p^v) := by
  have hfrob : substitution p r p hr = FiniteField.frobeniusAlgHom (ZMod p) (E p r) := by
    apply algHom_ext_root
    rw [substitution_root, FiniteField.coe_frobeniusAlgHom, ZMod.card]
  have hp : substitution p r p hr x = x^p := by
    rw [hfrob, FiniteField.coe_frobeniusAlgHom, ZMod.card]
  have hn : substitution p r n hr x = x^n := hx
  rw [substitution_comp, AlgHom.comp_apply, substitution_npow _ _ _ _ _ _ hp, map_pow,
      substitution_npow _ _ _ _ _ _ hn, pow_mul]

private theorem transport_evaluation (p r k : ℕ) (hr : 0 < r) {F : Type*}
    [Field F] [Algebra (ZMod p) F] (ζ : F) (T : E p r →ₐ[ZMod p] F)
    (hT : T (ξ p r) = ζ) (q : (ZMod p)[X]) :
    T (substitution p r k hr (AdjoinRoot.mk (modulus p r) q)) = aeval (ζ^k) q := by
  rw [← AdjoinRoot.aeval_eq]
  change ((T.comp (substitution p r k hr)).comp (aeval (ξ p r))) q = _
  congr 1
  apply Polynomial.algHom_ext
  simp [substitution_root, hT]

private theorem basic_evaluation (p r : ℕ) {F : Type*}
    [Field F] [Algebra (ZMod p) F] (ζ : F) (T : E p r →ₐ[ZMod p] F)
    (hT : T (ξ p r) = ζ) (q : (ZMod p)[X]) :
    T (AdjoinRoot.mk (modulus p r) q) = aeval ζ q := by
  rw [← AdjoinRoot.aeval_eq]
  change (T.comp (aeval (ξ p r))) q = _
  congr 1
  apply Polynomial.algHom_ext
  simpa using hT

/-- Distinct classes in the generated subgroup give distinct powers of the
primitive root when represented by their canonical residues. -/
theorem primitiveRoot_powers_injective (p n r : ℕ) [NeZero r]
    (hpr : Nat.Coprime p r) (hnr : Nat.Coprime n r)
    {F : Type*} [Field F] (ζ : F) (hζ : IsPrimitiveRoot ζ r) :
    Function.Injective (fun a : generatedGroup p n r hpr hnr => ζ ^ (a.val : ZMod r).val) := by
  intro a b e
  apply Subtype.ext
  apply Units.ext
  have h := hζ.pow_inj (ZMod.val_lt (a.val : ZMod r)) (ZMod.val_lt (b.val : ZMod r)) e
  simpa using congrArg (fun k : ℕ => (k : ZMod r)) h

private theorem n_p_power_representative (p n r : ℕ) [NeZero r]
    (hpr : Nat.Coprime p r) (hnr : Nat.Coprime n r)
    (g : generatedGroup p n r hpr hnr) :
    ∃ u v : ℕ, (g.val : ZMod r) = ((n^u*p^v : ℕ) : ZMod r) := by
  let P := ZMod.unitOfCoprime p hpr
  let N := ZMod.unitOfCoprime n hnr
  have hm : g.val ∈ Subgroup.closure ({P,N} : Set ((ZMod r)ˣ)) := g.property
  obtain ⟨a,b,e⟩ := Subgroup.mem_closure_pair.mp hm
  have hP : P^a ∈ Submonoid.powers P := mem_powers_iff_mem_zpowers.mpr ⟨a,rfl⟩
  have hN : N^b ∈ Submonoid.powers N := mem_powers_iff_mem_zpowers.mpr ⟨b,rfl⟩
  obtain ⟨v,hv⟩ := hP
  obtain ⟨u,hu⟩ := hN
  refine ⟨u,v,?_⟩
  have he := congrArg (fun x : (ZMod r)ˣ => (x : ZMod r)) (e.symm.trans
    (by rw [← hv, ← hu, mul_comm]))
  simpa only [Units.val_mul, Units.val_pow_eq_pow_val, P, N,
    ZMod.coe_unitOfCoprime, Nat.cast_mul, Nat.cast_pow] using he

/-- Lower bound of the source Lemma 21.10 for the actual polynomial quotient
and any evaluating homomorphism taking its root to a primitive root of order r. -/
theorem image_size_lower_bound_evaluation (p n r ell : ℕ) [Fact p.Prime]
    (hr : 0 < r) (hnr : Nat.Coprime n r) (hpr : Nat.Coprime p r) (hRp : r < p)
    (A3 : ∀ j : ℕ, 1≤j → j≤ell → (ξ p r+j)^n=(ξ p r)^n+j)
    {F : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ r) (T : E p r →ₐ[ZMod p] F) (hT : T (ξ p r) = ζ) :
    2^min (Nat.card (generatedGroup p n r hpr hnr)) ell-1 ≤
      Nat.card (T '' D p r n hr hnr) := by
  classical
  letI : NeZero r := ⟨hr.ne'⟩
  let G := generatedGroup p n r hpr hnr
  letI : Fintype G := Fintype.ofFinite G
  let m := min (Nat.card G) ell
  have hg : Nat.card G ≤ r := by
    have inj : Function.Injective (fun g : G => (g.val : ZMod r)) :=
      fun _ _ h => Subtype.ext (Units.ext h)
    have hc := Nat.card_le_card_of_injective _ inj
    rwa [Nat.card_eq_fintype_card (α:=ZMod r), ZMod.card r] at hc
  have hm : m < p := ((min_le_left _ _).trans hg).trans_lt hRp
  let point (g : G) := ζ ^ (g.val : ZMod r).val
  have hpoint : Function.Injective point := primitiveRoot_powers_injective p n r hpr hnr ζ hζ
  let points := Finset.univ.image point
  have hpoints : m ≤ points.card := by
    simp only [points, Finset.card_image_of_injective _ hpoint, Finset.card_univ]
    exact (min_le_left _ _).trans (Nat.card_eq_fintype_card (α:=G)).le
  let f (s : {s : Finset (Fin m) // s ≠ Finset.univ}) : (T '' D p r n hr hnr) :=
    ⟨T (AdjoinRoot.mk (modulus p r) (subsetProduct p m s.val)), _,
      subsetProduct_member_D p n r m hr hnr
        (fun j j1 jm => A3 j j1 (jm.trans (min_le_right _ _))) s.val, rfl⟩
  have hinj : Function.Injective f := by
    intro s t e
    apply Subtype.ext
    apply properSubset_eq_of_many_evaluations p m hm points hpoints s.property t.property
    intro x hx
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨u,v,hrep⟩ := n_p_power_representative p n r hpr hnr g
    let k := n^u*p^v
    have hx : point g = ζ^k := by
      unfold point
      rw [hrep,ZMod.val_natCast, ← pow_eq_pow_mod k hζ.pow_eq_one]
    rw [hx, ← transport_evaluation p r k hr ζ T hT, ← transport_evaluation p r k hr ζ T hT]
    have hs := subsetProduct_member_D p n r m hr hnr
      (fun j j1 jm => A3 j j1 (jm.trans (min_le_right _ _))) s.val
    have ht := subsetProduct_member_D p n r m hr hnr
      (fun j j1 jm => A3 j j1 (jm.trans (min_le_right _ _))) t.val
    rw [substitution_np p n r u v hr hnr _ hs, substitution_np p n r u v hr hnr _ ht,
      map_pow, map_pow]
    exact congrArg (fun z : F => z^k) (congrArg Subtype.val e)
  have h := Nat.card_le_card_of_injective f hinj
  rwa [card_properSubsets] at h

/-- Source evaluation at the chosen primitive root, constructed directly
from the quotient relation rather than from an evaluation axiom. -/
noncomputable def evaluationHom (p r : ℕ) {F : Type*} [Field F] [Algebra (ZMod p) F]
    (ζ : F) (hζ : ζ^r = 1) : E p r →ₐ[ZMod p] F :=
  AdjoinRoot.liftAlgHom (modulus p r) (Algebra.ofId (ZMod p) F) ζ (by
    change eval₂ (algebraMap (ZMod p) F) ζ (X^r - 1) = 0
    simp [hζ])

theorem evaluationHom_root (p r : ℕ) {F : Type*} [Field F] [Algebra (ZMod p) F]
    (ζ : F) (hζ : ζ^r = 1) : evaluationHom p r ζ hζ (ξ p r) = ζ :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- Evaluation of a polynomial representative agrees with evaluation at the
chosen root in the extension field. -/
theorem evaluationHom_eval (p r : ℕ) {F : Type*} [Field F] [Algebra (ZMod p) F]
    (ζ : F) (hζ : ζ^r = 1) (q : (ZMod p)[X]) :
    evaluationHom p r ζ hζ (AdjoinRoot.mk (modulus p r) q) = aeval ζ q :=
  basic_evaluation p r ζ (evaluationHom p r ζ hζ) (evaluationHom_root p r ζ hζ) q

end AKSLower

/-- Lemma 21.10 of the book. The quotient evaluation is definitionally the
same as the original `τ` and uses the proved quotient relation. -/
theorem image_size_lower_bound (p n r ℓ : ℕ) [Fact p.Prime]
    (hn₁ : 1<n) (hr₁ : 1<r) (hℓ : 1≤ℓ) (hpn : p∣n)
    (hnr : Nat.Coprime n r) (hpr : Nat.Coprime p r)
    (A2 : r<p)
    (A3 : ∀ j : ℕ, 1≤j → j≤ℓ → (ξ p r+j)^n=(ξ p r)^n+j)
    (F : Type u) [Field F] [Finite F] [Algebra (ZMod p) F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ r) (hpow : ζ^r=1) :
    2^min (Nat.card (generatedGroup p n r hpr hnr)) ℓ-1 ≤
      Nat.card (AKSLower.evaluationHom p r ζ hpow '' D p r n (by omega) hnr) := by
  exact AKSLower.image_size_lower_bound_evaluation p n r ℓ (by omega) hnr hpr A2 A3 ζ hζ
    (AKSLower.evaluationHom p r ζ hpow) (AKSLower.evaluationHom_root p r ζ hpow)

end ANTLocal.Ch21
