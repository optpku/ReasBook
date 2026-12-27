/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Lemma_13_40_OneMod
public import NumberFields_Keune_2023.Ch13.Lemma_13_24
public import NumberFields_Keune_2023.Ch13.Proposition_13_25
public import NumberFields_Keune_2023.Ch13.Lemma_13_24_ProjectiveSystem
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Products.Basic
import NumberFields_Keune_2023.Ch20.Lemma_20_40
import Mathlib.Tactic.Group
import Mathlib.Tactic.Abel

/-! # Lemma 13.19 · Keune, *Number Fields* -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped NumberField nonZeroDivisors WithZero
open IsDedekindDomain NumberField.InfinitePlace

noncomputable section

universe u

namespace NumberField.Modulus.SubgroupSquare

variable {G : Type u} [CommGroup G]

/-- The underlying additive group of a multiplicative subgroup. -/
private abbrev U (H : Subgroup G) := Additive H

/-- The corresponding object of the category of abelian groups. -/
private abbrev A (H : Subgroup G) := AddCommGrpCat.of (U H)

variable {H K M N W Z : Subgroup G}

/-- The categorical morphism induced by a subgroup inclusion. -/
private def inc (h : H ≤ K) : A H ⟶ A K :=
  AddCommGrpCat.ofHom (Subgroup.inclusion h).toAdditive

/-- Forget both the additive wrapper and the subgroup membership proof. -/
private def raw {H : Subgroup G} (x : U H) : G :=
  (Additive.toMul x : H).val

private theorem raw_injective (H : Subgroup G) :
    Function.Injective (raw (H := H)) := by
  intro x y h
  exact Subtype.ext h

private theorem inc_injective (h : H ≤ K) : Function.Injective (inc h) := by
  intro x y e
  apply raw_injective H
  exact congrArg (raw (H := K)) e

private def ev {T : AddCommGrpCat.{u}} (f : A H ⟶ T) (x : H) : T :=
  f (Additive.ofMul x)

private theorem ev_mul {T : AddCommGrpCat.{u}} (f : A H ⟶ T) (x y : H) :
    ev f (x * y) = ev f x + ev f y := by
  exact map_add f.hom (Additive.ofMul x) (Additive.ofMul y)

private theorem ev_one {T : AddCommGrpCat.{u}} (f : A H ⟶ T) :
    ev f 1 = 0 := by
  exact map_zero f.hom

/-- Pointwise evaluation of an equality of categorical morphisms. -/
private theorem app_eq {X Y : AddCommGrpCat.{u}} {f g : X ⟶ Y}
    (e : f = g) (x : X) : f x = g x := by
  exact congrArg (fun k : X ⟶ Y => k x) e

/-- Extensionality, kept separate so that subsequent proofs do not
    depend on the extensionality behavior of subgroup subtypes. -/
private theorem hom_ext {X Y : AddCommGrpCat.{u}} {f g : X ⟶ Y}
    (h : ∀ x : X, f x = g x) : f = g := by
  ext x
  exact h x

section Pullback

/-- The intersection satisfies the pullback universal property. -/
private theorem pullback_up (M N : Subgroup G)
    (T : AddCommGrpCat.{u}) (f : T ⟶ A M) (g : T ⟶ A N)
    (h : f ≫ inc (show M ≤ M ⊔ N from le_sup_left) =
         g ≫ inc (show N ≤ M ⊔ N from le_sup_right)) :
    ∃! l : T ⟶ A (M ⊓ N),
      l ≫ inc (show M ⊓ N ≤ M from inf_le_left) = f ∧
      l ≫ inc (show M ⊓ N ≤ N from inf_le_right) = g := by
  have hval (x : T) : raw (H := M) (f x) = raw (H := N) (g x) := by
    exact congrArg (raw (H := M ⊔ N)) (app_eq h x)
  let L : T → U (M ⊓ N) := fun x =>
    Additive.ofMul
      (⟨raw (H := M) (f x),
        (Additive.toMul (f x) : M).property,
        by
          rw [hval x]
          exact (Additive.toMul (g x) : N).property⟩ : ↥(M ⊓ N))
  let lhom : T →+ U (M ⊓ N) :=
    { toFun := L
      map_zero' := by
        apply inc_injective (show M ⊓ N ≤ M from inf_le_left)
        change f 0 = 0
        exact map_zero f.hom
      map_add' := by
        intro x y
        apply inc_injective (show M ⊓ N ≤ M from inf_le_left)
        change f (x + y) = f x + f y
        exact map_add f.hom x y }
  let l : T ⟶ A (M ⊓ N) := AddCommGrpCat.ofHom lhom
  have hl : l ≫ inc (show M ⊓ N ≤ M from inf_le_left) = f := by
    apply hom_ext
    intro x
    rfl
  have hr : l ≫ inc (show M ⊓ N ≤ N from inf_le_right) = g := by
    apply hom_ext
    intro x
    apply raw_injective N
    exact hval x
  refine ⟨l, ⟨hl, hr⟩, ?_⟩
  intro k hk
  apply hom_ext
  intro x
  apply inc_injective (show M ⊓ N ≤ M from inf_le_left)
  exact (app_eq hk.1 x).trans (app_eq hl x).symm

end Pullback

section Pushout

/-- Every element of the join has a product representation. -/
private theorem exists_rep (M N : Subgroup G) (z : U (M ⊔ N)) :
    ∃ a : M, ∃ b : N,
      (a : G) * (b : G) = raw (H := M ⊔ N) z := by
  have hz : raw (H := M ⊔ N) z ∈ M ⊔ N :=
    (Additive.toMul z : ↥(M ⊔ N)).property
  obtain ⟨a, ha, b, hb, hab⟩ := Subgroup.mem_sup.mp hz
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩

/-- Independence of a product representation.

    If a*b = c*d, then a/c = d/b belongs to both subgroups.
    Compatibility on the intersection therefore gives the same
    value for the two proposed images. -/
private theorem rep_independent {T : AddCommGrpCat.{u}}
    (f : A M ⟶ T) (g : A N ⟶ T)
    (h : inc (show M ⊓ N ≤ M from inf_le_left) ≫ f =
         inc (show M ⊓ N ≤ N from inf_le_right) ≫ g)
    (a c : M) (b d : N)
    (e : (a : G) * (b : G) = (c : G) * (d : G)) :
    ev f a + ev g b = ev f c + ev g d := by
  have he : (a : G) / (c : G) = (d : G) / (b : G) := by
    apply (div_eq_div_iff_mul_eq_mul).2
    rw [e, mul_comm (d : G) (c : G)]
  let t : ↥(M ⊓ N) :=
    ⟨(a : G) / (c : G),
      M.div_mem a.property c.property,
      by
        rw [he]
        exact N.div_mem d.property b.property⟩
  let tm : M := Subgroup.inclusion (show M ⊓ N ≤ M from inf_le_left) t
  let tn : N := Subgroup.inclusion (show M ⊓ N ≤ N from inf_le_right) t
  have hc : ev f tm = ev g tn := by
    exact app_eq h (Additive.ofMul t)
  have ha : tm * c = a := by
    apply Subtype.ext
    change (a : G) / (c : G) * (c : G) = (a : G)
    exact div_mul_cancel _ _
  have hd : tn * b = d := by
    apply Subtype.ext
    change (a : G) / (c : G) * (b : G) = (d : G)
    rw [he]
    exact div_mul_cancel _ _
  calc
    ev f a + ev g b = ev f (tm * c) + ev g b := by rw [ha]
    _ = (ev f tm + ev f c) + ev g b := by rw [ev_mul]
    _ = ev f c + (ev g tn + ev g b) := by rw [hc]; abel
    _ = ev f c + ev g (tn * b) := by rw [ev_mul]
    _ = ev f c + ev g d := by rw [hd]

/-- The join satisfies the pushout universal property. -/
private theorem pushout_up (M N : Subgroup G)
    (T : AddCommGrpCat.{u}) (f : A M ⟶ T) (g : A N ⟶ T)
    (h : inc (show M ⊓ N ≤ M from inf_le_left) ≫ f =
         inc (show M ⊓ N ≤ N from inf_le_right) ≫ g) :
    ∃! d : A (M ⊔ N) ⟶ T,
      inc (show M ≤ M ⊔ N from le_sup_left) ≫ d = f ∧
      inc (show N ≤ M ⊔ N from le_sup_right) ≫ d = g := by
  -- Choose representatives, and immediately prove that the resulting
  -- value is independent of that choice.
  choose a b hab using exists_rep M N
  let F : U (M ⊔ N) → T := fun z => ev f (a z) + ev g (b z)
  have spec (z : U (M ⊔ N)) (x : M) (y : N)
      (e : (x : G) * (y : G) = raw (H := M ⊔ N) z) :
      F z = ev f x + ev g y := by
    exact rep_independent f g h (a z) x (b z) y
      ((hab z).trans e.symm)
  have Fzero : F 0 = 0 := by
    calc
      F 0 = ev f 1 + ev g 1 := by
        apply spec
        change (1 : G) * 1 = 1
        exact one_mul _
      _ = 0 := by rw [ev_one, ev_one, add_zero]
  have Fadd (z w : U (M ⊔ N)) : F (z + w) = F z + F w := by
    have e : ((a z * a w : M) : G) * ((b z * b w : N) : G) =
        raw (H := M ⊔ N) (z + w) := by
      change ((a z : G) * (a w : G)) * ((b z : G) * (b w : G)) =
        raw (H := M ⊔ N) z * raw (H := M ⊔ N) w
      rw [← hab z, ← hab w]
      ac_rfl
    calc
      F (z + w) = ev f (a z * a w) + ev g (b z * b w) :=
        spec (z + w) (a z * a w) (b z * b w) e
      _ = (ev f (a z) + ev f (a w)) +
          (ev g (b z) + ev g (b w)) := by rw [ev_mul, ev_mul]
      _ = F z + F w := by
        dsimp only [F]
        abel
  let dhom : U (M ⊔ N) →+ T :=
    { toFun := F
      map_zero' := Fzero
      map_add' := Fadd }
  let d : A (M ⊔ N) ⟶ T := AddCommGrpCat.ofHom dhom
  let i := inc (show M ≤ M ⊔ N from le_sup_left)
  let j := inc (show N ≤ M ⊔ N from le_sup_right)
  have hi : i ≫ d = f := by
    apply hom_ext
    intro x
    change F (i x) = f x
    calc
      F (i x) = ev f (Additive.toMul x) + ev g 1 := by
        apply spec
        change (Additive.toMul x : M).val * 1 =
          (Additive.toMul x : M).val
        exact mul_one _
      _ = f x := by rw [ev_one, add_zero]; rfl
  have hj : j ≫ d = g := by
    apply hom_ext
    intro y
    change F (j y) = g y
    calc
      F (j y) = ev f 1 + ev g (Additive.toMul y) := by
        apply spec
        change 1 * (Additive.toMul y : N).val =
          (Additive.toMul y : N).val
        exact one_mul _
      _ = g y := by rw [ev_one, zero_add]; rfl
  refine ⟨d, ⟨hi, hj⟩, ?_⟩
  intro k hk
  apply hom_ext
  intro z
  have hz : z = i (Additive.ofMul (a z)) + j (Additive.ofMul (b z)) := by
    apply raw_injective (M ⊔ N)
    exact (hab z).symm
  have hk₁ : k (i (Additive.ofMul (a z))) = ev f (a z) :=
    app_eq hk.1 (Additive.ofMul (a z))
  have hk₂ : k (j (Additive.ofMul (b z))) = ev g (b z) :=
    app_eq hk.2 (Additive.ofMul (b z))
  calc
    k z = k (i (Additive.ofMul (a z)) + j (Additive.ofMul (b z))) :=
      congrArg (fun x => k x) hz
    _ = k (i (Additive.ofMul (a z))) + k (j (Additive.ofMul (b z))) :=
      map_add k.hom _ _
    _ = ev f (a z) + ev g (b z) := by rw [hk₁, hk₂]
    _ = d z := rfl

end Pushout

private theorem square (W M N Z : Subgroup G) (hW : W = M ⊓ N) (hZ : Z = M ⊔ N)
    (hWM : W ≤ M) (hWN : W ≤ N) (hMZ : M ≤ Z) (hNZ : N ≤ Z) :
    BicartesianSq (inc hWM) (inc hWN) (inc hMZ) (inc hNZ) := by
  subst W
  subst Z
  have sq : CommSq (inc hWM) (inc hWN) (inc hMZ) (inc hNZ) := ⟨by apply hom_ext; intro x; rfl⟩
  apply BicartesianSq.of_isPullback_isPushout
  · refine ⟨sq, ⟨?_⟩⟩
    let L (s : PullbackCone (inc hMZ) (inc hNZ)) := pullback_up M N s.pt s.fst s.snd s.condition
    refine PullbackCone.IsLimit.mk _ (fun s ↦ (L s).exists.choose) ?_ ?_ ?_
    · intro s; exact (L s).exists.choose_spec.1
    · intro s; exact (L s).exists.choose_spec.2
    · intro s f hf hg
      obtain ⟨l, hl, hu⟩ := L s
      exact (hu f ⟨hf,hg⟩).trans (hu (L s).exists.choose (L s).exists.choose_spec).symm
  · refine ⟨sq, ⟨?_⟩⟩
    let L (s : PushoutCocone (inc hWM) (inc hWN)) := pushout_up M N s.pt s.inl s.inr s.condition
    refine PushoutCocone.IsColimit.mk _ (fun s ↦ (L s).exists.choose) ?_ ?_ ?_
    · intro s; exact (L s).exists.choose_spec.1
    · intro s; exact (L s).exists.choose_spec.2
    · intro s f hf hg
      obtain ⟨l, hl, hu⟩ := L s
      exact (hu f ⟨hf,hg⟩).trans (hu (L s).exists.choose (L s).exists.choose_spec).symm

end NumberField.Modulus.SubgroupSquare

namespace NumberField.Modulus

section CongruenceSquare
variable {K : Type u} [Field K] [NumberField K]
private theorem pow_dvd_iff_exp (m : Modulus K) (p : HeightOneSpectrum (𝓞 K)) (k : ℕ) :
    p.asIdeal ^ k ∣ m.finitePart ↔ k ≤ m.finiteExponent p := by
  rw [← Associates.mk_le_mk_iff_dvd, Associates.mk_pow]
  exact Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr m.finitePart_ne_bot)
    (Associates.irreducible_mk.mpr p.irreducible)

private theorem finiteExponent_inf_eq (m n : Modulus K) (p : HeightOneSpectrum (𝓞 K)) :
    (m ⊓ n).finiteExponent p = min (m.finiteExponent p) (n.finiteExponent p) := by
  apply le_antisymm
  · have h : p.asIdeal ^ (m ⊓ n).finiteExponent p ∣ (m ⊓ n).finitePart :=
      (pow_dvd_iff_exp (m ⊓ n) p _).2 le_rfl
    have h' : m.finitePart ⊔ n.finitePart ≤ p.asIdeal ^ (m ⊓ n).finiteExponent p :=
      Ideal.le_of_dvd h
    apply le_min
    · exact (pow_dvd_iff_exp m p _).1 (Ideal.dvd_iff_le.mpr (le_sup_left.trans h'))
    · exact (pow_dvd_iff_exp n p _).1 (Ideal.dvd_iff_le.mpr (le_sup_right.trans h'))
  · apply (pow_dvd_iff_exp (m⊓n) p _).1
    rw [finitePart_inf, Ideal.dvd_iff_le]
    exact sup_le (Ideal.le_of_dvd ((pow_dvd_iff_exp m p _).2 (min_le_left ..)))
      (Ideal.le_of_dvd ((pow_dvd_iff_exp n p _).2 (min_le_right ..)))

private theorem finiteExponent_mul_eq (m n : Modulus K) (p : HeightOneSpectrum (𝓞 K)) :
    (m*n).finiteExponent p = m.finiteExponent p + n.finiteExponent p := by
  unfold finiteExponent
  rw [finitePart_mul, ← Associates.mk_mul_mk]
  exact Associates.count_mul (Associates.mk_ne_zero.mpr m.finitePart_ne_bot)
    (Associates.mk_ne_zero.mpr n.finitePart_ne_bot) (Associates.irreducible_mk.mpr p.irreducible)

/-- The exponent of a prime in the least common multiple of two moduli is the maximum. -/
theorem finiteExponent_sup_eq (m n : Modulus K) (p : HeightOneSpectrum (𝓞 K)) :
    (m ⊔ n).finiteExponent p = max (m.finiteExponent p) (n.finiteExponent p) := by
  have h : (m ⊓ n) * (m ⊔ n) = m*n := modulus_ext (Ideal.sup_mul_inf _ _) (by
    change (m.infinitePart ∩ n.infinitePart) ∪ (m.infinitePart ∪ n.infinitePart) = _
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff]
    tauto)
  have he := congrArg (fun m : Modulus K ↦ m.finiteExponent p) h
  simp only [finiteExponent_mul_eq, finiteExponent_inf_eq] at he
  omega

theorem oneMod_sup_eq_inf (m n : Modulus K) :
    (m⊔n).oneModSubgroup = m.oneModSubgroup ⊓ n.oneModSubgroup := by
  apply le_antisymm
  · exact le_inf (oneModSubgroup_antitone_of_le le_sup_left) (oneModSubgroup_antitone_of_le le_sup_right)
  · rintro α ⟨hm,hn⟩
    constructor
    · intro p hp
      rw [finiteExponent_sup_eq] at hp ⊢
      rcases le_total (m.finiteExponent p) (n.finiteExponent p) with h | h
      · rw [max_eq_right h] at hp ⊢; exact hn.1 p hp
      · rw [max_eq_left h] at hp ⊢; exact hm.1 p hp
    · intro v hv hr
      rcases hv with hv | hv
      · exact hm.2 v hv hr
      · exact hn.2 v hv hr

theorem exponentSupport_finite (m : Modulus K) :
    {p : HeightOneSpectrum (𝓞 K) | 0 < m.finiteExponent p}.Finite := by
  apply (Ideal.finite_factors (show m.finitePart ≠ 0 from m.finitePart_ne_bot)).subset
  intro p hp
  exact (Associates.count_ne_zero_iff_dvd m.finitePart_ne_bot p.irreducible).mp (Nat.ne_of_gt hp)

theorem openValBall (p : HeightOneSpectrum (𝓞 K)) (e : ℤ) :
    IsOpen {x : p.adicCompletion K | Valued.v x ≤ WithZero.exp e} := by
  let B : Set (p.adicCompletion K) := {x | Valued.v x ≤ WithZero.exp e}
  obtain ⟨b, hb⟩ := p.valuedAdicCompletion_surjective K (WithZero.exp e)
  have hb0 : b ≠ 0 := by
    intro h
    rw [h, Valuation.map_zero] at hb
    exact WithZero.exp_ne_zero hb.symm
  have hBall : B = Homeomorph.mulLeft₀ b hb0 '' (p.adicCompletionIntegers K : Set _) := by
    ext x
    simp only [Set.mem_image, Set.mem_setOf_eq, B]
    constructor
    · intro hx
      refine ⟨b⁻¹ * x, ?_, ?_⟩
      · rw [SetLike.mem_coe, HeightOneSpectrum.mem_adicCompletionIntegers, Valuation.map_mul,
          Valuation.map_inv, hb, inv_mul_le_one₀ (lt_of_le_of_ne zero_le (Ne.symm WithZero.exp_ne_zero))]
        exact hx
      · change b * (b⁻¹ * x) = x
        rw [← mul_assoc, mul_inv_cancel₀ hb0, one_mul]
    · rintro ⟨x, hx, rfl⟩
      rw [SetLike.mem_coe, HeightOneSpectrum.mem_adicCompletionIntegers] at hx
      change Valued.v (b * x) ≤ _
      rw [Valuation.map_mul, ← hb]
      simpa only [mul_one] using mul_le_mul_right hx (Valued.v b)
  change IsOpen B
  rw [hBall]
  exact (Homeomorph.mulLeft₀ b hb0).isOpenMap _ (Valued.isOpen_valuationSubring _)

private theorem openFiniteCongruence (m : Modulus K) (p : HeightOneSpectrum (𝓞 K)) (u : Kˣ) :
    IsOpen {x : p.adicCompletion K | 0 < m.finiteExponent p →
      Valued.v (algebraMap K (p.adicCompletion K) (u : K) * x - 1) ≤
        WithZero.exp (-(m.finiteExponent p : ℤ))} := by
  by_cases h : 0 < m.finiteExponent p
  · simp only [h, true_implies]
    exact (openValBall p _).preimage ((continuous_const.mul continuous_id).sub continuous_const)
  · simp [h]

theorem openInfiniteCongruence (m : Modulus K) (v : InfinitePlace K) (u : Kˣ) :
    IsOpen {x : v.Completion | ∀ hv : v.IsReal, v ∈ m.infinitePart →
      0 < Completion.extensionEmbeddingOfIsReal hv (algebraMap K v.Completion (u : K) * x)} := by
  by_cases hm : v ∈ m.infinitePart
  · by_cases hr : v.IsReal
    · have he : {x : v.Completion | ∀ hv : v.IsReal, v ∈ m.infinitePart →
          0 < Completion.extensionEmbeddingOfIsReal hv (algebraMap K v.Completion (u : K) * x)} =
          {x | 0 < Completion.extensionEmbeddingOfIsReal hr (algebraMap K v.Completion (u : K) * x)} := by
        ext x; exact ⟨fun h ↦ h hr hm, fun h _ _ ↦ h⟩
      rw [he]
      exact isOpen_lt continuous_const ((Completion.isometry_extensionEmbeddingOfIsReal hr).continuous.comp
        (continuous_const.mul continuous_id))
    · convert isOpen_univ (X := v.Completion) using 1
      ext x; exact ⟨fun _ ↦ Set.mem_univ _, fun _ h ↦ (hr h).elim⟩
  · convert isOpen_univ (X := v.Completion) using 1
    ext x; exact ⟨fun _ ↦ Set.mem_univ _, fun _ _ h ↦ (hm h).elim⟩

private theorem val_mem_completion (p : HeightOneSpectrum (𝓞 K)) (u : Kˣ)
    (x : K) : Valued.v (algebraMap K (p.adicCompletion K) (u : K) *
      algebraMap K (p.adicCompletion K) x - 1) = p.valuation K ((u : K)*x-1) := by
  rw [← map_mul, ← map_one (algebraMap K (p.adicCompletion K)), ← map_sub]
  exact p.valuedAdicCompletion_eq_valuation' _

theorem sign_mem_completion (v : InfinitePlace K) (hr : v.IsReal) (u : Kˣ) (x : K) :
    Completion.extensionEmbeddingOfIsReal hr (algebraMap K v.Completion (u : K) *
      algebraMap K v.Completion x) = v.embedding_of_isReal hr ((u : K)*x) := by
  rw [← map_mul]
  change Completion.extensionEmbeddingOfIsReal hr
    (↑((WithAbs.equiv v.1).symm ((u : K)*x)) : v.Completion) = _
  rw [Completion.extensionEmbeddingOfIsReal_coe, (WithAbs.equiv v.1).apply_symm_apply]

/-- Compatible finite congruences and real signs can be split by weak approximation. -/
theorem oneMod_inf_eq_sup (m n : Modulus K) :
    (m⊓n).oneModSubgroup = m.oneModSubgroup ⊔ n.oneModSubgroup := by
  classical
  apply le_antisymm
  · intro α hα
    have hαi := (m⊓n).oneModSubgroup.inv_mem hα
    let S := (exponentSupport_finite m).toFinset ∪ (exponentSupport_finite n).toFinset
    let F (p : HeightOneSpectrum (𝓞 K)) : Set (p.adicCompletion K) :=
      {x | 0 < m.finiteExponent p → Valued.v (algebraMap K (p.adicCompletion K) (↑(1 : Kˣ)) * x - 1) ≤
        WithZero.exp (-(m.finiteExponent p : ℤ))} ∩
      {x | 0 < n.finiteExponent p → Valued.v (algebraMap K (p.adicCompletion K) (↑α⁻¹ : K) * x - 1) ≤
        WithZero.exp (-(n.finiteExponent p : ℤ))}
    let A (v : InfinitePlace K) : Set v.Completion :=
      {x | x ≠ 0} ∩
      ({x | ∀ hr : v.IsReal, v ∈ m.infinitePart →
          0 < Completion.extensionEmbeddingOfIsReal hr (algebraMap K v.Completion (↑(1 : Kˣ)) * x)} ∩
       {x | ∀ hr : v.IsReal, v ∈ n.infinitePart →
          0 < Completion.extensionEmbeddingOfIsReal hr (algebraMap K v.Completion (↑α⁻¹ : K) * x)})
    have hFo (p : HeightOneSpectrum (𝓞 K)) : IsOpen (F p) :=
      (openFiniteCongruence m p 1).inter (openFiniteCongruence n p α⁻¹)
    have hFn (p : HeightOneSpectrum (𝓞 K)) : (F p).Nonempty := by
      rcases le_total (m.finiteExponent p) (n.finiteExponent p) with h | h
      · refine ⟨algebraMap K (p.adicCompletion K) (α : K), ?_, ?_⟩
        · intro hp
          rw [val_mem_completion, Units.val_one, one_mul]
          have hi : (m⊓n).finiteExponent p = m.finiteExponent p := by rw [finiteExponent_inf_eq, min_eq_left h]
          have h' := hα.1 p (hi.symm ▸ hp)
          simpa [hi] using h'
        · intro hp
          rw [val_mem_completion, Units.val_inv_eq_inv_val, inv_mul_cancel₀ α.ne_zero, sub_self, map_zero]
          exact zero_le
      · refine ⟨algebraMap K (p.adicCompletion K) (1 : K), ?_, ?_⟩
        · intro hp
          rw [val_mem_completion, Units.val_one, one_mul, sub_self, map_zero]; exact zero_le
        · intro hp
          rw [val_mem_completion, mul_one]
          have hi : (m⊓n).finiteExponent p = n.finiteExponent p := by rw [finiteExponent_inf_eq, min_eq_right h]
          have h' := hαi.1 p (hi.symm ▸ hp)
          simpa [hi] using h'
    have hAo (v : InfinitePlace K) : IsOpen (A v) :=
      (isOpen_ne (x := (0 : v.Completion))).inter
        ((openInfiniteCongruence m v 1).inter (openInfiniteCongruence n v α⁻¹))
    have hAn (v : InfinitePlace K) : (A v).Nonempty := by
      by_cases hm : v ∈ m.infinitePart
      · refine ⟨algebraMap K v.Completion (1 : K), ?_, ?_, ?_⟩
        · exact (map_ne_zero (algebraMap K v.Completion)).2 one_ne_zero
        · intro hr _; rw [sign_mem_completion, Units.val_one, one_mul, map_one]; exact zero_lt_one
        · intro hr hn; rw [sign_mem_completion, mul_one]; exact hαi.2 v ⟨hm,hn⟩ hr
      · refine ⟨algebraMap K v.Completion (α : K), ?_, ?_, ?_⟩
        · exact (map_ne_zero (algebraMap K v.Completion)).2 α.ne_zero
        · intro _ h; exact (hm h).elim
        · intro hr hn; rw [sign_mem_completion, Units.val_inv_eq_inv_val, inv_mul_cancel₀ α.ne_zero, map_one]
          exact zero_lt_one
    obtain ⟨x,hxF,hxA⟩ := exists_mixed_approx K S F A (fun p _ ↦ hFo p) (fun p _ ↦ hFn p) hAo hAn
    obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace K))
    have hx0 : x ≠ 0 := by intro h; exact (hxA v).1 (by rw [h,map_zero])
    let β := Units.mk0 x hx0
    have hb : β ∈ m.oneModSubgroup := by
      constructor
      · intro p hp
        have h := (hxF p (Finset.mem_union_left _ ((exponentSupport_finite m).mem_toFinset.mpr hp))).1 hp
        rw [val_mem_completion, Units.val_one, one_mul] at h
        exact h
      · intro v hv hr
        have h := (hxA v).2.1 hr hv
        rw [sign_mem_completion, Units.val_one, one_mul] at h
        exact h
    have hb' : α⁻¹ * β ∈ n.oneModSubgroup := by
      constructor
      · intro p hp
        have h := (hxF p (Finset.mem_union_right _ ((exponentSupport_finite n).mem_toFinset.mpr hp))).2 hp
        rw [val_mem_completion] at h
        exact h
      · intro v hv hr
        have h := (hxA v).2.2 hr hv
        rw [sign_mem_completion] at h
        exact h
    rw [Subgroup.mem_sup]
    exact ⟨β,hb,(α⁻¹ * β)⁻¹,n.oneModSubgroup.inv_mem hb', by group⟩
  · exact sup_le (oneModSubgroup_antitone_of_le inf_le_left) (oneModSubgroup_antitone_of_le inf_le_right)

end CongruenceSquare

theorem isQuasiMultiplicative_projectiveOneModSubgroup (K : Type u) [Field K] [NumberField K] :
    ArithmeticProjectiveSystem.IsQuasiMultiplicative (projectiveOneModSubgroup K) := by
  intro m n
  rw [projectiveOneModSubgroup_mapDvd, projectiveOneModSubgroup_mapDvd,
    projectiveOneModSubgroup_mapDvd, projectiveOneModSubgroup_mapDvd]
  exact SubgroupSquare.square (m ⊔ n).oneModSubgroup n.oneModSubgroup m.oneModSubgroup
    (m ⊓ n).oneModSubgroup (by rw [oneMod_sup_eq_inf, inf_comm]) (by rw [oneMod_inf_eq_sup, sup_comm])
    (oneModSubgroup_antitone le_sup_right) (oneModSubgroup_antitone le_sup_left)
    (oneModSubgroup_antitone inf_le_right) (oneModSubgroup_antitone inf_le_left)

/-- Formula form of the quasi-multiplicativity of `𝔪 ↦ K_𝔪^1`: for all moduli `𝔪, 𝔫` of `K`,
the square of transition maps from `K_lcm(𝔪,𝔫)^1` to `K_𝔪^1`, `K_𝔫^1` and `K_gcd(𝔪,𝔫)^1` is
bicartesian. -/
theorem isQuasiMultiplicative_projectiveOneModSubgroup_iff (K : Type u) [Field K]
    [NumberField K] :
    ArithmeticProjectiveSystem.IsQuasiMultiplicative (projectiveOneModSubgroup K) ↔
      ∀ 𝔪 𝔫 : Modulus K,
        BicartesianSq
          (ArithmeticProjectiveSystem.mapDvd (projectiveOneModSubgroup K)
            (le_sup_right : 𝔫 ≤ 𝔪 ⊔ 𝔫))
          (ArithmeticProjectiveSystem.mapDvd (projectiveOneModSubgroup K)
            (le_sup_left : 𝔪 ≤ 𝔪 ⊔ 𝔫))
          (ArithmeticProjectiveSystem.mapDvd (projectiveOneModSubgroup K)
            (inf_le_right : 𝔪 ⊓ 𝔫 ≤ 𝔫))
          (ArithmeticProjectiveSystem.mapDvd (projectiveOneModSubgroup K)
            (inf_le_left : 𝔪 ⊓ 𝔫 ≤ 𝔪)) := ArithmeticProjectiveSystem.isQuasiMultiplicative_iff _

end NumberField.Modulus

open NumberField
