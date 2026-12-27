/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Lemma_13_24_Modulus
public import NumberFields_Keune_2023.Ch13.Lemma_13_24_ProjectiveSystem
import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-! # Lemma 13.9 · Keune, *Number Fields* -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

open scoped NumberField
open UniqueFactorizationMonoid

namespace NumberField.Modulus
variable {K : Type u} [Field K] [NumberField K]

private def selectedFactors (S : Ideal (𝓞 K) → Prop) (I : Ideal (𝓞 K)) : Multiset (Ideal (𝓞 K)) :=
  @Multiset.filter _ S (fun p ↦ Classical.propDecidable (S p)) (normalizedFactors I)

private theorem selected_subset (S : Ideal (𝓞 K) → Prop) (I : Ideal (𝓞 K)) :
    selectedFactors S I ⊆ normalizedFactors I := by
  classical
  exact Multiset.filter_subset _ _

private theorem selected_mem (S : Ideal (𝓞 K) → Prop) (I p : Ideal (𝓞 K)) :
    p ∈ selectedFactors S I ↔ p ∈ normalizedFactors I ∧ S p := by
  classical
  exact Multiset.mem_filter

open scoped Classical in
private theorem selected_count (S : Ideal (𝓞 K) → Prop) (I p : Ideal (𝓞 K)) :
    (selectedFactors S I).count p = if S p then (normalizedFactors I).count p else 0 := by
  classical
  exact Multiset.count_filter

private def restrictSupport (S : Ideal (𝓞 K) → Prop) (T : Set (InfinitePlace K))
    (m : Modulus K) : Modulus K :=
  ⟨(selectedFactors S m.finitePart).prod,
    prod_ne_zero_of_subset_normalizedFactors (selected_subset S m.finitePart),
    m.infinitePart ∩ T⟩

private theorem restrict_factors (S : Ideal (𝓞 K) → Prop) (T : Set (InfinitePlace K))
    (m : Modulus K) : normalizedFactors (restrictSupport S T m).finitePart =
      selectedFactors S m.finitePart :=
  normalizedFactors_prod_eq_self_of_subset (selected_subset S m.finitePart)

private theorem restrict_mul (S : Ideal (𝓞 K) → Prop) (T : Set (InfinitePlace K)) (m : Modulus K) :
    restrictSupport S T m * restrictSupport (fun p ↦ ¬ S p) Tᶜ m = m := by
  classical
  apply modulus_ext
  · rw [finitePart_mul]
    change (selectedFactors S m.finitePart).prod * (selectedFactors (fun p ↦ ¬S p) m.finitePart).prod = _
    rw [← Multiset.prod_add]
    have he : selectedFactors S m.finitePart + selectedFactors (fun p ↦ ¬S p) m.finitePart =
        normalizedFactors m.finitePart := by
      ext q
      simp only [Multiset.count_add, selected_count]
      by_cases h : S q <;> simp [h]
    rw [he, Ideal.prod_normalizedFactors_eq_self m.finitePart_ne_bot]
  · change (m.infinitePart ∩ T) ∪ (m.infinitePart ∩ Tᶜ) = _
    ext w
    simp only [Set.mem_union,Set.mem_inter_iff,Set.mem_compl_iff]
    tauto

private theorem restrict_mono (S : Ideal (𝓞 K) → Prop) (T : Set (InfinitePlace K)) :
    Monotone (restrictSupport S T : Modulus K → Modulus K) := by
  classical
  intro m n h
  apply (le_def _ _).2
  constructor
  · rw [dvd_iff_normalizedFactors_le_normalizedFactors
      (restrictSupport S T m).finitePart_ne_bot (restrictSupport S T n).finitePart_ne_bot,
      restrict_factors, restrict_factors]
    unfold selectedFactors
    apply Multiset.filter_le_filter
    exact (dvd_iff_normalizedFactors_le_normalizedFactors m.finitePart_ne_bot n.finitePart_ne_bot).1 h.1
  · exact Set.inter_subset_inter h.2 Set.Subset.rfl

private theorem restrict_disjoint (S : Ideal (𝓞 K) → Prop) (T : Set (InfinitePlace K))
    (m n : Modulus K) : Disjoint (restrictSupport S T m) (restrictSupport (fun p ↦ ¬S p) Tᶜ n) := by
  classical
  apply disjoint_iff_inf_le.mpr
  let z := restrictSupport S T m ⊓ restrictSupport (fun p ↦ ¬S p) Tᶜ n
  change z ≤ ⊥
  have hm : z ≤ restrictSupport S T m := inf_le_left
  have hn : z ≤ restrictSupport (fun p ↦ ¬S p) Tᶜ n := inf_le_right
  have hfm := (dvd_iff_normalizedFactors_le_normalizedFactors z.finitePart_ne_bot
    (restrictSupport S T m).finitePart_ne_bot).1 hm.1
  have hfn := (dvd_iff_normalizedFactors_le_normalizedFactors z.finitePart_ne_bot
    (restrictSupport (fun p ↦ ¬S p) Tᶜ n).finitePart_ne_bot).1 hn.1
  rw [restrict_factors] at hfm hfn
  have hz : normalizedFactors z.finitePart = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro p hp
    exact ((selected_mem _ _ _).mp (Multiset.mem_of_le hfn hp)).2
      ((selected_mem _ _ _).mp (Multiset.mem_of_le hfm hp)).2
  have hf : z.finitePart = ⊤ := by
    rw [← Ideal.prod_normalizedFactors_eq_self z.finitePart_ne_bot, hz, Multiset.prod_zero, Ideal.one_eq_top]
  apply (le_def _ _).2
  constructor
  · rw [hf, bot_eq_one, finitePart_one]
  · intro w hw
    exact (hn.2 hw).2 (hm.2 hw).2

private theorem restrict_le_compare (m n : Modulus K) :
    let S := fun p : Ideal (𝓞 K) ↦ (normalizedFactors n.finitePart).count p ≤ (normalizedFactors m.finitePart).count p
    let T := m.infinitePart
    restrictSupport S T n ≤ restrictSupport S T m ∧
      restrictSupport (fun p ↦ ¬S p) Tᶜ m ≤ restrictSupport (fun p ↦ ¬S p) Tᶜ n := by
  classical
  dsimp only
  constructor
  · apply (le_def _ _).2
    refine ⟨?_, fun w hw ↦ ⟨hw.2, hw.2⟩⟩
    rw [dvd_iff_normalizedFactors_le_normalizedFactors
      (restrictSupport _ _ n).finitePart_ne_bot (restrictSupport _ _ m).finitePart_ne_bot,
      restrict_factors, restrict_factors, Multiset.le_iff_count]
    intro p
    simp only [selected_count]
    split_ifs with hp
    · exact hp
    · exact le_rfl
  · apply (le_def _ _).2
    constructor
    · rw [dvd_iff_normalizedFactors_le_normalizedFactors
        (restrictSupport _ _ m).finitePart_ne_bot (restrictSupport _ _ n).finitePart_ne_bot,
        restrict_factors, restrict_factors, Multiset.le_iff_count]
      intro p
      simp only [selected_count]
      by_cases hp : (normalizedFactors n.finitePart).count p ≤ (normalizedFactors m.finitePart).count p
      · simp [hp]
      · simpa [hp] using (le_of_lt (lt_of_not_ge hp))
    · intro w hw
      exact (hw.2 hw.1).elim

/-- Partition the finite prime powers and the infinite places so that the two
moduli have comparable restrictions on each of the disjoint supports. -/
private theorem split_square (m n : Modulus K) :
    ∃ a b c d : Modulus K, c ≤ a ∧ b ≤ d ∧
      Disjoint a b ∧ Disjoint c d ∧ Disjoint a d ∧ Disjoint c b ∧
      m = a * b ∧ n = c * d ∧ m ⊔ n = a * d ∧ m ⊓ n = c * b := by
  classical
  let S := fun p : Ideal (𝓞 K) ↦ (normalizedFactors n.finitePart).count p ≤ (normalizedFactors m.finitePart).count p
  let T := m.infinitePart
  let a := restrictSupport S T m
  let b := restrictSupport (fun p ↦ ¬S p) Tᶜ m
  let c := restrictSupport S T n
  let d := restrictSupport (fun p ↦ ¬S p) Tᶜ n
  have hca : c ≤ a := (restrict_le_compare m n).1
  have hbd : b ≤ d := (restrict_le_compare m n).2
  have hab : Disjoint a b := restrict_disjoint S T m m
  have hcd : Disjoint c d := restrict_disjoint S T n n
  have had : Disjoint a d := restrict_disjoint S T m n
  have hcb : Disjoint c b := restrict_disjoint S T n m
  have hm : m = a * b := (restrict_mul S T m).symm
  have hn : n = c * d := (restrict_mul S T n).symm
  have hm' : m = a ⊔ b := hm.trans (sup_eq_mul_of_disjoint hab).symm
  have hn' : n = c ⊔ d := hn.trans (sup_eq_mul_of_disjoint hcd).symm
  refine ⟨a,b,c,d,hca,hbd,hab,hcd,had,hcb,hm,hn,?_,?_⟩
  · rw [← sup_eq_mul_of_disjoint had, hm', hn']
    exact le_antisymm (sup_le (sup_le le_sup_left (hbd.trans le_sup_right))
      (sup_le (hca.trans le_sup_left) le_sup_right))
      (sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_right))
  · rw [← sup_eq_mul_of_disjoint hcb]
    apply le_antisymm
    · let z := m ⊓ n
      have hz : z = restrictSupport S T z ⊔ restrictSupport (fun p ↦ ¬S p) Tᶜ z :=
        (restrict_mul S T z).symm.trans (sup_eq_mul_of_disjoint (restrict_disjoint S T z z)).symm
      change z ≤ _
      rw [hz]
      exact sup_le ((restrict_mono S T inf_le_right).trans le_sup_left)
        ((restrict_mono (fun p ↦ ¬S p) Tᶜ inf_le_left).trans le_sup_right)
    · rw [hm',hn']
      exact le_inf (sup_le (hca.trans le_sup_left) le_sup_right)
        (sup_le le_sup_left (hbd.trans le_sup_right))

end NumberField.Modulus

namespace NumberField.ArithmeticProjectiveSystem
section CoordinateSquare

universe v

variable {E : Type u} [Category.{v} E] [Preadditive E]
  [HasBinaryBiproducts E]

variable {W X Y Z A B C D : E}

/-- A coordinate square of binary biproducts is bicartesian. -/
private theorem coordinate_bicartesian
    (f : W ⟶ X) (g : W ⟶ Y) (h : X ⟶ Z) (k : Y ⟶ Z)
    (sq : CommSq f g h k)
    (w : W ≅ A ⊞ B) (x : X ≅ C ⊞ B)
    (y : Y ≅ A ⊞ D) (z : Z ≅ C ⊞ D)
    (a : A ⟶ C) (b : B ⟶ D)
    (hf : f = w.hom ≫ biprod.map a (𝟙 B) ≫ x.inv)
    (hg : g = w.hom ≫ biprod.map (𝟙 A) b ≫ y.inv)
    (hh : h = x.hom ≫ biprod.map (𝟙 C) b ≫ z.inv)
    (hk : k = y.hom ≫ biprod.map a (𝟙 D) ≫ z.inv) :
    IsPullback f g h k ∧ IsPushout f g h k := by
  constructor
  · refine ⟨sq, ⟨?_⟩⟩
    refine PullbackCone.IsLimit.mk _
      (fun s => biprod.lift
        (s.snd ≫ y.hom ≫ biprod.fst)
        (s.fst ≫ x.hom ≫ biprod.snd) ≫ w.inv)
      ?_ ?_ ?_
    · intro s
      apply (cancel_mono x.hom).1
      apply biprod.hom_ext
      · simpa [hf, hh, hk] using
          (congrArg (fun t => t ≫ z.hom ≫ biprod.fst)
            s.condition).symm
      · simp [hf]
    · intro s
      apply (cancel_mono y.hom).1
      apply biprod.hom_ext
      · simp [hg]
      · simpa [hg, hh, hk] using
          congrArg (fun t => t ≫ z.hom ≫ biprod.snd)
            s.condition
    · intro s m hm₁ hm₂
      apply (cancel_mono w.hom).1
      apply biprod.hom_ext
      · simpa [hg] using
          congrArg (fun t => t ≫ y.hom ≫ biprod.fst) hm₂
      · simpa [hf] using
          congrArg (fun t => t ≫ x.hom ≫ biprod.snd) hm₁
  · refine ⟨sq, ⟨?_⟩⟩
    refine PushoutCocone.IsColimit.mk _
      (fun s => z.hom ≫ biprod.desc
        (biprod.inl ≫ x.inv ≫ s.inl)
        (biprod.inr ≫ y.inv ≫ s.inr))
      ?_ ?_ ?_
    · intro s
      apply (cancel_epi x.inv).1
      apply biprod.hom_ext'
      · simp [hh]
      · simpa [hf, hg, hh] using
          (congrArg (fun t => biprod.inr ≫ w.inv ≫ t)
            s.condition).symm
    · intro s
      apply (cancel_epi y.inv).1
      apply biprod.hom_ext'
      · simpa [hf, hg, hk] using
          congrArg (fun t => biprod.inl ≫ w.inv ≫ t)
            s.condition
      · simp [hk]
    · intro s m hm₁ hm₂
      apply (cancel_epi z.inv).1
      apply biprod.hom_ext'
      · simpa [hh] using
          congrArg (fun t => biprod.inl ≫ x.inv ≫ t) hm₁
      · simpa [hk] using
          congrArg (fun t => biprod.inr ≫ y.inv ≫ t) hm₂

/-- An invertible diagonal forces the object to be zero. -/
private theorem isZero_of_diagonal_iso (X : E)
    [IsIso (biprod.lift (𝟙 X) (𝟙 X))] : IsZero X := by
  have e : (biprod.fst : X ⊞ X ⟶ X) = biprod.snd := by
    apply (cancel_epi (biprod.lift (𝟙 X) (𝟙 X))).1
    simp
  rw [IsZero.iff_id_eq_zero]
  simpa using congrArg
    (fun t : X ⊞ X ⟶ X =>
      (biprod.inl : X ⟶ X ⊞ X) ≫ t) e

end CoordinateSquare
end NumberField.ArithmeticProjectiveSystem

namespace NumberField.ArithmeticProjectiveSystem

variable {K : Type u} [Field K] [NumberField K]

omit [NumberField K] in
private theorem mapDvd_comp (F : ArithmeticProjectiveSystem K) {a b c : Modulus K}
    (h₁ : a ≤ b) (h₂ : b ≤ c) :
    mapDvd F h₂ ≫ mapDvd F h₁ = mapDvd F (h₁.trans h₂) := by
  unfold mapDvd
  rw [← F.map_comp]
  congr 1

omit [NumberField K] in
private theorem mapDvd_id (F : ArithmeticProjectiveSystem K) (a : Modulus K) :
    mapDvd F (le_refl a) = 𝟙 (F.component a) := by
  unfold mapDvd
  rw [← F.map_id]
  congr 1

private def comparisonIso (F : ArithmeticProjectiveSystem K) (hF : IsMultiplicative F)
    {a b z : Modulus K} (ha : a ≤ z) (hb : b ≤ z) (h : Disjoint a b) (hz : z = a * b) :
    F.component z ≅ F.component a ⊞ F.component b := by
  have h' : IsIso (biprod.lift (mapDvd F ha) (mapDvd F hb)) := by
    subst z
    exact hF h
  exact asIso (biprod.lift (mapDvd F ha) (mapDvd F hb))

omit [NumberField K] in
private theorem comparisonIso_natural (F : ArithmeticProjectiveSystem K) (hF : IsMultiplicative F)
    {a b c d z t : Modulus K} (ha : a ≤ z) (hb : b ≤ z) (hc : c ≤ t) (hd : d ≤ t)
    (hab : Disjoint a b) (hcd : Disjoint c d) (hz : z = a * b) (ht : t = c * d)
    (hca : c ≤ a) (hdb : d ≤ b) (htz : t ≤ z) :
    mapDvd F htz = (comparisonIso F hF ha hb hab hz).hom ≫
      biprod.map (mapDvd F hca) (mapDvd F hdb) ≫ (comparisonIso F hF hc hd hcd ht).inv := by
  apply (cancel_mono (comparisonIso F hF hc hd hcd ht).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply biprod.hom_ext
  · simp only [Category.assoc, biprod.map_fst,
      comparisonIso, asIso_hom, biprod.lift_fst_assoc, biprod.lift_fst,
      mapDvd_comp]
  · simp only [Category.assoc, biprod.map_snd,
      comparisonIso, asIso_hom, biprod.lift_snd_assoc, biprod.lift_snd,
      mapDvd_comp]

theorem isMultiplicative_iff_isQuasiMultiplicative_and_isZero
    (F : ArithmeticProjectiveSystem K) :
    IsMultiplicative F ↔ IsQuasiMultiplicative F ∧ IsZero (F.component 1) := by
  constructor
  · intro hF
    constructor
    · intro m n
      obtain ⟨a,b,c,d,hca,hbd,hab,hcd,had,hcb,hm,hn,hs,hi⟩ := Modulus.split_square m n
      have ham : a ≤ m := hm ▸ Modulus.le_mul_right a b
      have hbm : b ≤ m := hm ▸ Modulus.le_mul_left a b
      have hcn : c ≤ n := hn ▸ Modulus.le_mul_right c d
      have hdn : d ≤ n := hn ▸ Modulus.le_mul_left c d
      have has : a ≤ m ⊔ n := hs ▸ Modulus.le_mul_right a d
      have hds : d ≤ m ⊔ n := hs ▸ Modulus.le_mul_left a d
      have hci : c ≤ m ⊓ n := hi ▸ Modulus.le_mul_right c b
      have hbi : b ≤ m ⊓ n := hi ▸ Modulus.le_mul_left c b
      let w := comparisonIso F hF has hds had hs
      let x := comparisonIso F hF hcn hdn hcd hn
      let y := comparisonIso F hF ham hbm hab hm
      let z := comparisonIso F hF hci hbi hcb hi
      have hf : mapDvd F (le_sup_right : n ≤ m ⊔ n) = w.hom ≫
          biprod.map (mapDvd F hca) (𝟙 (F.component d)) ≫ x.inv := by
        simpa only [mapDvd_id] using comparisonIso_natural F hF has hds hcn hdn had hcd hs hn
          hca (le_refl d) le_sup_right
      have hg : mapDvd F (le_sup_left : m ≤ m ⊔ n) = w.hom ≫
          biprod.map (𝟙 (F.component a)) (mapDvd F hbd) ≫ y.inv := by
        simpa only [mapDvd_id] using comparisonIso_natural F hF has hds ham hbm had hab hs hm
          (le_refl a) hbd le_sup_left
      have hh : mapDvd F (inf_le_right : m ⊓ n ≤ n) = x.hom ≫
          biprod.map (𝟙 (F.component c)) (mapDvd F hbd) ≫ z.inv := by
        simpa only [mapDvd_id] using comparisonIso_natural F hF hcn hdn hci hbi hcd hcb hn hi
          (le_refl c) hbd inf_le_right
      have hk : mapDvd F (inf_le_left : m ⊓ n ≤ m) = y.hom ≫
          biprod.map (mapDvd F hca) (𝟙 (F.component b)) ≫ z.inv := by
        simpa only [mapDvd_id] using comparisonIso_natural F hF ham hbm hci hbi hab hcb hm hi
          hca (le_refl b) inf_le_left
      have sq : CommSq (mapDvd F (le_sup_right : n ≤ m ⊔ n)) (mapDvd F (le_sup_left : m ≤ m ⊔ n))
          (mapDvd F (inf_le_right : m ⊓ n ≤ n)) (mapDvd F (inf_le_left : m ⊓ n ≤ m)) :=
        ⟨by rw [mapDvd_comp, mapDvd_comp]⟩
      obtain ⟨hp,hq⟩ := coordinate_bicartesian _ _ _ _ sq w x y z (mapDvd F hca) (mapDvd F hbd) hf hg hh hk
      exact BicartesianSq.of_isPullback_isPushout hp hq
    · have h : Disjoint (1 : Modulus K) 1 := by rw [← Modulus.bot_eq_one]; exact disjoint_bot_left
      let e := comparisonIso F hF (le_refl (1 : Modulus K)) (le_refl (1 : Modulus K)) h
        (one_mul (1 : Modulus K)).symm
      have hh : IsIso (biprod.lift (mapDvd F (le_refl (1 : Modulus K)))
          (mapDvd F (le_refl (1 : Modulus K)))) := by
        change IsIso e.hom
        infer_instance
      rw [mapDvd_id] at hh
      exact isZero_of_diagonal_iso _
  · rintro ⟨hF,hz⟩ m n h
    have hs : m ⊔ n = m * n := Modulus.sup_eq_mul_of_disjoint h
    have hi : m ⊓ n = 1 := (Modulus.disjoint_iff_gcd_eq_one m n).mp h
    have hzero : IsZero (F.component (m ⊓ n)) := hi.symm ▸ hz
    let p := (hF m n).toIsPullback
    have hp : IsIso (biprod.lift (mapDvd F (le_sup_left : m ≤ m ⊔ n))
        (mapDvd F (le_sup_right : n ≤ m ⊔ n))) := by
      refine ⟨⟨p.lift biprod.snd biprod.fst (hzero.eq_of_tgt _ _), ?_, ?_⟩⟩
      · apply p.hom_ext <;> simp [Category.assoc]
      · apply biprod.hom_ext <;> simp [Category.assoc]
    have transport (z : Modulus K) (e : m ⊔ n = z) (hm : m ≤ z) (hn : n ≤ z) :
        IsIso (biprod.lift (mapDvd F hm) (mapDvd F hn)) := by
      subst z
      exact hp
    exact transport _ hs _ _

end NumberField.ArithmeticProjectiveSystem
