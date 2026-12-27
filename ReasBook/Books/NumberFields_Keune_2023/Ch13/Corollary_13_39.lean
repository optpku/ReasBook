/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Lemma_13_24
public import NumberFields_Keune_2023.Ch13.Lemma_13_24_ProjectiveSystem
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-! # Corollary 13.18 · Keune, *Number Fields* -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace NumberField.ArithmeticProjectiveSystem

variable {K : Type u} [Field K] [NumberField K]

private theorem se_iso_first {A B : ShortComplex Ab.{u}}
    (φ : A ⟶ B) (hA : A.ShortExact) (hB : B.ShortExact)
    (h2 : IsIso φ.τ₂) (h3 : IsIso φ.τ₃) : IsIso φ.τ₁ := by
  have h2b := (ConcreteCategory.isIso_iff_bijective φ.τ₂).1 h2
  have h3b := (ConcreteCategory.isIso_iff_bijective φ.τ₃).1 h3
  have ha := (AddCommGrpCat.mono_iff_injective A.f).1 hA.mono_f
  have hb := (AddCommGrpCat.mono_iff_injective B.f).1 hB.mono_f
  have hf (x : A.X₁) : B.f (φ.τ₁ x) = φ.τ₂ (A.f x) :=
    congrArg (fun f : A.X₁ ⟶ B.X₂ ↦ f x) φ.comm₁₂
  have hg (x : A.X₂) : B.g (φ.τ₂ x) = φ.τ₃ (A.g x) :=
    congrArg (fun f : A.X₂ ⟶ B.X₃ ↦ f x) φ.comm₂₃
  apply (ConcreteCategory.isIso_iff_bijective φ.τ₁).2
  constructor
  · intro a b hab
    apply ha
    apply h2b.1
    rw [← hf, ← hf, hab]
  · intro b
    obtain ⟨x,hx⟩ := h2b.2 (B.f b)
    have hz : A.g x = 0 := by
      apply h3b.1
      rw [← hg, hx, map_zero]
      exact ShortComplex.ab_zero_apply B b
    obtain ⟨a,ha'⟩ := (ShortComplex.ab_exact_iff A).1 hA.exact x hz
    exact ⟨a,hb (by rw [hf, ha', hx])⟩

private theorem se_iso_last {A B : ShortComplex Ab.{u}}
    (φ : A ⟶ B) (hA : A.ShortExact) (hB : B.ShortExact)
    (h1 : IsIso φ.τ₁) (h2 : IsIso φ.τ₂) : IsIso φ.τ₃ := by
  have h1b := (ConcreteCategory.isIso_iff_bijective φ.τ₁).1 h1
  have h2b := (ConcreteCategory.isIso_iff_bijective φ.τ₂).1 h2
  have ha := (AddCommGrpCat.epi_iff_surjective A.g).1 hA.epi_g
  have hb := (AddCommGrpCat.epi_iff_surjective B.g).1 hB.epi_g
  have hf (x : A.X₁) : B.f (φ.τ₁ x) = φ.τ₂ (A.f x) :=
    congrArg (fun f : A.X₁ ⟶ B.X₂ ↦ f x) φ.comm₁₂
  have hg (x : A.X₂) : B.g (φ.τ₂ x) = φ.τ₃ (A.g x) :=
    congrArg (fun f : A.X₂ ⟶ B.X₃ ↦ f x) φ.comm₂₃
  apply (ConcreteCategory.isIso_iff_bijective φ.τ₃).2
  constructor
  · apply (injective_iff_map_eq_zero φ.τ₃.hom).2
    intro c hc
    obtain ⟨x,hx⟩ := ha c
    have hz : B.g (φ.τ₂ x) = 0 := by rw [hg,hx]; exact hc
    obtain ⟨b,hb'⟩ := (ShortComplex.ab_exact_iff B).1 hB.exact _ hz
    obtain ⟨a,ha'⟩ := h1b.2 b
    have hax : A.f a = x := h2b.1 (by rw [← hf,ha',hb'])
    rw [← hx,← hax]
    exact ShortComplex.ab_zero_apply A a
  · intro b
    obtain ⟨y,hy⟩ := hb b
    obtain ⟨x,hx⟩ := h2b.2 y
    exact ⟨A.g x,by rw [← hg,hx,hy]⟩

private def pairComplex (A B : ShortComplex Ab.{u}) : ShortComplex Ab.{u} :=
  ShortComplex.mk (AddCommGrpCat.ofHom (A.f.hom.prodMap B.f.hom))
    (AddCommGrpCat.ofHom (A.g.hom.prodMap B.g.hom)) (by
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro x
      exact Prod.ext (ShortComplex.ab_zero_apply A x.1) (ShortComplex.ab_zero_apply B x.2))

private theorem pairComplex_shortExact {A B : ShortComplex Ab.{u}}
    (ha : A.ShortExact) (hb : B.ShortExact) : (pairComplex A B).ShortExact := by
  refine { exact := (ShortComplex.ab_exact_iff _).2 ?_, mono_f := ?_, epi_g := ?_ }
  · intro x hx
    have h1 : A.g x.1 = 0 := congrArg Prod.fst hx
    have h2 : B.g x.2 = 0 := congrArg Prod.snd hx
    obtain ⟨a,ha'⟩ := (ShortComplex.ab_exact_iff A).1 ha.exact x.1 h1
    obtain ⟨b,hb'⟩ := (ShortComplex.ab_exact_iff B).1 hb.exact x.2 h2
    exact ⟨(a,b), Prod.ext ha' hb'⟩
  · apply (AddCommGrpCat.mono_iff_injective _).2
    intro x y hxy
    exact Prod.ext ((AddCommGrpCat.mono_iff_injective _).1 ha.mono_f (congrArg Prod.fst hxy))
      ((AddCommGrpCat.mono_iff_injective _).1 hb.mono_f (congrArg Prod.snd hxy))
  · apply (AddCommGrpCat.epi_iff_surjective _).2
    intro x
    obtain ⟨a,ha'⟩ := (AddCommGrpCat.epi_iff_surjective _).1 ha.epi_g x.1
    obtain ⟨b,hb'⟩ := (AddCommGrpCat.epi_iff_surjective _).1 hb.epi_g x.2
    exact ⟨(a,b), Prod.ext ha' hb'⟩

private def evalComplex (S : ShortComplex (ArithmeticProjectiveSystem K)) (m : Modulus K) :
    ShortComplex Ab.{u} :=
  S.map ((evaluation (Modulus K)ᵒᵖ Ab.{u}).obj (op m))

private theorem evalComplex_shortExact {S : ShortComplex (ArithmeticProjectiveSystem K)}
    (hS : S.ShortExact) (m : Modulus K) : (evalComplex S m).ShortExact :=
  hS.map_of_exact _

private def comparisonMap (F : ArithmeticProjectiveSystem K) (m n : Modulus K) :
    F.component (m*n) ⟶ AddCommGrpCat.of (F.component m × F.component n) :=
  AddCommGrpCat.ofHom ((mapDvd F (Modulus.le_mul_right m n)).hom.prod
    (mapDvd F (Modulus.le_mul_left m n)).hom)

private theorem comparisonMap_comp_inv (F : ArithmeticProjectiveSystem K) (m n : Modulus K) :
    comparisonMap F m n ≫ (AddCommGrpCat.biprodIsoProd _ _).inv =
      biprod.lift (mapDvd F (Modulus.le_mul_right m n)) (mapDvd F (Modulus.le_mul_left m n)) := by
  apply biprod.hom_ext
  · rw [Category.assoc, AddCommGrpCat.biprodIsoProd_inv_comp_fst, biprod.lift_fst]
    rfl
  · rw [Category.assoc, AddCommGrpCat.biprodIsoProd_inv_comp_snd, biprod.lift_snd]
    rfl

private theorem comparisonMap_iso_iff (F : ArithmeticProjectiveSystem K) (m n : Modulus K) :
    IsIso (comparisonMap F m n) ↔
      IsIso (biprod.lift (mapDvd F (Modulus.le_mul_right m n)) (mapDvd F (Modulus.le_mul_left m n))) := by
  rw [← comparisonMap_comp_inv F m n]
  constructor
  · intro h
    infer_instance
  · intro h
    exact IsIso.of_isIso_comp_right (comparisonMap F m n) (AddCommGrpCat.biprodIsoProd _ _).inv

private def diagramComparison (S : ShortComplex (ArithmeticProjectiveSystem K)) (m n : Modulus K) :
    evalComplex S (m*n) ⟶ pairComplex (evalComplex S m) (evalComplex S n) where
  τ₁ := comparisonMap S.X₁ m n
  τ₂ := comparisonMap S.X₂ m n
  τ₃ := comparisonMap S.X₃ m n
  comm₁₂ := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    apply Prod.ext
    · exact congrArg (fun f : S.X₁.component (m*n) ⟶ S.X₂.component m ↦ f x)
        (S.f.naturality ((homOfLE (Modulus.le_mul_right m n)).op))
    · exact congrArg (fun f : S.X₁.component (m*n) ⟶ S.X₂.component n ↦ f x)
        (S.f.naturality ((homOfLE (Modulus.le_mul_left m n)).op))
  comm₂₃ := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    apply Prod.ext
    · exact congrArg (fun f : S.X₂.component (m*n) ⟶ S.X₃.component m ↦ f x)
        (S.g.naturality ((homOfLE (Modulus.le_mul_right m n)).op))
    · exact congrArg (fun f : S.X₂.component (m*n) ⟶ S.X₃.component n ↦ f x)
        (S.g.naturality ((homOfLE (Modulus.le_mul_left m n)).op))

theorem isMultiplicative_X₁_of_shortExact
    {S : ShortComplex (ArithmeticProjectiveSystem K)} (hS : S.ShortExact)
    (h₂ : IsMultiplicative S.X₂) (h₃ : IsMultiplicative S.X₃) :
    IsMultiplicative S.X₁ := by
  intro m n h
  let φ := diagramComparison S m n
  have hj : IsIso φ.τ₂ := (comparisonMap_iso_iff S.X₂ m n).2 (h₂ h)
  have hk : IsIso φ.τ₃ := (comparisonMap_iso_iff S.X₃ m n).2 (h₃ h)
  apply (comparisonMap_iso_iff S.X₁ m n).1
  exact se_iso_first φ (evalComplex_shortExact hS _) (pairComplex_shortExact
    (evalComplex_shortExact hS _) (evalComplex_shortExact hS _)) hj hk

theorem isMultiplicative_X₂_of_shortExact
    {S : ShortComplex (ArithmeticProjectiveSystem K)} (hS : S.ShortExact)
    (h₁ : IsMultiplicative S.X₁) (h₃ : IsMultiplicative S.X₃) :
    IsMultiplicative S.X₂ := by
  intro m n h
  let φ := diagramComparison S m n
  have hj : IsIso φ.τ₁ := (comparisonMap_iso_iff S.X₁ m n).2 (h₁ h)
  have hk : IsIso φ.τ₃ := (comparisonMap_iso_iff S.X₃ m n).2 (h₃ h)
  apply (comparisonMap_iso_iff S.X₂ m n).1
  exact ShortComplex.isIso₂_of_shortExact_of_isIso₁₃' φ (evalComplex_shortExact hS _) (pairComplex_shortExact
    (evalComplex_shortExact hS _) (evalComplex_shortExact hS _)) hj hk

theorem isMultiplicative_X₃_of_shortExact
    {S : ShortComplex (ArithmeticProjectiveSystem K)} (hS : S.ShortExact)
    (h₁ : IsMultiplicative S.X₁) (h₂ : IsMultiplicative S.X₂) :
    IsMultiplicative S.X₃ := by
  intro m n h
  let φ := diagramComparison S m n
  have hj : IsIso φ.τ₁ := (comparisonMap_iso_iff S.X₁ m n).2 (h₁ h)
  have hk : IsIso φ.τ₂ := (comparisonMap_iso_iff S.X₂ m n).2 (h₂ h)
  apply (comparisonMap_iso_iff S.X₃ m n).1
  exact se_iso_last φ (evalComplex_shortExact hS _) (pairComplex_shortExact
    (evalComplex_shortExact hS _) (evalComplex_shortExact hS _)) hj hk

theorem isZero_component_one_iff_of_shortExact
    {S : ShortComplex (ArithmeticProjectiveSystem K)} (hS : S.ShortExact) :
    IsZero (S.X₂.component 1) ↔
      IsZero (S.X₁.component 1) ∧ IsZero (S.X₃.component 1) := by
  let A := evalComplex S 1
  have ha := evalComplex_shortExact hS 1
  change IsZero A.X₂ ↔ IsZero A.X₁ ∧ IsZero A.X₃
  simp only [AddCommGrpCat.isZero_iff_subsingleton]
  constructor
  · intro h
    exact ⟨⟨fun a b ↦ (AddCommGrpCat.mono_iff_injective _).1 ha.mono_f (h.elim _ _)⟩,
      ⟨fun a b ↦ by
        obtain ⟨x,hx⟩ := (AddCommGrpCat.epi_iff_surjective _).1 ha.epi_g a
        obtain ⟨y,hy⟩ := (AddCommGrpCat.epi_iff_surjective _).1 ha.epi_g b
        rw [← hx,← hy,h.elim x y]⟩⟩
  · rintro ⟨h1,h3⟩
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨x,hx⟩ := (ShortComplex.ab_exact_iff A).1 ha.exact a (h3.elim _ _)
    obtain ⟨y,hy⟩ := (ShortComplex.ab_exact_iff A).1 ha.exact b (h3.elim _ _)
    rw [← hx,← hy,h1.elim x y]

example {S : ShortComplex (ArithmeticProjectiveSystem K)} (hS : S.ShortExact) :
    (S.map ((evaluation (Modulus K)ᵒᵖ Ab.{u}).obj (op (1 : Modulus K)))).ShortExact :=
  hS.map_of_exact _

end NumberField.ArithmeticProjectiveSystem

end

end
