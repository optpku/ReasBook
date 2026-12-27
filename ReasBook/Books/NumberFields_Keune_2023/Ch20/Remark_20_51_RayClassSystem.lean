/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch20.Remark_20_51_RayClassTransitions
public import NumberFields_Keune_2023.Ch13.Proposition_13_35
import Mathlib.LinearAlgebra.Countable
import Mathlib.Data.Countable.Basic

@[expose] public section

open scoped NumberField nonZeroDivisors

noncomputable section

universe u

namespace NumberField
namespace Modulus
variable {K : Type u} [Field K] [NumberField K]

theorem RayClassGroup.transition_surjective {𝔪 𝔫 : Modulus K} (h : 𝔪 ≤ 𝔫) :
    Function.Surjective (RayClassGroup.transition h) :=
  RayClassGroup.transition_surjective_of_dvd ((le_iff_dvd _ _).1 h)

/-- The inverse limit `lim←_𝔪 Cℓ_𝔪(K)` of the ray class groups of `K`: the subgroup of the
product of the groups `Cℓ_𝔪(K)` over all moduli consisting of the compatible families `f`, i.e.
those with `RayClassGroup.transition h (f 𝔫) = f 𝔪` for every `𝔪 ≤ 𝔫`. -/
noncomputable def rayClassLimit (K : Type u) [Field K] [NumberField K] :
    Subgroup (∀ 𝔪 : Modulus K, 𝔪.RayClassGroup) where
  carrier := {f | ∀ ⦃𝔪 𝔫 : Modulus K⦄ (h : 𝔪 ≤ 𝔫),
    RayClassGroup.transition h (f 𝔫) = f 𝔪}
  mul_mem' := by
    intro f g hf hg 𝔪 𝔫 h
    change RayClassGroup.transition h (f 𝔫 * g 𝔫) = f 𝔪 * g 𝔪
    rw [map_mul, hf h, hg h]
  one_mem' := by
    intro 𝔪 𝔫 h
    exact map_one (RayClassGroup.transition h)
  inv_mem' := by
    intro f hf 𝔪 𝔫 h
    change RayClassGroup.transition h (f 𝔫)⁻¹ = (f 𝔪)⁻¹
    rw [map_inv, hf h]

/-- The projection `lim←_𝔪 Cℓ_𝔪(K) →* Cℓ_𝔪(K)` of the inverse limit onto the component attached
to a modulus `𝔪`. -/
noncomputable def rayClassLimit.proj (𝔪 : Modulus K) :
    rayClassLimit K →* 𝔪.RayClassGroup where
  toFun f := f.1 𝔪
  map_one' := rfl
  map_mul' := fun _ _ => rfl

/-- The projection of the ray class limit to `Cℓ_𝔪(K)` is evaluation of a compatible family at
`𝔪`. -/
@[simp]
theorem rayClassLimit.proj_apply (𝔪 : Modulus K) (f : rayClassLimit K) :
    rayClassLimit.proj 𝔪 f = f.1 𝔪 := rfl

/-- Membership in the ray class limit: a family `f` of elements of the ray class groups lies in
`rayClassLimit K` exactly when it is compatible with the transition maps, i.e.
`RayClassGroup.transition h (f 𝔫) = f 𝔪` for all `𝔪 ≤ 𝔫`. -/
theorem rayClassLimit.mem_iff (f : ∀ 𝔪 : Modulus K, 𝔪.RayClassGroup) :
    f ∈ rayClassLimit K ↔ ∀ ⦃𝔪 𝔫 : Modulus K⦄ (h : 𝔪 ≤ 𝔫),
      RayClassGroup.transition h (f 𝔫) = f 𝔪 := Iff.rfl

/-- Extensionality for the ray class limit: two elements of `lim←_𝔪 Cℓ_𝔪(K)` are equal as soon as
they have the same projection to every `Cℓ_𝔪(K)`. -/
theorem rayClassLimit.ext {f g : rayClassLimit K}
    (h : ∀ 𝔪 : Modulus K, rayClassLimit.proj 𝔪 f = rayClassLimit.proj 𝔪 g) : f = g := Subtype.ext (funext h)

/-- The projections of the ray class limit form a cone over the ray class system:
`RayClassGroup.transition h (rayClassLimit.proj 𝔫 f) = rayClassLimit.proj 𝔪 f` for every
`𝔪 ≤ 𝔫`. -/
theorem rayClassLimit.proj_compat {𝔪 𝔫 : Modulus K} (h : 𝔪 ≤ 𝔫) (f : rayClassLimit K) :
    RayClassGroup.transition h (rayClassLimit.proj 𝔫 f) = rayClassLimit.proj 𝔪 f := by
  exact f.2 h

private theorem exists_compatible_family
    {P : Type*} [SemilatticeSup P] [OrderBot P] [Countable P]
    (A : P → Type*) [∀ p, Group (A p)]
    (f : ∀ {p q : P}, p ≤ q → A q →* A p)
    (fid : ∀ p, f (le_refl p) = MonoidHom.id (A p))
    (fcomp : ∀ {p q r : P} (h : p ≤ q) (k : q ≤ r),
      f (h.trans k) = (f h).comp (f k))
    (surj : ∀ {p q : P} (h : p ≤ q), Function.Surjective (f h))
    (p₀ : P) (x₀ : A p₀) :
    ∃ x : ∀ p, A p, x p₀ = x₀ ∧
      ∀ {p q : P} (h : p ≤ q), f h (x q) = x p := by
  classical
  letI : Nonempty P := ⟨p₀⟩
  obtain ⟨e, he⟩ := exists_surjective_nat P
  let c : ℕ → P := Nat.rec (motive := fun _ => P) p₀
    (fun n p => p ⊔ e n)
  have step (n : ℕ) : c n ≤ c (n + 1) := le_sup_left
  have mc : Monotone c := monotone_nat_of_le_succ step
  have cofinal (p : P) : ∃ n, p ≤ c n := by
    obtain ⟨n, rfl⟩ := he p
    exact ⟨n + 1, le_sup_right⟩
  let y : ∀ n, A (c n) := Nat.rec (motive := fun n => A (c n)) x₀
    (fun n a => (surj (step n) a).choose)
  have ys (n : ℕ) : f (step n) (y (n + 1)) = y n :=
    (surj (step n) (y n)).choose_spec
  have yc (i j : ℕ) (h : i ≤ j) : f (mc h) (y j) = y i := by
    induction h with
    | refl => rw [fid, MonoidHom.id_apply]
    | @step j h ih =>
      rw [fcomp (mc h) (step j), MonoidHom.comp_apply, ys, ih]
  choose idx hi using cofinal
  let x : ∀ p, A p := fun p => f (hi p) (y (idx p))
  have up (p : P) (i j : ℕ) (h : p ≤ c i) (k : i ≤ j) :
      f h (y i) = f (h.trans (mc k)) (y j) := by
    rw [fcomp h (mc k), MonoidHom.comp_apply, yc i j k]
  have eval (p : P) (n : ℕ) (h : p ≤ c n) :
      x p = f h (y n) := by
    rcases le_total (idx p) n with k | k
    · exact up p (idx p) n (hi p) k
    · exact (up p n (idx p) h k).symm
  refine ⟨x, ?_, ?_⟩
  · rw [eval p₀ 0 (le_refl p₀)]
    change f (le_refl p₀) x₀ = x₀
    rw [fid, MonoidHom.id_apply]
  · intro p q h
    rw [eval p (idx q) (h.trans (hi q)), fcomp h (hi q),
      MonoidHom.comp_apply]

private theorem modulus_countable (K : Type u) [Field K] [NumberField K] : Countable (Modulus K) := by
  classical
  letI : Countable (𝓞 K) := Finsupp.Countable.of_moduleFinite (R := ℤ) (M := 𝓞 K)
  let span : Finset (𝓞 K) → Ideal (𝓞 K) := fun s ↦ Ideal.span (s : Set (𝓞 K))
  have hspan : Function.Surjective span := by
    intro I
    obtain ⟨s,hs⟩ := IsNoetherian.noetherian (I : Submodule (𝓞 K) (𝓞 K))
    exact ⟨s,hs⟩
  letI : Countable (Ideal (𝓞 K)) := hspan.countable
  letI := Fintype.ofFinite (InfinitePlace K)
  let f : Modulus K → Ideal (𝓞 K) × Set (InfinitePlace K) := fun m ↦ (m.finitePart,m.infinitePart)
  have hf : Function.Injective f := fun m n h ↦ modulus_ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  exact hf.countable

/-- The projection `lim←_𝔪 Cℓ_𝔪(K) →* Cℓ_𝔪(K)` of the inverse limit onto the component attached
to any modulus `𝔪` is surjective, the ray class groups being finite and the transition maps
surjective. -/
theorem rayClassLimit.proj_surjective (𝔪 : Modulus K) :
    Function.Surjective (rayClassLimit.proj 𝔪) := by
  letI : Countable (Modulus K) := modulus_countable K
  intro x
  obtain ⟨f, hx, hf⟩ := exists_compatible_family (fun m : Modulus K ↦ m.RayClassGroup)
    (@RayClassGroup.transition K _ _) RayClassGroup.transition_id
    (fun h k ↦ (RayClassGroup.transition_comp h k).symm)
    (fun h ↦ RayClassGroup.transition_surjective h) 𝔪 x
  exact ⟨⟨f, fun _ _ h ↦ hf h⟩, hx⟩

/-- A ray character is pulled back to the inverse limit along its level projection. -/
def rayCharacterPullback (m : Modulus K) :
    DirichletChar K m →* (rayClassLimit K →* ℂˣ) where
  toFun χ := χ.comp (rayClassLimit.proj m)
  map_one' := by
    apply MonoidHom.ext
    intro f
    rfl
  map_mul' := by
    intro χ ψ
    apply MonoidHom.ext
    intro f
    rfl

private theorem rayCharacterPullback_comp_transition_aux {m n : Modulus K} (h : m ≤ n)
    (χ : DirichletChar K m) : rayCharacterPullback n (χ.comp (RayClassGroup.transition h)) =
      rayCharacterPullback m χ := by
  apply MonoidHom.ext
  intro f
  exact congrArg χ (f.2 h)

/-- The global character group is the directed union of the ray character groups,
realized inside the characters of the compatible ray class families. -/
def globalRayCharacters (K : Type u) [Field K] [NumberField K] :
    Subgroup (rayClassLimit K →* ℂˣ) where
  carrier := {χ | ∃ m : Modulus K, χ ∈ (rayCharacterPullback m).range}
  one_mem' := by
    exact ⟨1,1, map_one _⟩
  mul_mem' := by
    rintro f g ⟨m,χ,rfl⟩ ⟨n,ψ,rfl⟩
    refine ⟨m ⊔ n, (χ.comp (RayClassGroup.transition le_sup_left)) * (ψ.comp (RayClassGroup.transition le_sup_right)), ?_⟩
    rw [map_mul, rayCharacterPullback_comp_transition_aux, rayCharacterPullback_comp_transition_aux]
  inv_mem' := by
    rintro f ⟨m,χ,rfl⟩
    exact ⟨m,χ⁻¹,map_inv _ _⟩

/-- The characters representable at level m. -/
abbrev levelRayCharacters (m : Modulus K) : Subgroup (rayClassLimit K →* ℂˣ) :=
  (rayCharacterPullback m).range

end Modulus

end NumberField
