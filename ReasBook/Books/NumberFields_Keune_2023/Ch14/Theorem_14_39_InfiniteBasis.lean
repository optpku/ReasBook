/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Theorem_14_39_SUnits
public import NumberFields_Keune_2023.Ch12.Theorem_12_59_Units

@[expose] public noncomputable section
universe u
open scoped NumberField Pointwise nonZeroDivisors
open IsDedekindDomain
namespace NumberField.NFHasse
open NFGlobal NumberField.Units InfinitePlace
set_option backward.isDefEq.respectTransparency false
section
variable (K L : Type u) [Field K] [Field L] [Algebra K L] [NumberField K] [NumberField L]
variable {G : Type u} [CommGroup G] [Fintype G]

set_option maxHeartbeats 1500000 in
open scoped Classical in
lemma infinite_basis [MulDistribMulAction G (𝓞 L)ˣ] (e : G ≃* Gal(L/K))
    (he : ∀ (g : G) (u : (𝓞 L)ˣ), ((g • u : (𝓞 L)ˣ) : L) = e g (u : L)) :
    ∃ a : InfinitePlace L → Additive (𝓞 L)ˣ,
      (∀ (g : G) w, a (e g • w) = Additive.ofMul (g • (a w).toMul)) ∧
      Function.Injective (lattice a) ∧ (lattice a).range.index ≠ 0 := by
  classical
  choose u hu using dirichletUnitTheorem.exists_unit L
  let a (w : InfinitePlace L) : Additive (𝓞 L)ˣ :=
    Additive.ofMul (∏ g : G,g • u ((e g)⁻¹ • w))
  have h (x y : InfinitePlace L) (hne : x ≠ y) : logarithm L x (a y) < 0 := by
    have ht : a y = ∑ g : G,Additive.ofMul (g • u ((e g)⁻¹ • y)) := ofMul_prod ..
    rw [ht,map_sum]
    apply Finset.sum_neg _ Finset.univ_nonempty
    intro g _
    change (x.mult:ℝ) * Real.log (x ((g • u ((e g)⁻¹ • y) : (𝓞 L)ˣ) : L)) < 0
    rw [he]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast mult_pos (w := x))
      (hu _ _ (fun h => hne (MulAction.injective ((e g)⁻¹) h)))
  have hi := lattice_inj a (logarithm L) h (fun y => sum_mult_mul_log (a y).toMul)
  refine ⟨a,?_,hi,lattice_index _ hi ?_⟩
  · intro g w
    unfold a
    apply Additive.ofMul.injective.eq_iff.mpr
    change (∏ i : G,i • u ((e i)⁻¹ • e g • w)) = g • (∏ i : G,i • u ((e i)⁻¹ • w))
    rw [Finset.smul_prod',← Equiv.prod_comp (Equiv.mulLeft g)]
    apply Finset.prod_congr rfl
    intro i _
    change (g*i) • u ((e (g*i))⁻¹ • e g • w) = _
    rw [map_mul,mul_inv_rev,mul_smul,mul_smul,inv_smul_smul]
  · let f := LinearMap.fst ℤ (Additive (𝓞 L)ˣ) ℤ
    have ht := (LinearMap.ker f).finrank_quotient_add_finrank
    rw [(f.quotKerEquivOfSurjective (fun x => ⟨(x,0),rfl⟩)).finrank_eq] at ht
    unfold f at ht
    rw [LinearMap.ker_fst,LinearMap.finrank_range_of_inj (f := LinearMap.inr ℤ (Additive (𝓞 L)ˣ) ℤ) (fun _ _ h => congrArg Prod.snd h),
      NumberField.Units.finrank_eq,NumberField.Units.rank,Module.finrank_self] at ht
    rw [← ht]
    have := Fintype.card_pos (α := InfinitePlace L)
    omega

end
variable {L : Type u} [Field L] [NumberField L] (t : Finset (HeightOneSpectrum (𝓞 L)))
def regular_enlarged :
    (Additive (𝓞 L)ˣ × ℤ) →+ Additive (divisor t).ker × ℤ :=
  (regular t).prodMap (AddMonoidHom.id _)
def projection : (Additive (divisor t).ker × ℤ) →+ (t → ℤ) :=
  (valuation_vector t).comp (AddMonoidHom.fst _ _)

lemma enlarged_inj : Function.Injective (regular_enlarged t) :=
  fun _ _ h => Prod.ext (regular_inj t (congrArg Prod.fst h)) (congrArg (fun z : Additive (divisor t).ker × ℤ => z.2) h)

lemma enlarged_exact : (regular_enlarged t).range = (projection t).ker := by
  ext a
  constructor
  · rintro ⟨b,rfl⟩
    exact (show regular t b.1 ∈ (valuation_vector t).ker by
      rw [← regular_exact]
      exact ⟨b.1,rfl⟩)
  · intro h
    have he : a.1 ∈ (regular t).range := by rw [regular_exact];exact h
    obtain ⟨b,hb⟩ := he
    exact ⟨(b,a.2),Prod.ext hb rfl⟩

lemma infinite_index {X : Type*} [AddCommGroup X] (i : X →+ Additive (𝓞 L)ˣ × ℤ)
    (h : i.range.index ≠ 0) :
    ((regular_enlarged t).comp i).range.relIndex (projection t).ker ≠ 0 := by
  rw [AddMonoidHom.range_comp,← enlarged_exact,← AddSubgroup.index_comap,
    AddSubgroup.comap_map_eq_self_of_injective (enlarged_inj t)]
  exact h
end NumberField.NFHasse
