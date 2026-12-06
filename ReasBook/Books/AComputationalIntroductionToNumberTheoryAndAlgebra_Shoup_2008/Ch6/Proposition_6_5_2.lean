/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Theorem_6_2_3
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Definition_6_4_3_Isomorphism
public meta import Mathlib.Tactic

open QuotientAddGroup

universe u

namespace Ch6

public section

/-- Auxiliary congruence: with `ker (zmultiplesHom G g) = zmultiples N` and `N ≠ 0`, the two integer
multiples `k • g` and `l • g` agree exactly when `k` and `l` are congruent modulo `N`. This is the
direct translation of "`ρ̄` kills precisely the multiples of `n`". -/
theorem zmultiplesHom_eq_iff_dvd_sub {G : Type u} [AddGroup G] (g : G) {N : ℕ} (hN : N ≠ 0)
    (hker : (zmultiplesHom G g).ker = AddSubgroup.zmultiples (N : ℤ)) (k l : ℤ) :
    k • g = l • g ↔ (N : ℤ) ∣ l - k := sorry

/-- Helper homomorphism: given `ker (zmultiplesHom G g) = zmultiples N`, the additive map
`ZMod N →+ G` sending `[z]_N` to `z • g`, obtained by factoring `ρ = zmultiplesHom G g` through its
kernel. It becomes the isomorphism `zmultiplesHom_quotientAddEquiv` when `g` generates `G`. -/
noncomputable def zmultiplesHom_quotient_lift {G : Type u} [AddGroup G] (g : G) (N : ℕ)
    (hker : (zmultiplesHom G g).ker = AddSubgroup.zmultiples (N : ℤ)) : ZMod N →+ G :=
  (QuotientAddGroup.lift (AddSubgroup.zmultiples (N : ℤ)) (zmultiplesHom G g) hker.ge).comp
    (Int.quotientZMultiplesNatEquivZMod N).symm.toAddMonoidHom

/-- Helper evaluation: the projected map sends the class `[z]_N` to the source value `z • g`. -/
theorem zmultiplesHom_quotient_lift_intCast {G : Type u} [AddGroup G] (g : G) (N : ℕ) (hN : 0 < N)
    (hker : (zmultiplesHom G g).ker = AddSubgroup.zmultiples (N : ℤ)) (k : ℤ) :
    zmultiplesHom_quotient_lift g N hker (k : ZMod N) = k • g := sorry

/-- Helper injectivity: the projected map is injective, because `ker ρ = nℤ` classifies the classes
of `ZMod n` (Theorem 6.9). -/
theorem zmultiplesHom_quotient_lift_injective {G : Type u} [AddGroup G] (g : G) (N : ℕ)
    (hN : 0 < N) (hker : (zmultiplesHom G g).ker = AddSubgroup.zmultiples (N : ℤ)) :
    Function.Injective (zmultiplesHom_quotient_lift g N hker) := sorry

/-- Helper surjectivity: the projected map is surjective, because `g` generates `G` so `ρ` is
surjective. -/
theorem zmultiplesHom_quotient_lift_surjective {G : Type u} [AddGroup G] (g : G)
    (hg : AddSubgroup.zmultiples g = ⊤) (N : ℕ)
    (hker : (zmultiplesHom G g).ker = AddSubgroup.zmultiples (N : ℤ)) :
    Function.Surjective (zmultiplesHom_quotient_lift g N hker) := sorry

/-- Helper kernel classification: the two point classes `[k]_N` and `[l]_N` map to the same element
of `G` iff `k ≡ l (mod N)`, i.e. the kernel of the map is exactly `N ℤ / N ℤ`. -/
theorem zmultiplesHom_quotient_lift_eq_iff {G : Type u} [AddGroup G] (g : G) (N : ℕ) (hN : 0 < N)
    (hker : (zmultiplesHom G g).ker = AddSubgroup.zmultiples (N : ℤ)) (k l : ℤ) :
    zmultiplesHom_quotient_lift g N hker (k : ZMod N) =
      zmultiplesHom_quotient_lift g N hker (l : ZMod N) ↔
      (N : ℤ) ∣ l - k := sorry

/-- Construction of the isomorphism `ρ̄ : ZMod N ≃+ G`, `[z]_N ↦ z • g`, from a generator `g` of
`G` and the kernel identification `ker ρ = nℤ` with `n = N > 0`. The source-facing assertion that
this map is an isomorphism is `zmultiplesHom_quotientAddEquiv_isIso`. -/
noncomputable def zmultiplesHom_quotientAddEquiv {G : Type u} [AddGroup G] (g : G)
    (hg : AddSubgroup.zmultiples g = ⊤) (N : ℕ) (hN : 0 < N)
    (hker : (zmultiplesHom G g).ker = AddSubgroup.zmultiples (N : ℤ)) : ZMod N ≃+ G :=
  AddEquiv.ofBijective (zmultiplesHom_quotient_lift g N hker)
    ⟨zmultiplesHom_quotient_lift_injective g N hN hker,
     zmultiplesHom_quotient_lift_surjective g hg N hker⟩

/-- Companion: the underlying additive homomorphism of the isomorphism `ρ̄` is the projected map
`zmultiplesHom_quotient_lift`. -/
theorem zmultiplesHom_quotientAddEquiv_lift {G : Type u} [AddGroup G] (g : G)
    (hg : AddSubgroup.zmultiples g = ⊤) (N : ℕ) (hN : 0 < N)
    (hker : (zmultiplesHom G g).ker = AddSubgroup.zmultiples (N : ℤ)) (x : ZMod N) :
    zmultiplesHom_quotientAddEquiv g hg N hN hker x = zmultiplesHom_quotient_lift g N hker x :=
  AddEquiv.ofBijective_apply _ _ x

/-- Companion: the isomorphism `ρ̄` sends the class `[z]_N` to `z • g`. -/
theorem zmultiplesHom_quotientAddEquiv_intCast {G : Type u} [AddGroup G] (g : G)
    (hg : AddSubgroup.zmultiples g = ⊤) (N : ℕ) (hN : 0 < N)
    (hker : (zmultiplesHom G g).ker = AddSubgroup.zmultiples (N : ℤ)) (k : ℤ) :
    zmultiplesHom_quotientAddEquiv g hg N hN hker (k : ZMod N) = k • g := sorry

/-- Companion: the inverse isomorphism `ρ̄⁻¹ : G →+ ZMod N` sends `k • g` to the class `[k]_N`,
the source "based on this isomorphism" computation. -/
theorem zmultiplesHom_quotientAddEquiv_symm_apply_zsmul {G : Type u} [AddGroup G] (g : G)
    (hg : AddSubgroup.zmultiples g = ⊤) (N : ℕ) (hN : 0 < N)
    (hker : (zmultiplesHom G g).ker = AddSubgroup.zmultiples (N : ℤ)) (k : ℤ) :
    (zmultiplesHom_quotientAddEquiv g hg N hN hker).symm (k • g) = (k : ZMod N) := sorry

/-- Helper, the kernel-form step from Theorem 6.9 / Theorem 6.2.3: if the kernel of
`ρ = zmultiplesHom G g` is nontrivial, then it is `zmultiples (N : ℤ)` for some positive integer
`N`. -/
theorem zmultiplesHom_nonzero_ker_exists_pos {G : Type u} [AddGroup G] (g : G)
    (hne : (zmultiplesHom G g).ker ≠ ⊥) :
    ∃ N : ℕ, 0 < N ∧ (zmultiplesHom G g).ker = AddSubgroup.zmultiples (N : ℤ) :=
  sorry

/-- Proposition 6.5.2: Case 2 of the classification of cyclic groups. If `g` generates the
additive group `G` and `ker ρ ≠ {0}`, then by Theorem 6.9 `ker ρ = nℤ` for some `n > 0`, and by
Theorem 6.23 the map `ρ̄ : ZMod n → G` sending `[z]_n` to `z • g` is an isomorphism of `ZMod n`
with `G`. -/
theorem zmultiplesHom_quotientAddEquiv_isIso {G : Type u} [AddGroup G] (g : G)
    (hg : AddSubgroup.zmultiples g = ⊤) (N : ℕ) (hN : 0 < N)
    (hker : (zmultiplesHom G g).ker = AddSubgroup.zmultiples (N : ℤ)) :
    IsIsomorphic (ZMod N) G ∧
      ∀ z : ℤ, zmultiplesHom_quotientAddEquiv g hg N hN hker (z : ZMod N) = z • g :=
  sorry

/-- Companion, existence form: a cyclic additive group with nontrivial kernel of `ρ` is isomorphic
to `ZMod N` for some `N > 0`. -/
theorem isIsomorphic_zmod_of_nonzero_ker {G : Type u} [AddGroup G] (g : G)
    (hg : AddSubgroup.zmultiples g = ⊤) (hne : (zmultiplesHom G g).ker ≠ ⊥) :
    ∃ N : ℕ, 0 < N ∧ IsIsomorphic (ZMod N) G :=
  sorry

end

end Ch6
