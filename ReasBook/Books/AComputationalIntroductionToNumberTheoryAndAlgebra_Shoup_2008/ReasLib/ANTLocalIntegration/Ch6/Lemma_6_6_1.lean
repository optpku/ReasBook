/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.ZMod.QuotientGroup
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Definition_6_5_1
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Fin.Tuple.Basic

/-! # Lemma 6 6 1: source-faithful local Statement stage.
Proof obligations may remain `sorry`; no proof completion is asserted. -/

@[expose] public section

namespace ANT.Ch6

/-- The JSON contains only the introductory prose before Lemma 6.46. The full
source lemma gives the existence portion of the invariant-factor theorem. -/
theorem finite_abelian_invariant_factors_existence (G : Type*) [AddCommGroup G]
    [Finite G] (hG : 1 < Nat.card G) :
    ∃ t : ℕ, 0 < t ∧ ∃ m : Fin t → ℕ,
      (∀ i, 1 < m i) ∧
      (∀ i j, i.val + 1 = j.val → m i ∣ m j) ∧
      Nonempty (G ≃+ (∀ i : Fin t, ZMod (m i))) ∧
      (∀ i, i.val + 1 = t → m i = AddMonoid.exponent G) := by
        classical
        have split (A : Type _) [CommGroup A] [Finite A] (hA : 1 < Nat.card A) :
            ∃ (K : Subgroup A), Nat.card K < Nat.card A ∧
              Nonempty (A ≃* Multiplicative (ZMod (Monoid.exponent A)) × K) := by
          let M := Monoid.exponent A
          letI : NeZero M := ⟨Monoid.exponent_ne_zero_of_finite⟩
          have hM : 1 < M := by
            by_contra h
            have h1 : M = 1 := by
              have := NeZero.pos M
              omega
            letI : Subsingleton A := (Monoid.exp_eq_one_iff.mp h1)
            simp at hA
          obtain ⟨a, ha⟩ := Monoid.exists_orderOf_eq_exponent (Monoid.ExponentExists.of_finite (G := A))
          let H := Subgroup.zpowers a
          let B := rootsOfUnity M ℂ
          have hH : Nat.card H = M := (Nat.card_zpowers a).trans ha
          letI : IsCyclic H := Subgroup.isCyclic_zpowers a
          have hroot := Complex.isPrimitiveRoot_exp M (NeZero.ne M)
          letI : HasEnoughRootsOfUnity ℂ M := ⟨⟨_,hroot⟩, rootsOfUnity.isCyclic ℂ M⟩
          have hB : Nat.card B = M := hroot.card_rootsOfUnity
          let eH : Multiplicative (ZMod M) ≃* H := by
            rw [← hH]
            exact zmodCyclicMulEquiv inferInstance
          let eB : Multiplicative (ZMod M) ≃* B := by
            rw [← hB]
            exact zmodCyclicMulEquiv inferInstance
          let e : H ≃* B := eH.symm.trans eB
          obtain ⟨χ,hχ⟩ := (MonoidHom.restrict_surjective ℂ H) (B.subtype.comp e.toMonoidHom)
          let χB : A →* B := χ.codRestrict B (fun x => by
            apply (mem_rootsOfUnity M (χ x)).mpr
            rw [← map_pow, Monoid.pow_exponent_eq_one, map_one])
          let ρ : A →* H := e.symm.toMonoidHom.comp χB
          have ρH (h : H) : ρ h = h := by
            have he : χB h = e h := by
              apply Subtype.ext
              exact DFunLike.congr_fun hχ h
            change e.symm (χB h) = h
            rw [he,e.symm_apply_apply]
          let K := ρ.ker
          let f : A ≃* H × K :=
            { toFun := fun x => ⟨ρ x,⟨x * ((ρ x : H) : A)⁻¹, by
                apply MonoidHom.mem_ker.mpr
                rw [map_mul,map_inv,ρH,mul_inv_cancel]⟩⟩
              invFun := fun x => (x.2 : A) * (x.1 : A)
              left_inv := fun x => by simp [mul_assoc]
              right_inv := fun x => by
                have hx : ρ (x.2 : A) = 1 := x.2.property
                have hm : ρ ((x.2 : A) * (x.1 : A)) = x.1 := by rw [map_mul,hx,ρH,one_mul]
                apply Prod.ext
                · exact hm
                · apply Subtype.ext
                  change ((x.2 : A) * (x.1 : A)) * (↑(ρ ((x.2 : A) * (x.1 : A))) : A)⁻¹ = _
                  rw [hm]
                  simp [mul_assoc]
              map_mul' := by
                intro x y
                apply Prod.ext
                · exact map_mul ρ _ _
                · apply Subtype.ext
                  change (x*y) * (↑(ρ (x*y)) : A)⁻¹ =
                    (x * (↑(ρ x) : A)⁻¹) * (y * (↑(ρ y) : A)⁻¹)
                  rw [map_mul]
                  simp only [Subgroup.coe_mul, mul_inv_rev]
                  ac_rfl }
          refine ⟨K,?_,⟨f.trans (eH.symm.prodCongr (MulEquiv.refl K))⟩⟩
          have hc := Nat.card_congr f.toEquiv
          rw [Nat.card_prod,hH] at hc
          rw [hc]
          have hk : 0 < Nat.card K := Nat.card_pos
          nlinarith

        have snocMul (t : ℕ) (m : Fin t → ℕ) (M : ℕ) :
            Multiplicative (ZMod M) × (∀ i, Multiplicative (ZMod (m i))) ≃*
              ∀ i, Multiplicative (ZMod (Fin.snoc (α := fun _ => ℕ) m M i)) := by
          let α (i : Fin (t+1)) := Multiplicative (ZMod (Fin.snoc (α := fun _ => ℕ) m M i))
          let top : Multiplicative (ZMod M) ≃* α (Fin.last t) := by
            unfold α
            rw [Fin.snoc_last]
          let init (i : Fin t) : Multiplicative (ZMod (m i)) ≃* α i.castSucc := by
            unfold α
            rw [Fin.snoc_castSucc]
          refine (top.prodCongr (MulEquiv.piCongrRight init)).trans ?_
          refine ⟨Fin.snocEquiv α,?_⟩
          intro x y
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp
          · simp

        have go : ∀ N : ℕ, ∀ (A : Type _) [CommGroup A] [Finite A], Nat.card A = N →
            ∃ t : ℕ, ∃ m : Fin t → ℕ,
              (∀ i, 1 < m i) ∧ (∀ i j, i.val + 1 = j.val → m i ∣ m j) ∧
              Nonempty (A ≃* (∀ i : Fin t, Multiplicative (ZMod (m i)))) ∧
              (∀ i, m i ∣ Monoid.exponent A) ∧
              (∀ i, i.val + 1 = t → m i = Monoid.exponent A) := by
          intro N
          induction N using Nat.strong_induction_on with
          | h N ih =>
            intro A _ _ hA
            by_cases hbig : 1 < Nat.card A
            · obtain ⟨K,hK,⟨e⟩⟩ := split A hbig
              obtain ⟨t,m,hpos,hchain,⟨ep⟩,hdiv,_⟩ := ih (Nat.card K) (hK.trans_eq hA) K rfl
              let M := Monoid.exponent A
              have hM : 1 < M := by
                have hpos : 0 < M := Monoid.exponent_pos.mpr Monoid.ExponentExists.of_finite
                by_contra hn
                have h1 : M = 1 := by omega
                letI : Subsingleton A := Monoid.exp_eq_one_iff.mp h1
                simp at hbig
              have hd (i : Fin t) : m i ∣ M :=
                (hdiv i).trans (Monoid.exponent_submonoid_dvd K.toSubmonoid)
              refine ⟨t+1, Fin.snoc (α := fun _ => ℕ) m M, ?_,?_,⟨e.trans (((MulEquiv.refl _).prodCongr ep).trans (snocMul t m M))⟩,?_,?_⟩
              · intro i
                exact Fin.lastCases (motive := fun j => 1 < Fin.snoc (α := fun _ => ℕ) m M j) (by simpa using hM) (fun j => by simpa using hpos j) i
              · intro i j hij
                have hi : i.val < t := by omega
                let i' : Fin t := ⟨i.val,hi⟩
                have hei : i = i'.castSucc := Fin.ext rfl
                by_cases hj : j.val < t
                · let j' : Fin t := ⟨j.val,hj⟩
                  have hej : j = j'.castSucc := Fin.ext rfl
                  rw [hei,hej,Fin.snoc_castSucc,Fin.snoc_castSucc]
                  exact hchain i' j' hij
                · have hej : j = Fin.last t := Fin.ext (by
                    simp only [Fin.val_last]
                    omega)
                  rw [hei,hej,Fin.snoc_castSucc,Fin.snoc_last]
                  exact hd i'
              · intro i
                exact Fin.lastCases (motive := fun j => Fin.snoc (α := fun _ => ℕ) m M j ∣ M) (by simp [M]) (fun j => by simpa using hd j) i
              · intro i hi
                have hlast : i = Fin.last t := Fin.ext (by
                    simp only [Fin.val_last]
                    omega)
                rw [hlast,Fin.snoc_last]
            · have hcard : Nat.card A = 1 := by
                have : 0 < Nat.card A := Nat.card_pos
                omega
              letI : Subsingleton A := (Nat.card_eq_one_iff_unique.mp hcard).1
              refine ⟨0, Fin.elim0, (fun i => Fin.elim0 i), (fun i => Fin.elim0 i), ?_,
                (fun i => Fin.elim0 i), (fun i => Fin.elim0 i)⟩
              exact ⟨{ toFun := fun _ => 1, invFun := fun _ => 1,
                       left_inv := fun _ => Subsingleton.elim _ _,
                       right_inv := fun f => funext fun i => Fin.elim0 i,
                       map_mul' := fun _ _ => (one_mul 1).symm }⟩
        obtain ⟨t,m,hpos,hchain,⟨e⟩,_,hl⟩ :=
          go (Nat.card (Multiplicative G)) (Multiplicative G) rfl
        have ht : 0 < t := by
          by_contra hn
          have hzero : t = 0 := by omega
          subst t
          have hc := Nat.card_congr e.toEquiv
          have hu : Nat.card (∀ i : Fin 0, Multiplicative (ZMod (m i))) = 1 :=
            Nat.card_eq_one_iff_unique.mpr ⟨⟨fun f g => funext fun i => Fin.elim0 i⟩,⟨1⟩⟩
          rw [hu] at hc
          change Nat.card G = 1 at hc
          omega
        let e' : G ≃+ (∀ i : Fin t, ZMod (m i)) :=
          { toFun := fun g i => (e (Multiplicative.ofAdd g) i).toAdd
            invFun := fun f => (e.symm (fun i => Multiplicative.ofAdd (f i))).toAdd
            left_inv := fun g => congrArg Multiplicative.toAdd (e.symm_apply_apply (Multiplicative.ofAdd g))
            right_inv := fun f => funext fun i => congrArg (fun x => (x i).toAdd) (e.apply_symm_apply (fun i => Multiplicative.ofAdd (f i)))
            map_add' := by
              intro a b
              exact congrArg (fun x i => (x i).toAdd) (map_mul e (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)) }
        exact ⟨t,ht,m,hpos,hchain,⟨e'⟩,fun i hi => (hl i hi).trans Monoid.exponent_multiplicative⟩

end ANT.Ch6

end
