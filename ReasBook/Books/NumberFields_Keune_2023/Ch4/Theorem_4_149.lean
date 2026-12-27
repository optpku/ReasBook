/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Proposition_4_114
public import NumberFields_Keune_2023.Ch4.Definition_4_126_Invariants
public import NumberFields_Keune_2023.Ch4.Proposition_4_114_Orbits
public import NumberFields_Keune_2023.Ch4.Remark_4_135
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Data.Fintype.BigOperators
public import NumberFields_Keune_2023.Ch4.Theorem_4_132_QuadraticDiscriminant
public import NumberFields_Keune_2023.Ch4.Theorem_4_132_TwoRank
public import NumberFields_Keune_2023.Ch4.Lemma_4_147
public import NumberFields_Keune_2023.Ch4.Lemma_4_148
public import NumberFields_Keune_2023.Ch4.Proposition_4_145
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.NumberTheory.SumTwoSquares
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.NumberTheory.NumberField.ClassNumber

/-! # Theorem 4.81 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open scoped NumberField

universe u

open scoped Classical in
theorem card_primeFactors_quadraticDiscriminant {m : ℕ} (hm : 1 < m) (hsf : Squarefree m) :
    (quadraticDiscriminant (m : ℤ)).natAbs.primeFactors.card =
      if m % 4 = 3 then m.primeFactors.card + 1 else m.primeFactors.card := by
  have hm₀ : m ≠ 0 := by omega
  have h₄ : m % 4 ≠ 0 := by
    intro h
    have hu := hsf 2 (Nat.dvd_of_mod_eq_zero h)
    exact (by decide : ¬IsUnit (2 : ℕ)) hu
  by_cases hm₁ : m % 4 = 1
  · have hi : (m : ℤ) % 4 = 1 := by exact_mod_cast hm₁
    simp [quadraticDiscriminant, hi, show m % 4 ≠ 3 by omega]
  · have hi : (m : ℤ) % 4 ≠ 1 := by exact_mod_cast hm₁
    have hfour : (4 : ℕ).primeFactors = {2} :=
      Nat.primeFactors_prime_pow (k := 2) (by decide) Nat.prime_two
    have hD : (quadraticDiscriminant (m : ℤ)).natAbs = 4*m := by
      simp [quadraticDiscriminant, hi, Int.natAbs_mul]
    rw [hD, Nat.primeFactors_mul (by decide : (4 : ℕ) ≠ 0) hm₀, hfour,
      Finset.singleton_union]
    by_cases hm₃ : m % 4 = 3
    · have hnot : 2 ∉ m.primeFactors := by
        intro he; have := Nat.dvd_of_mem_primeFactors he; omega
      simp [hm₃, hnot]
    · have he : 2 ∈ m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by omega, hm₀⟩
      simp [hm₃, he]

open scoped Classical in
theorem two_le_card_primeFactors_quadraticDiscriminant_of_not_sq_add_sq {m : ℕ}
    (hm : 1 < m) (hsf : Squarefree m) (h : ¬ ∃ x y : ℕ, m = x^2+y^2) :
    2 ≤ (quadraticDiscriminant (m : ℤ)).natAbs.primeFactors.card := by
  rw [card_primeFactors_quadraticDiscriminant hm hsf]
  have hp : 0 < m.primeFactors.card := by
    apply Finset.card_pos.mpr
    obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp,hpm,by omega⟩⟩
  split_ifs with h₃
  · omega
  · by_contra! hs
    obtain ⟨p,hp⟩ := Finset.card_eq_one.mp (show m.primeFactors.card = 1 by omega)
    have hmprod := Nat.prod_primeFactors_of_squarefree hsf
    rw [hp, Finset.prod_singleton] at hmprod
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors (hp ▸ Finset.mem_singleton_self p)
    haveI : Fact p.Prime := ⟨hprime⟩
    have hp3 : p % 4 ≠ 3 := by rwa [hmprod]
    obtain ⟨a,b,hab⟩ := Nat.Prime.sq_add_sq hp3
    exact h ⟨a,b, by simpa [hmprod] using hab.symm⟩

open scoped Classical in
theorem RealQuadratic.card_typeA_add_B1_add_B2 (m : ℕ) (hm : 1 < m) (hsf : Squarefree m) :
    Nat.card {γ : Reduced (fieldDisc m) // IsTypeA γ} +
      Nat.card {γ : Reduced (fieldDisc m) // IsTypeB1 γ.toReal} +
      Nat.card {γ : Reduced (fieldDisc m) // IsTypeB2 γ.toReal} =
      2 * 2 ^ ((quadraticDiscriminant (m : ℤ)).natAbs.primeFactors.card -
        if ∃ x y : ℕ, m = x^2+y^2 then 1 else 2) := by
  classical
  have h₄ : m % 4 ≠ 0 := by
    intro h
    exact (by decide : ¬IsUnit (2:ℕ)) (hsf 2 (Nat.dvd_of_mod_eq_zero h))
  rw [card_typeB1 m hm hsf,card_typeB2 m hm hsf,card_primeFactors_quadraticDiscriminant hm hsf]
  by_cases hs : ∃ x y : ℕ, m = x^2+y^2
  · have h₃ : m%4 ≠ 3 := by
      obtain ⟨x,y,hxy⟩ := hs
      have sqmod (x : ℕ) : x^2%4 = 0 ∨ x^2%4 = 1 := by
        rw [Nat.pow_mod]
        have := Nat.mod_lt x (by decide : 0 < 4)
        interval_cases h : x%4 <;> decide
      have he := congrArg (·%4) hxy
      rw [Nat.add_mod] at he
      rcases sqmod x with hx|hx <;> rcases sqmod y with hy|hy <;> simp [hx,hy] at he <;> omega
    rw [if_pos hs, if_neg h₃, card_typeA m hm hsf hs]
    by_cases h₁ : m%4 = 1
    · rw [if_pos h₁, if_neg (show m%4 ≠ 2 by omega)]; omega
    · rw [if_neg h₁, if_pos (show m%4 = 2 by omega)]; omega
  · haveI : IsEmpty {γ : Reduced (fieldDisc m) // IsTypeA γ} := ⟨fun γ ↦
      hs ((exists_typeA_iff_sq_add_sq m hm hsf).mp ⟨γ.1,γ.2⟩)⟩
    rw [Nat.card_of_isEmpty,zero_add,if_neg hs]
    by_cases h₃ : m%4 = 3
    · rw [if_neg (show m%4 ≠ 1 by omega), if_neg (show m%4 ≠ 2 by omega),if_pos h₃]
      have he : m.primeFactors.card+1-2 = m.primeFactors.card-1 := by omega
      rw [he]; omega
    · have hr := two_le_card_primeFactors_quadraticDiscriminant_of_not_sq_add_sq hm hsf hs
      rw [card_primeFactors_quadraticDiscriminant hm hsf, if_neg h₃] at hr
      have hpow : 2^(m.primeFactors.card-1)=2*2^(m.primeFactors.card-2) := by
        rw [show m.primeFactors.card-1=(m.primeFactors.card-2)+1 by omega,pow_succ,Nat.mul_comm]
      rw [if_neg h₃,hpow]
      by_cases h₁ : m%4 = 1
      · rw [if_pos h₁,if_neg (show m%4 ≠ 2 by omega),zero_add]
      · rw [if_neg h₁,if_pos (show m%4 = 2 by omega),add_zero]

open scoped Classical in
/-- The square root in the abstract quadratic field determines the same integral generator
and generates the entire field used by the ideal–orbit correspondence. -/
theorem RealQuadratic.exists_integral_sqrt_generator {K : Type u} [Field K] [NumberField K]
    [Algebra.IsQuadraticExtension ℚ K] {m : ℕ} (hm : 1 < m) (hsf : Squarefree m)
    {α : K} (hα : α ^ 2 = (m : K)) : ∃ β : 𝓞 K, (β : K) = α ∧
      Algebra.adjoin ℚ ({(β:K)} : Set K) = ⊤ := by
  have hI : IsIntegral ℤ α := IsIntegral.of_pow (by decide : 0 < 2)
    (hα ▸ (isIntegral_natCast (B:=K) m))
  let β := IsIntegralClosure.mk' (𝓞 K) α hI
  have hβ : (β:K)=α := IsIntegralClosure.algebraMap_mk' _ _ _
  refine ⟨β,hβ,?_⟩
  rw [hβ,←IntermediateField.adjoin_toSubalgebra]
  have hn : ¬IsSquare m := by
    rintro ⟨x,hx⟩
    have he := Nat.isUnit_iff.mp (hsf x (by rw [hx]))
    simp [he] at hx; omega
  have htop : IntermediateField.adjoin ℚ ({α}:Set K) = ⊤ := by
    apply ((IntermediateField.isSimpleOrder_of_finrank_prime ℚ K
      ((Algebra.IsQuadraticExtension.finrank_eq_two ℚ K) ▸ Nat.prime_two)).eq_bot_or_eq_top _).resolve_left
    intro hbot
    have mem := IntermediateField.subset_adjoin ℚ ({α}:Set K) (Set.mem_singleton α)
    rw [hbot] at mem
    change α ∈ (⊥:IntermediateField ℚ K) at mem
    rw [IntermediateField.mem_bot] at mem
    obtain ⟨q,hq⟩ := mem
    have eq : (q:K)^2=(m:K) := by simpa [←hq] using hα
    have eq' : q^2=(m:ℚ) := by exact_mod_cast eq
    exact hn (Rat.isSquare_natCast_iff.mp ⟨q,by simpa [sq] using eq'.symm⟩)
  rw [htop]; rfl

namespace RealQuadratic

open scoped Classical in
/-- The involution of reduced representatives reverses the actual Gauss permutation. -/
private theorem exists_reduced_perm {m : ℕ} (hm : 1 < m) (hsf : Squarefree m) :
    ∃ g : Equiv.Perm (Reduced (fieldDisc m)),
      (∀ t, (g t).toReal = Real.gaussMap t.toReal) ∧
      (∀ t, g (g t).conjInv = t.conjInv) := by
  classical
  have hn : ¬ IsSquare m := by
    rintro ⟨n,hn⟩
    have h := Nat.isUnit_iff.mp (hsf n (by rw [hn]))
    simp [h] at hn; omega
  let f (t : Reduced (fieldDisc m)) := (exists_reduced_gauss _ t (t.irrational_toReal_of_not_isSquare hn)).choose
  have hf (t : Reduced (fieldDisc m)) : (f t).toReal = Real.gaussMap t.toReal :=
    (exists_reduced_gauss _ t (t.irrational_toReal_of_not_isSquare hn)).choose_spec.1
  have hrev (t) : f (f t).conjInv = t.conjInv := by
    apply Reduced.toReal_injective hm hsf
    rw [hf]
    exact gauss_conjInv_gauss hn t _ (hf t)
      (exists_reduced_gauss _ t (t.irrational_toReal_of_not_isSquare hn)).choose_spec.2.1
  haveI := finite_reduced_of_real_bounds (fieldDisc m)
  have sur : Function.Surjective f := fun t ↦ ⟨(f t.conjInv).conjInv,(hrev _).trans (Reduced.conjInv_involutive t)⟩
  exact ⟨Equiv.ofBijective f (Finite.surjective_iff_bijective.mp sur),hf,hrev⟩

open scoped Classical in
/-- A fiber of the orbit map is a self-conjugate cycle if it contains one representative
whose reflected form belongs to the same fiber. -/
theorem isSelfConjOrbit_fiber {m : ℕ} (hm : 1 < m) (hsf : Squarefree m) (q : GammaOrbit m)
    (hst : ∃ t : Reduced (fieldDisc m), orbitOf m t = q ∧ orbitOf m t.conjInv = q) :
    IsSelfConjOrbit {t : Reduced (fieldDisc m) | orbitOf m t = q} := by
  classical
  obtain ⟨g,hreal,hrev⟩ := exists_reduced_perm hm hsf
  haveI := finite_reduced_of_real_bounds (fieldDisc m)
  have iter (j : ℕ) (t : Reduced (fieldDisc m)) :
      ((g^j) t).toReal=(Real.gaussMap^[j]) t.toReal := by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ',Equiv.Perm.mul_apply,hreal,ih,Function.iterate_succ_apply']
  have step (t) : orbitOf m (g t)=orbitOf m t :=
    orbitOf_eq_iff.mpr ⟨0,1,hreal t⟩
  have go {x y : Reduced (fieldDisc m)} (h : orbitOf m x = orbitOf m y) :
      g.SameCycle x y := by
    obtain ⟨j,k,hjk⟩ := orbitOf_eq_iff.mp h
    have equal : (g^j) x=(g^k) y := Reduced.toReal_injective hm hsf ((iter _ _).trans (hjk.trans (iter _ _).symm))
    have left : g.SameCycle x ((g^j) x) := by simp [Equiv.Perm.SameCycle.rfl]
    have right : g.SameCycle ((g^j) x) y := by rw [equal]; simp [Equiv.Perm.SameCycle.rfl]
    exact left.trans right
  obtain ⟨base,hbase,hconj⟩ := hst
  refine ⟨⟨base,hbase⟩,Set.toFinite _,?_,?_,?_,?_⟩
  · intro x hx
    exact ⟨g x,(step x).trans hx,(hreal x).symm⟩
  · intro x hx y hy
    obtain ⟨j,hj⟩ := (go (hx.trans hy.symm)).exists_nat_pow_eq
    exact ⟨j,(iter j x).symm.trans (congrArg Reduced.toReal hj)⟩
  · intro x hx
    obtain ⟨j,rfl⟩ := (go (hbase.trans hx.symm)).exists_nat_pow_eq
    have h (j : ℕ) : orbitOf m ((g^j) base).conjInv = q := by
      induction j with
      | zero => exact hconj
      | succ j ih =>
        rw [pow_succ',Equiv.Perm.mul_apply,←step, hrev]
        exact ih
    exact h j
  · intro x hx y hy h
    have eq : g x = y := Reduced.toReal_injective hm hsf ((hreal x).trans h)
    simpa [←eq,←hreal] using congrArg Reduced.toReal (hrev x)

open scoped Classical in
private theorem card_marker_fibers {X Q : Type*} [Finite X] [Fintype Q]
    (f : X → Q) (P : X → Prop) :
    Nat.card {x : X // P x} = ∑ q : Q, Nat.card {x : X // f x = q ∧ P x} := by
  classical
  let ff : {x : X // P x} → Q := fun x ↦ f x.1
  let e (q : Q) : {x : {x : X // P x} // ff x = q} ≃ {x : X // f x = q ∧ P x} :=
    { toFun x := ⟨x.1.1,x.2,x.1.2⟩
      invFun x := ⟨⟨x.1,x.2.2⟩,x.2.1⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [←Nat.card_congr (Equiv.sigmaFiberEquiv ff), Nat.card_sigma]
  exact Finset.sum_congr rfl (fun q _ ↦ Nat.card_congr (e q))

open scoped Classical in
/-- Counting fixed forms and fixed edges separately counts each self-conjugate orbit twice,
including a one-element orbit, which contributes once to each count. -/
theorem card_typeA_add_typeB_eq_twice_selfConj {m : ℕ} (hm : 1 < m) (hsf : Squarefree m) :
    Nat.card {t : Reduced (fieldDisc m) // IsTypeA t}+
      Nat.card {t : Reduced (fieldDisc m) // IsTypeB t.toReal} =
    2 * Nat.card {q : GammaOrbit m // ∃ t, orbitOf m t = q ∧ orbitOf m t.conjInv = q} := by
  classical
  letI := finite_reduced_of_real_bounds (fieldDisc m)
  letI : Finite (GammaOrbit m) := Quotient.finite _
  letI := Fintype.ofFinite (GammaOrbit m)
  let S (q : GammaOrbit m) := ∃ t, orbitOf m t = q ∧ orbitOf m t.conjInv = q
  let O (q : GammaOrbit m) : Set (Reduced (fieldDisc m)) := {t | orbitOf m t = q}
  have localCount (q : GammaOrbit m) : typeANcard (O q)+typeBNcard (O q)=if S q then 2 else 0 := by
    split_ifs with h
    · exact (isSelfConjOrbit_fiber hm hsf q h).typeANcard_add_typeBNcard hm hsf
    · have a : (O q ∩ {t | IsTypeA t} : Set _) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro t ht
        exact h ⟨t,ht.1,by rw [(isTypeA_iff_conjInv_eq t).mpr ht.2]; exact ht.1⟩
      have b : (O q ∩ {t | IsTypeB t.toReal} : Set _) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro t ht
        have he := (isTypeB_iff_gaussMap_eq_conjInv hm hsf t).mpr ht.2
        exact h ⟨t,ht.1,(orbitOf_eq_iff.mpr ⟨0,1,he.symm⟩).trans ht.1⟩
      simp [typeANcard,typeBNcard,a,b]
  rw [card_marker_fibers (orbitOf m) IsTypeA,card_marker_fibers (orbitOf m) (fun t ↦ IsTypeB t.toReal)]
  rw [←Finset.sum_add_distrib]
  change (∑ q : GammaOrbit m, (typeANcard (O q)+typeBNcard (O q)))=_
  simp_rw [localCount]
  change (∑ q : GammaOrbit m, if S q then 2 else 0) = 2*Nat.card {q // S q}
  rw [← Finset.sum_filter,Finset.sum_const, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [mul_comm]

open scoped Classical in
/-- The two branches in the last two columns of the table partition the type B elements. -/
theorem card_typeB_eq_B1_add_B2 (m : ℕ) :
    Nat.card {t : Reduced (fieldDisc m) // IsTypeB t.toReal} =
    Nat.card {t : Reduced (fieldDisc m) // IsTypeB1 t.toReal}+
      Nat.card {t : Reduced (fieldDisc m) // IsTypeB2 t.toReal} := by
  classical
  letI := finite_reduced_of_real_bounds (fieldDisc m)
  let e : {t : Reduced (fieldDisc m) // IsTypeB t.toReal} ≃
      {t : Reduced (fieldDisc m) // IsTypeB1 t.toReal} ⊕ {t : Reduced (fieldDisc m) // IsTypeB2 t.toReal} :=
    { toFun x := if h : Even ⌊x.1.toReal⌋ then Sum.inl ⟨x.1,x.2,h⟩ else Sum.inr ⟨x.1,x.2,Int.not_even_iff_odd.mp h⟩
      invFun := Sum.elim (fun x ↦ ⟨x.1,x.2.1⟩) (fun x ↦ ⟨x.1,x.2.1⟩)
      left_inv x := by dsimp; split <;> rfl
      right_inv y := by rcases y with y|y <;> simp [y.2.2,Int.not_even_iff_odd.mpr] }
  exact (Nat.card_congr e).trans Nat.card_sum

end RealQuadratic

open scoped Classical in
/-- Under the class–orbit correspondence, the self-conjugate orbits are exactly the
two-torsion in the ordinary ideal class group. -/
theorem RealQuadratic.card_selfConj_eq_twoTorsion {K : Type u} [Field K] [NumberField K]
    (m : ℕ) (hm : 1 < m) (hsf : Squarefree m) (β : 𝓞 K) (hβ : (β : K) ^ 2 = (m : K))
    (hgen : Algebra.adjoin ℚ ({(β : K)} : Set K) = ⊤) :
    Nat.card {q : GammaOrbit m // ∃ t, orbitOf m t = q ∧ orbitOf m t.conjInv = q} =
      Nat.card (CommGroup.twoTorsionSubgroup (ClassGroup (𝓞 K))) := by
  let e := Equiv.ofBijective (classOfOrbit m β hβ) (classOfOrbit_bijective m hm hsf hβ hgen)
  let S (q : GammaOrbit m) := ∃ t, orbitOf m t = q ∧ orbitOf m t.conjInv = q
  let T (c : ClassGroup (𝓞 K)) := c ∈ CommGroup.twoTorsionSubgroup (ClassGroup (𝓞 K))
  have iff (q : GammaOrbit m) : S q ↔ T (e q) := by
    constructor
    · rintro ⟨t,rfl,h⟩
      change e (orbitOf m t) ∈ CommGroup.twoTorsionSubgroup _
      rw [CommGroup.mem_twoTorsionSubgroup]
      apply eq_inv_iff_mul_eq_one.mp
      have hj : classOfTriple m β hβ t.conjInv = classOfTriple m β hβ t := congrArg e h
      exact (classOfTriple_eq_inv_conjInv m β hβ t).trans (congrArg Inv.inv hj)
    · refine GammaOrbit.induction_on (P := fun w ↦ T (e w) → S w) q ?_
      intro t ht
      refine ⟨t,rfl,e.injective ?_⟩
      change e (orbitOf m t) ∈ CommGroup.twoTorsionSubgroup _ at ht
      have hh := eq_inv_iff_mul_eq_one.mpr ((CommGroup.mem_twoTorsionSubgroup _).mp ht)
      have e' := classOfTriple_eq_inv_conjInv m β hβ t
      change classOfTriple m β hβ t.conjInv = classOfTriple m β hβ t
      change classOfTriple m β hβ t=(classOfTriple m β hβ t)⁻¹ at hh
      exact inv_injective (e'.symm.trans hh)
  exact Nat.card_congr (e.subtypeEquiv iff)

open scoped Classical in
private theorem real_quadratic_twoRank_nat {K : Type u} [Field K] [NumberField K]
    [Algebra.IsQuadraticExtension ℚ K] (m : ℕ) (hm : 1 < m) (hsf : Squarefree m)
    {α : K} (hα : α ^ 2 = (m : K)) :
    twoRank (ClassGroup (𝓞 K))=(quadraticDiscriminant (m:ℤ)).natAbs.primeFactors.card-
      (if ∃ x y : ℕ, m = x^2+y^2 then 1 else 2) := by
  classical
  obtain ⟨β,eβ,hgen⟩ := RealQuadratic.exists_integral_sqrt_generator hm hsf hα
  have eq := RealQuadratic.card_typeA_add_typeB_eq_twice_selfConj hm hsf
  rw [RealQuadratic.card_selfConj_eq_twoTorsion m hm hsf β (by rwa [eβ]) hgen,
    CommGroup.twoRank_eq_card_twoTorsionSubgroup,RealQuadratic.card_typeB_eq_B1_add_B2,←Nat.add_assoc] at eq
  have number := RealQuadratic.card_typeA_add_B1_add_B2 m hm hsf
  exact Nat.pow_right_injective (by decide : 1 < 2) (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (eq.symm.trans number))

open scoped Classical in
theorem twoRank_classGroup_realQuadratic_of_sq_add_sq (m : ℤ) (hm : Squarefree m)
    (hm_gt_one : 1 < m)
    {K : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    {alpha : K} (h_alpha : alpha ^ 2 = (m : K))
    (h_sum : ∃ a b : ℤ, m = a ^ 2 + b ^ 2) :
    twoRank (ClassGroup (𝓞 K)) = (quadraticDiscriminant m).natAbs.primeFactors.card - 1 := by
  lift m to ℕ using (by omega : 0 ≤ m)
  have hpos : 1 < m := by exact_mod_cast hm_gt_one
  have hsf := Int.squarefree_natCast.mp hm
  have hα : alpha^2=(m:K) := by simpa using h_alpha
  have e := real_quadratic_twoRank_nat m hpos hsf hα
  obtain ⟨a,b,hab⟩ := h_sum
  have hs : ∃ a b : ℕ, m = a^2+b^2 := ⟨a.natAbs,b.natAbs,by
    exact_mod_cast (show (m:ℤ)=(a.natAbs:ℤ)^2+(b.natAbs:ℤ)^2 by
      simpa [Int.natCast_natAbs,sq_abs] using hab)⟩
  simpa [hs] using e

open scoped Classical in
theorem twoRank_classGroup_realQuadratic_of_not_sq_add_sq (m : ℤ) (hm : Squarefree m)
    (hm_gt_one : 1 < m)
    {K : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    {alpha : K} (h_alpha : alpha ^ 2 = (m : K))
    (h_not_sum : ¬ ∃ a b : ℤ, m = a ^ 2 + b ^ 2) :
    twoRank (ClassGroup (𝓞 K)) = (quadraticDiscriminant m).natAbs.primeFactors.card - 2 := by
  lift m to ℕ using (by omega : 0 ≤ m)
  have hpos : 1 < m := by exact_mod_cast hm_gt_one
  have hsf := Int.squarefree_natCast.mp hm
  have hα : alpha^2=(m:K) := by simpa using h_alpha
  have e := real_quadratic_twoRank_nat m hpos hsf hα
  have hs : ¬ ∃ a b : ℕ, m = a^2+b^2 := by
    rintro ⟨a,b,he⟩
    exact h_not_sum ⟨a,b,by exact_mod_cast he⟩
  simpa [hs] using e
