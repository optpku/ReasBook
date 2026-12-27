/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Proposition_12_33_PermutationModule
public import NumberFields_Keune_2023.Ch12.Definition_12_24

/-! # Proposition 12.15 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace Rep.FiniteCyclicGroup

theorem h1_permuteCoordinatesRep_subsingleton (B : Type u) [AddCommGroup B] {G : Type u}
    [CommGroup G] [Fintype G] (d m : ℕ) [NeZero d] (g : G)
    (hgen : ∀ x, x ∈ Subgroup.zpowers g) (hm : orderOf g = d * m)
    [Module.IsTorsionFree ℤ B] :
    Subsingleton (H1G (coordinateCycleRep B hgen (show d ∣ orderOf g from ⟨m, hm⟩)) g) := by
  classical
  let hd : d ∣ orderOf g := ⟨m, hm⟩
  let A := coordinateCycleRep B hgen hd
  let ρ : Representation (ULift.{u} ℤ) G (ZMod d →₀ B) := (coordinateCycleRep B hgen hd).ρ
  let C := subCompNormHom A g
  let S : (ZMod d →₀ B) →+ B :=
    { toFun := fun v => ∑ i : ZMod d, v i
      map_zero' := by simp
      map_add' := by
        intro x y
        simp [Finset.sum_add_distrib] }
  let F : Module.End (ULift.{u} ℤ) (ZMod d →₀ B) := ρ g - 1
  have hρ (v : ZMod d →₀ B) (i : ZMod d) : (ρ g v) i = v (i + 1) :=
    coordinateCycleRep_generator B hgen hd v i
  have hs (v : ZMod d →₀ B) : S (ρ g v) = S v := by
    change (∑ i : ZMod d, (ρ g v) i) = ∑ i : ZMod d, v i
    simp only [hρ]
    exact Equiv.sum_comp (Equiv.addRight (1 : ZMod d)) (fun i => v i)
  have hpow (n : ℕ) (v : ZMod d →₀ B) : S (ρ (g ^ n) v) = S v := by
    induction n with
    | zero =>
      rw [pow_zero, map_one]
      rfl
    | succ n ih =>
      rw [pow_succ', map_mul]
      exact (hs (ρ (g ^ n) v)).trans ih
  have hall (h : G) (v : ZMod d →₀ B) : S (ρ h v) = S v := by
    obtain ⟨k, rfl⟩ := hgen h
    cases k with
    | ofNat n =>
      change S (ρ (g ^ (n : ℤ)) v) = S v
      rw [zpow_natCast]
      exact hpow n v
    | negSucc n =>
      change S (ρ (g ^ (-((n + 1 : ℕ) : ℤ))) v) = S v
      rw [zpow_neg, zpow_natCast]
      have ht := hpow (n + 1) (ρ ((g ^ (n + 1))⁻¹) v)
      change S ((ρ (g ^ (n + 1)) * ρ ((g ^ (n + 1))⁻¹)) v) = S (ρ ((g ^ (n + 1))⁻¹) v) at ht
      rw [← map_mul, mul_inv_cancel, map_one] at ht
      exact ht.symm
  have hstep (i : ZMod d) (b : B) :
      F (Finsupp.single (i + 1) b) = Finsupp.single i b - Finsupp.single (i + 1) b := by
    have he : ρ g (Finsupp.single (i + 1) b) = Finsupp.single i b := by
      ext j
      rw [hρ]
      simp [Finsupp.single_apply]
    change ρ g (Finsupp.single (i + 1) b) - Finsupp.single (i + 1) b = _
    rw [he]
  have hsingle (b : B) (n : ℕ) :
      ∃ w : ZMod d →₀ B, F w = Finsupp.single (n : ZMod d) b - Finsupp.single 0 b := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨w, hw⟩ := ih
      refine ⟨w - Finsupp.single ((n : ZMod d) + 1) b, ?_⟩
      rw [map_sub, hw, hstep, Nat.cast_succ]
      abel
  have hmain (v : ZMod d →₀ B) (hv : (∑ h : G, ρ h v) = 0) :
      ∃ w : ZMod d →₀ B, F w = v := by
    have ht := congrArg S hv
    rw [map_sum, map_zero] at ht
    simp only [hall, Finset.sum_const, Finset.card_univ] at ht
    have hSv : S v = 0 := by
      have hc : (Fintype.card G : ℤ) ≠ 0 := by
        exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G).ne'
      apply smul_right_injective B hc
      change (Fintype.card G : ℤ) • S v = (Fintype.card G : ℤ) • (0 : B)
      simpa only [Nat.cast_smul_eq_nsmul, smul_zero] using ht
    change (∑ i : ZMod d, v i) = 0 at hSv
    have hfamily (i : ZMod d) :
        ∃ w : ZMod d →₀ B, F w = Finsupp.single i (v i) - Finsupp.single 0 (v i) := by
      simpa only [ZMod.natCast_zmod_val] using hsingle (v i) i.val
    choose w hw using hfamily
    have hvsum : (∑ i : ZMod d, Finsupp.single i (v i)) = v := by
      ext j
      rw [Finsupp.finsetSum_apply]
      simp [Finsupp.single_apply]
    have hzero : (∑ i : ZMod d, Finsupp.single (0 : ZMod d) (v i)) = 0 := by
      ext j
      rw [Finsupp.finsetSum_apply]
      by_cases hj : j = 0
      · subst j
        simpa [Finsupp.single_apply] using hSv
      · simp [hj]
    refine ⟨∑ i : ZMod d, w i, ?_⟩
    rw [map_sum]
    simp only [hw, Finset.sum_sub_distrib, hvsum, hzero, sub_zero]
  have hnorm (v : ZMod d →₀ B) : C.g v = ∑ h : G, ρ h v := by
    change (Representation.norm ρ) v = _
    rw [Representation.norm, LinearMap.sum_apply]
  have hex : C.Exact := by
    refine (C.moduleCat_exact_iff_ker_sub_range).2 ?_
    intro v hv
    have hv' : C.g v = 0 := hv
    rw [hnorm] at hv'
    obtain ⟨w, hw⟩ := hmain v hv'
    exact ⟨w, hw⟩
  exact ModuleCat.subsingleton_of_isZero ((C.exact_iff_isZero_homology.mp hex).of_iso (H1G_iso_homology A g))

theorem h0_permuteCoordinatesRep_nonempty_iso_quotient (B : Type u) [AddCommGroup B] {G : Type u}
    [CommGroup G] [Fintype G] (d m : ℕ) [NeZero d] (g : G)
    (hgen : ∀ x, x ∈ Subgroup.zpowers g) (hm : orderOf g = d * m)
    [Module.IsTorsionFree ℤ B] :
    Nonempty (H0G (coordinateCycleRep B hgen (show d ∣ orderOf g from ⟨m, hm⟩)) g ≅
      ModuleCat.of (ULift.{u} ℤ) (quotientBySmul B m)) := by
  classical
  let hd : d ∣ orderOf g := ⟨m, hm⟩
  let A := coordinateCycleRep B hgen hd
  let ρ : Representation (ULift.{u} ℤ) G (ZMod d →₀ B) := (coordinateCycleRep B hgen hd).ρ
  let C := normHomCompSub A g
  have hg (f : ZMod d →₀ B) (i : ZMod d) : (ρ g f) i = f (i + 1) :=
    coordinateCycleRep_generator B hgen hd f i
  have hp (k : ℕ) (f : ZMod d →₀ B) (i : ZMod d) :
      (ρ (g ^ k) f) i = f (i + (k : ZMod d)) := by
    induction k generalizing f i with
    | zero =>
      rw [pow_zero, map_one ρ, Nat.cast_zero, add_zero]
      rfl
    | succ k ih =>
      rw [pow_succ, map_mul ρ]
      change (ρ (g ^ k) (ρ g f)) i = _
      rw [ih, hg, Nat.cast_succ, add_assoc]
  let S : (ZMod d →₀ B) → B := fun f => ∑ i : ZMod d, f i
  have hSp (k : ℕ) (f : ZMod d →₀ B) : S (ρ (g ^ k) f) = S f := by
    change (∑ i : ZMod d, (ρ (g ^ k) f) i) = ∑ i : ZMod d, f i
    calc
      _ = ∑ i : ZMod d, f (i + (k : ZMod d)) :=
        Finset.sum_congr rfl (fun i _ => hp k f i)
      _ = _ := Equiv.sum_comp (Equiv.addRight (k : ZMod d)) (fun i => f i)
  have hS (h : G) (f : ZMod d →₀ B) : S (ρ h f) = S f := by
    have hz : ∃ z : ℤ, g ^ z = h := hgen h
    obtain ⟨z, rfl⟩ := hz
    cases z with
    | ofNat k =>
      change S (ρ (g ^ (k : ℤ)) f) = S f
      rw [zpow_natCast]
      exact hSp k f
    | negSucc k =>
      change S (ρ (g ^ (-(↑(k + 1) : ℤ))) f) = S f
      rw [zpow_neg, zpow_natCast]
      let a : G := g ^ (k + 1)
      refine (hSp (k + 1) (ρ (a⁻¹) f)).symm.trans ?_
      change S ((ρ a * ρ (a⁻¹)) f) = S f
      rw [← map_mul ρ, mul_inv_cancel, map_one ρ]
      rfl
  have hcard : Fintype.card G = d * m := by
    let e : Subgroup.zpowers g ≃ G :=
      { toFun := fun x => x.val
        invFun := fun x => ⟨x, hgen x⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Nat.card_eq_fintype_card, ← Nat.card_congr e, Nat.card_zpowers, hm]
  have hker (f : ZMod d →₀ B) :
      f ∈ LinearMap.ker C.g.hom ↔ ρ g f = f := by
    change ρ g f - f = 0 ↔ ρ g f = f
    exact sub_eq_zero
  have hconst (v : LinearMap.ker C.g.hom) (i : ZMod d) :
      (show ZMod d →₀ B from v.val) i = (show ZMod d →₀ B from v.val) 0 := by
    let f : ZMod d →₀ B := v.val
    have hfix : ρ g f = f := (hker f).mp v.property
    have hstep (j : ZMod d) : f (j + 1) = f j := by
      rw [← hg f j, hfix]
    have hn (n : ℕ) : f (n : ZMod d) = f 0 := by
      induction n with
      | zero => rw [Nat.cast_zero]
      | succ n ih => rw [Nat.cast_succ, hstep, ih]
    change f i = f 0
    simpa only [ZMod.natCast_zmod_val] using hn i.val
  let c : B → (ZMod d →₀ B) := fun b =>
    Finsupp.equivFunOnFinite.symm (fun _ : ZMod d => b)
  have hc (b : B) (i : ZMod d) : c b i = b := by
    exact congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun _ : ZMod d => b)) i
  let L : B → LinearMap.ker C.g.hom := fun b =>
    ⟨c b, (hker (c b)).mpr (by
      apply Finsupp.ext
      intro i
      rw [hg, hc, hc])⟩
  let E : LinearMap.ker C.g.hom ≃ₗ[ULift.{u} ℤ] B :=
    { toFun := fun v => (show ZMod d →₀ B from v.val) 0
      invFun := L
      left_inv := by
        intro v
        apply Subtype.ext
        change c ((show ZMod d →₀ B from v.val) 0) = (show ZMod d →₀ B from v.val)
        apply Finsupp.ext
        intro i
        rw [hc]
        exact (hconst v i).symm
      right_inv := by
        intro b
        exact hc b 0
      map_add' := by
        intro v w
        change ((show ZMod d →₀ B from v.val) + (show ZMod d →₀ B from w.val)) 0 =
          (show ZMod d →₀ B from v.val) 0 + (show ZMod d →₀ B from w.val) 0
        rfl
      map_smul' := by
        intro r v
        change (r • (show ZMod d →₀ B from v.val)) 0 =
          r • (show ZMod d →₀ B from v.val) 0
        rfl }
  have hnorm (f : ZMod d →₀ B) :
      (show ZMod d →₀ B from (C.moduleCatToCycles f).val) = ∑ h : G, ρ h f := by
    change (∑ h : G, ρ h) f = _
    rw [LinearMap.sum_apply]
  have heval (f : ZMod d →₀ B) : E (C.moduleCatToCycles f) = m • S f := by
    have hsum : d • E (C.moduleCatToCycles f) = d • (m • S f) := by
      calc
        d • E (C.moduleCatToCycles f) =
            ∑ _i : ZMod d, E (C.moduleCatToCycles f) := by
              rw [Finset.sum_const, Finset.card_univ, ZMod.card]
        _ = ∑ i : ZMod d, ∑ h : G, (ρ h f) i := by
              refine Finset.sum_congr rfl ?_
              intro i _
              change (show ZMod d →₀ B from (C.moduleCatToCycles f).val) 0 = _
              rw [← hconst (C.moduleCatToCycles f) i, hnorm f, Finsupp.finsetSum_apply]
        _ = ∑ h : G, S (ρ h f) := by
              unfold S
              exact Finset.sum_comm
        _ = ∑ _h : G, S f := Finset.sum_congr rfl (fun h _ => hS h f)
        _ = d • (m • S f) := by
              rw [Finset.sum_const, Finset.card_univ, hcard, mul_smul]
    have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
    apply smul_right_injective B hd0
    simpa only [Nat.cast_smul_eq_nsmul] using hsum
  let Q : Submodule (ULift.{u} ℤ) B :=
    { carrier := ↑(smulRange B m)
      add_mem' := (smulRange B m).add_mem
      zero_mem' := (smulRange B m).zero_mem
      smul_mem' := by
        intro r b hb
        change b ∈ smulRange B m at hb
        change r • b ∈ smulRange B m
        rw [mem_smulRange_iff] at hb ⊢
        obtain ⟨a, ha⟩ := hb
        subst b
        exact ⟨r • a, smul_comm _ _ _⟩ }
  have hQ (b : B) : b ∈ Q ↔ ∃ a : B, m • a = b := by
    change b ∈ smulRange B m ↔ _
    rw [mem_smulRange_iff]
  have hrange : (LinearMap.range C.moduleCatToCycles).map E.toLinearMap = Q := by
    apply Submodule.ext
    intro b
    rw [Submodule.mem_map, hQ]
    constructor
    · rintro ⟨v, hv, hvb⟩
      obtain ⟨f, rfl⟩ := hv
      refine ⟨S (show ZMod d →₀ B from f), ?_⟩
      exact (heval (show ZMod d →₀ B from f)).symm.trans hvb
    · rintro ⟨a, rfl⟩
      let f : ZMod d →₀ B := Finsupp.single 0 a
      refine ⟨C.moduleCatToCycles f, ⟨f, rfl⟩, ?_⟩
      change E (C.moduleCatToCycles f) = m • a
      rw [heval]
      simp [S, f]
  change Nonempty (ModuleCat.of (ULift.{u} ℤ)
    (LinearMap.ker C.g.hom ⧸ LinearMap.range C.moduleCatToCycles) ≅
    ModuleCat.of (ULift.{u} ℤ) (B ⧸ Q))
  exact ⟨(Submodule.Quotient.equiv (LinearMap.range C.moduleCatToCycles) Q E hrange).toModuleIso⟩

end Rep.FiniteCyclicGroup
