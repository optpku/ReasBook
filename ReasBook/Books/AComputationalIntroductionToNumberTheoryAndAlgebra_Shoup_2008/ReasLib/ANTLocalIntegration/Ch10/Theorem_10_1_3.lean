/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Primality
import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Remark_10_1_2_CRT
import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Theorem_10_1_2_Carmichael
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Index
import Mathlib.SetTheory.Cardinal.Finite
@[expose] public section
namespace ANT.Ch10
open ANTLocal.Primality
private theorem sourceLiars_univ_of_prime (n : ℕ) (hp : n.Prime) : sourceLiars n = Set.univ := by
  letI : NeZero n := ⟨hp.ne_zero⟩
  letI : Fact n.Prime := ⟨hp⟩
  have hpow : oddPart n * 2 ^ twoExponent n = n - 1 := by
    unfold oddPart twoExponent
    exact (Nat.div_mul_cancel (Nat.ordProj_dvd (n-1) 2))
  have hcard : Nat.card (ZMod n)ˣ = n-1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  apply Set.eq_univ_iff_forall.mpr
  intro a
  change a ^ (oddPart n * 2 ^ twoExponent n) = 1 ∧ _
  refine ⟨?_, ?_⟩
  · rw [hpow, ← hcard]
    exact pow_card_eq_one'
  · intro j hj h
    have htwo : (a ^ (oddPart n * 2 ^ j)) ^ 2 = 1 := by
      rw [← pow_mul, mul_assoc, ← pow_succ]
      exact h
    exact Units.eq_or_eq_neg_of_sq_eq_sq _ 1 (by simpa using htwo)

private theorem odd_prime_power_liars (p e : ℕ) (hp : p.Prime) (hodd : Odd p)
    (he : 1 < e) :
    sourceLiars (p^e) ⊆ (powerMap (p^e) (p^e-1) 0).ker ∧
    Nat.card (powerMap (p^e) (p^e-1) 0).ker =
      Nat.gcd (p^(e-1)*(p-1)) (p^e-1) ∧
    Nat.gcd (p^(e-1)*(p-1)) (p^e-1) = p-1 ∧
    (p-1 : ℝ) = ((p^e-1 : ℕ) : ℝ) /
      (∑ j ∈ Finset.range e, (p:ℝ)^j) ∧
    4 * liarCard (p^e) ≤ p^e-1 := by
  letI : NeZero (p^e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  letI : IsCyclic (ZMod (p^e))ˣ := by
    exact ZMod.isCyclic_units_of_prime_pow p hp (hodd.ne_two_of_dvd_nat dvd_rfl) e
  have hep : 0 < e := by omega
  have hpf : p ≤ p^e := Nat.le_self_pow hep.ne' _
  have hpo : 1 ≤ p^e := hp.one_lt.le.trans hpf
  have hp3 : 3 ≤ p := by
    obtain ⟨k, hk⟩ := hodd
    have := hp.two_le
    omega
  have hsplit : oddPart (p^e) * 2 ^ twoExponent (p^e) = p^e - 1 := by
    unfold oddPart twoExponent
    exact Nat.div_mul_cancel (Nat.ordProj_dvd (p^e-1) 2)
  have hinc : sourceLiars (p^e) ⊆ (powerMap (p^e) (p^e-1) 0).ker := by
    intro a ha
    change a ^ (oddPart (p^e) * 2 ^ twoExponent (p^e)) = 1 ∧ _ at ha
    change a ^ ((p^e-1) * 2^0) = 1
    simpa only [hsplit, pow_zero, mul_one] using ha.1
  have hc :
      Nat.card (powerMap (p^e) (p^e-1) 0).ker =
        Nat.gcd (p^(e-1)*(p-1)) (p^e-1) := by
    simp only [powerMap, pow_zero, mul_one]
    rw [IsCyclic.card_powMonoidHom_ker, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime_pow hp hep]
  have hgeo : (∑ j ∈ Finset.range e, p^j) * (p-1) = p^e-1 :=
    geom_sum_mul_of_one_le hp.one_lt.le e
  have hcop : p.Coprime (p^e-1) := by
    rw [hp.coprime_iff_not_dvd]
    intro hd
    have hv := Nat.dvd_sub (dvd_pow_self p hep.ne') hd
    rw [show p^e - (p^e-1) = 1 by omega] at hv
    exact hp.ne_one (Nat.dvd_one.mp hv)
  have hg : Nat.gcd (p^(e-1)*(p-1)) (p^e-1) = p-1 := by
    rw [(hcop.pow_left (e-1)).gcd_mul_left_cancel (p-1)]
    apply Nat.gcd_eq_left_iff_dvd.mpr
    rw [← hgeo]
    exact dvd_mul_left _ _
  have hsum : 4 ≤ ∑ j ∈ Finset.range e, p^j := by
    have h4 : 4 ≤ 1+p := by omega
    calc
      _ ≤ 1+p := h4
      _ = ∑ j ∈ Finset.range 2, p^j := by simp [Finset.sum_range_succ]
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have hcard : liarCard (p^e) ≤ (p-1) := by
    rw [← hg, ← hc]
    exact Nat.card_le_card_of_injective (Set.inclusion hinc) (Set.inclusion_injective hinc)
  refine ⟨hinc, hc, hg, ?_, ?_⟩
  · have hsumR : (4 : ℝ) ≤ ∑ j ∈ Finset.range e, (p:ℝ)^j := by exact_mod_cast hsum
    apply (eq_div_iff (ne_of_gt (by linarith : 0 < ∑ j ∈ Finset.range e, (p:ℝ)^j))).mpr
    rw [mul_comm, geom_sum_mul, Nat.cast_sub hpo, Nat.cast_pow, Nat.cast_one]
  · calc
      _ ≤ 4 * (p-1) := Nat.mul_le_mul_left 4 hcard
      _ ≤ (∑ j ∈ Finset.range e, p^j) * (p-1) := Nat.mul_le_mul_right _ hsum
      _ = _ := hgeo

private theorem liarCard_le_of_signed_power {n t j : ℕ} [NeZero n]
    (h : sourceLiars n ⊆ {a | powerMap n t j a = 1 ∨ powerMap n t j a = -1}) :
    liarCard n ≤ 2 * kernelCard n t j := by
  let f := powerMap n t j
  have hf (y : (ZMod n)ˣ) : (f ⁻¹' {y}).ncard ≤ Nat.card f.ker := by
    by_cases hy : ∃ a, f a = y
    · obtain ⟨a, rfl⟩ := hy
      rw [← Nat.card_coe_set_eq, Nat.card_congr (f.fiberEquivKer a)]
    · have he : f ⁻¹' {y} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro a ha
        exact hy ⟨a, ha⟩
      rw [he, Set.ncard_empty]
      exact Nat.zero_le _
  have hsub : sourceLiars n ⊆ (f ⁻¹' {1}) ∪ (f ⁻¹' {-1}) := h
  unfold liarCard kernelCard
  rw [Nat.card_coe_set_eq]
  calc
    _ ≤ ((f ⁻¹' {1}) ∪ (f ⁻¹' {-1})).ncard := Set.ncard_le_ncard hsub
    _ ≤ (f ⁻¹' {1}).ncard + (f ⁻¹' {-1}).ncard := Set.ncard_union_le _ _
    _ ≤ 2 * Nat.card f.ker := by
      rw [two_mul]
      exact Nat.add_le_add (hf 1) (hf (-1))

private theorem twice_kernelCard_le_of_nontrivial_power {n t j : ℕ} [NeZero n]
    (h : ∃ a : (ZMod n)ˣ, a^(t*2^j) ≠ 1) :
    2 * kernelCard n t j ≤ Nat.card (ZMod n)ˣ := by
  obtain ⟨a, ha⟩ := h
  let f := powerMap n t j
  have hne : f.ker ≠ ⊤ := by
    intro ht
    have hm : a ∈ f.ker := by rw [ht]; exact Subgroup.mem_top _
    have hw := MonoidHom.mem_ker.mp hm
    exact ha hw
  have hin := f.ker.one_lt_index_of_ne_top hne
  rw [← f.ker.card_mul_index, mul_comm 2]
  exact Nat.mul_le_mul_left _ hin

private theorem sourceLiars_subset_signed_of_no_late_neg {n g : ℕ}
    (hgpos : 0 < g) (hgle : g ≤ twoExponent n)
    (hneg : ∀ a : (ZMod n)ˣ, ∀ j, g ≤ j → j < twoExponent n →
      a ^ (oddPart n * 2 ^ j) ≠ -1) :
    sourceLiars n ⊆ {a | powerMap n (oddPart n) (g - 1) a = 1 ∨
      powerMap n (oddPart n) (g - 1) a = -1} := by
  intro a ha
  let h := twoExponent n
  let P (j : ℕ) := a ^ (oddPart n * 2 ^ j)
  change P h = 1 ∧ (∀ j < h, P (j + 1) = 1 → P j = 1 ∨ P j = -1) at ha
  change P (g - 1) = 1 ∨ P (g - 1) = -1
  change g ≤ h at hgle
  have hdown : ∀ d : ℕ, d ≤ h - g → P (h - d) = 1 := by
    intro d
    induction d with
    | zero =>
      intro _
      simpa only [Nat.sub_zero] using ha.1
    | succ d ih =>
      intro hd
      have heq : h - (d + 1) + 1 = h - d := by omega
      have hor := ha.2 (h - (d + 1)) (by omega) (heq ▸ ih (by omega))
      exact hor.resolve_right (hneg a (h - (d + 1)) (by omega) (by omega))
  have hg : P g = 1 := by
    have hz : h - (h - g) = g := by omega
    simpa only [hz] using hdown (h - g) le_rfl
  exact ha.2 (g - 1) (by omega) (by rwa [show g - 1 + 1 = g by omega])

private def primeFactorTotient (n p : ℕ) : ℕ :=
  p ^ (n.factorization p - 1) * (p - 1)

private theorem primeFactorTotient_pos (n : ℕ) (p : n.primeFactors) :
    0 < primeFactorTotient n p := by
  have hp := Nat.prime_of_mem_primeFactors p.property
  exact Nat.mul_pos (pow_pos hp.pos _) (Nat.sub_pos_of_lt hp.one_lt)

private theorem component_forbids_late_neg (n : ℕ) (p : n.primeFactors) (hodd : Odd n)
    (a : (ZMod n)ˣ) (j : ℕ) (hj : (primeFactorTotient n p).factorization 2 ≤ j) :
    a ^ (oddPart n * 2 ^ j) ≠ -1 := by
  have hp := Nat.prime_of_mem_primeFactors p.property
  have hpDvd := Nat.dvd_of_mem_primeFactors p.property
  have hpOdd : Odd (p : ℕ) := hodd.of_dvd_nat hpDvd
  have he := hp.factorization_pos_of_dvd (by
    obtain ⟨k, hk⟩ := hodd
    omega) hpDvd
  let m := (p : ℕ) ^ n.factorization p
  have hp3 : 3 ≤ (p : ℕ) := by
    obtain ⟨k, hk⟩ := hpOdd
    have := (hp).two_le
    omega
  have hm : 2 < m := lt_of_lt_of_le (by omega : 2 < (p : ℕ))
    (Nat.le_self_pow he.ne' _)
  letI : Fact (2 < m) := ⟨hm⟩
  letI : NeZero m := ⟨by omega⟩
  have hd : m ∣ n := by
    have hn : n ≠ 0 := by
      obtain ⟨k, hk⟩ := hodd
      omega
    rw [Nat.prod_primeFactors_pow_factorization hn]
    exact Finset.dvd_prod_of_mem (fun j ↦ j ^ n.factorization j) p.property
  let c : ZMod n →+* ZMod m := ZMod.castHom hd (ZMod m)
  let u : (ZMod m)ˣ := Units.map c a
  have hcard : Nat.card (ZMod m)ˣ = primeFactorTotient n p := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    exact Nat.totient_prime_pow (hp) he
  have hpos : 0 < primeFactorTotient n p := by
    exact primeFactorTotient_pos n p
  let q := primeFactorTotient n p / 2 ^ (primeFactorTotient n p).factorization 2
  have hqOdd : Odd (q) :=
    Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two hpos.ne')
  let d := oddPart n * 2 ^ j
  have hfac : 2 ^ (primeFactorTotient n p).factorization 2 * q = primeFactorTotient n p :=
    Nat.ordProj_mul_ordCompl_eq_self _ _
  have hdvd : Nat.card (ZMod m)ˣ ∣ d * q := by
    obtain ⟨v, hv⟩ := pow_dvd_pow (2 : ℕ) hj
    rw [hcard, ← hfac]
    refine ⟨oddPart n * v, ?_⟩
    dsimp [d]
    rw [hv]
    ac_rfl
  have hupow : u ^ (d * q) = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard u).trans hdvd)
  intro h
  have hz : (a : ZMod n)^d = -1 := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] using
      congrArg (fun x : (ZMod n)ˣ ↦ (x : ZMod n)) h
  have huz : (u : ZMod m)^d = -1 := by
    change (c (a : ZMod n))^d = -1
    simpa only [map_pow, map_neg, map_one] using congrArg c hz
  have ht : (u : ZMod m) ^ (d * q) = 1 := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun x : (ZMod m)ˣ ↦ (x : ZMod m)) hupow
  rw [pow_mul, huz, hqOdd.neg_one_pow] at ht
  exact ZMod.neg_one_ne_one ht

private theorem gcd_component_at_exp (a b H j : ℕ) (hb : Odd b) (hj : j ≤ H) :
    Nat.gcd (a * 2^H) (b * 2^j) = Nat.gcd a b * 2^j := by
  have hc : (2^(H-j)).Coprime b := (Nat.coprime_two_left.mpr hb).pow_left _
  calc
    _ = Nat.gcd ((a * 2^(H-j)) * 2^j) (b * 2^j) := by
      rw [Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel hj]
    _ = _ := by rw [Nat.gcd_mul_right, hc.gcd_mul_right_cancel a]

private theorem scaled_gcd_product_adjacent {I : Type*} [Fintype I]
    (a H : I → ℕ) (b g : ℕ) (hb : Odd b) (hg : 0 < g) (hH : ∀ i, g ≤ H i) :
    (2^Fintype.card I) * (∏ i, Nat.gcd (a i * 2^H i) (b * 2^(g-1))) =
      ∏ i, Nat.gcd (a i * 2^H i) (b * 2^g) := by
  have hstep (i : I) :
      Nat.gcd (a i * 2^H i) (b * 2^g) =
        2 * Nat.gcd (a i * 2^H i) (b * 2^(g-1)) := by
    have hle : g-1 ≤ H i := (Nat.sub_le ..).trans (hH i)
    rw [gcd_component_at_exp _ _ _ _ hb (hH i), gcd_component_at_exp _ _ _ _ hb hle]
    have he : 2^g = 2^(g-1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.succ_le_of_lt hg)]
    rw [he]
    ac_rfl
  simp only [hstep, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

private theorem kernelCard_primeFactors_formula (n t j : ℕ) (hn : n ≠ 0) (hodd : Odd n) :
    kernelCard n t j = ∏ p : n.primeFactors,
      Nat.gcd ((p : ℕ)^(n.factorization p-1) * ((p : ℕ)-1)) (t * 2^j) := by
  let d := t * 2^j
  let G (p : n.primeFactors) := (ZMod ((p : ℕ)^n.factorization p))ˣ
  let E : (ZMod n)ˣ ≃* (∀ p, G p) := ZMod.unitsEquivPi hn
  let K (p : n.primeFactors) : Subgroup (G p) := (powMonoidHom d).ker
  let f := powerMap n t j
  have He : f.ker ≃ (∀ p, K p) :=
    { toFun := fun a p ↦ ⟨E a.val p, by
        change (E a.val p)^d = 1
        have ha : a.val^d = 1 := a.property
        have h := congrArg (fun g : (ZMod n)ˣ => E g p) ha
        simpa only [map_pow, map_one, Pi.pow_apply, Pi.one_apply] using h⟩
      invFun := fun u ↦ ⟨E.symm (fun p ↦ (u p).val), by
        change (E.symm (fun p ↦ (u p).val))^d = 1
        apply E.injective
        rw [map_pow, map_one, E.apply_symm_apply]
        funext p
        exact (u p).property⟩
      left_inv := by
        intro a
        apply Subtype.ext
        exact E.symm_apply_apply a.val
      right_inv := by
        intro u
        funext p
        apply Subtype.ext
        exact congrFun (E.apply_symm_apply (fun p ↦ (u p).val)) p }
  change Nat.card f.ker = _
  rw [Nat.card_congr He, Nat.card_pi]
  apply Finset.prod_congr rfl
  intro p _
  have hp := Nat.prime_of_mem_primeFactors p.property
  have hd := Nat.dvd_of_mem_primeFactors p.property
  have he := hp.factorization_pos_of_dvd hn hd
  letI : NeZero ((p : ℕ)^n.factorization p) := ⟨pow_ne_zero _ hp.ne_zero⟩
  letI : IsCyclic (G p) := ZMod.isCyclic_units_of_prime_pow _ hp
    (hodd.ne_two_of_dvd_nat hd) _
  change Nat.card (powMonoidHom d : G p →* G p).ker = _
  rw [IsCyclic.card_powMonoidHom_ker]
  change Nat.gcd (Nat.card (ZMod ((p : ℕ)^n.factorization p))ˣ) d = _
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow hp he]

private theorem primeFactors_card_two_has_nontrivial_power (n : ℕ) (hn : 1 < n)
    (hodd : Odd n) (hnp : ¬ n.Prime) (hr : n.primeFactors.card = 2) :
    ∃ a : (ZMod n)ˣ, a ^ (oddPart n * 2 ^ twoExponent n) ≠ 1 := by
  letI : Fact (1 < n) := ⟨hn⟩
  have hsplit : oddPart n * 2 ^ twoExponent n = n - 1 :=
    Nat.div_mul_cancel (Nat.ordProj_dvd (n - 1) 2)
  by_contra! h
  have hF : _root_.Ch10.fermatSet n = Set.range (fun u : (ZMod n)ˣ ↦ (u : ZMod n)) := by
    apply Set.Subset.antisymm
    · intro a ha
      exact IsUnit.of_pow_eq_one ((_root_.Ch10.mem_fermatSet n a).mp ha).2 (by omega)
    · rintro _ ⟨a, rfl⟩
      have ha := h a
      rw [hsplit] at ha
      apply (_root_.Ch10.mem_fermatSet n (a : ZMod n)).mpr
      refine ⟨Units.ne_zero a, ?_⟩
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
        congrArg (fun v : (ZMod n)ˣ ↦ (v : ZMod n)) ha
  have hCar : _root_.Ch10.IsCarmichael n := ⟨hodd, hnp, hn, hF⟩
  have hThree := _root_.Ch10.IsCarmichael.three_le_primeFactors_card n hCar
  omega

private theorem strong_liar_bound_composite (n : ℕ) (hn : 1 < n) (hodd : Odd n)
    (hnp : ¬ n.Prime) : 4 * liarCard n ≤ n - 1 := by
  classical
  have hN0 : n ≠ 0 := by omega
  letI : NeZero n := ⟨hN0⟩
  let r := n.primeFactors.card
  by_cases hr : 2 ≤ r
  · let h := twoExponent n
    let t := oddPart n
    let H (p : n.primeFactors) := (primeFactorTotient n p).factorization 2
    let T (p : n.primeFactors) := primeFactorTotient n p / 2 ^ H p
    have hT (p : n.primeFactors) : T p * 2 ^ H p = primeFactorTotient n p :=
      Nat.div_mul_cancel (Nat.ordProj_dvd _ 2)
    have ht : Odd t := Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two (by omega))
    have hhpos : 0 < h := by
      have heven : 2 ∣ n - 1 := by
        obtain ⟨k, hk⟩ := hodd
        exact ⟨k, by omega⟩
      exact Nat.prime_two.factorization_pos_of_dvd (by omega) heven
    have hHpos (p : n.primeFactors) : 0 < H p := by
      have hpOdd : Odd (p : ℕ) := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors p.property)
      obtain ⟨k, hk⟩ := hpOdd
      have hp2 : 2 ∣ (p : ℕ) - 1 := ⟨k, by omega⟩
      exact Nat.prime_two.factorization_pos_of_dvd (primeFactorTotient_pos n p).ne'
        (dvd_mul_of_dvd_right hp2 _)
    let s : Finset ℕ := insert h (Finset.univ.image H)
    have hmem : h ∈ s := Finset.mem_insert_self _ _
    let g := s.min' ⟨h, hmem⟩
    have hgm : g ∈ s := Finset.min'_mem _ _
    have hgle : g ≤ h := Finset.min'_le _ _ hmem
    have hgH (p : n.primeFactors) : g ≤ H p := by
      exact Finset.min'_le s _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem H (Finset.mem_univ _)))
    have hgpos : 0 < g := by
      rcases Finset.mem_insert.mp hgm with hg | hg
      · simpa only [hg] using hhpos
      · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hg
        simpa only [hp] using hHpos p
    have hNoLateNeg (a : (ZMod n)ˣ) (j : ℕ) (hgj : g ≤ j) (hj : j < h) :
        a ^ (t * 2 ^ j) ≠ -1 := by
      rcases Finset.mem_insert.mp hgm with hg | hg
      · omega
      · obtain ⟨p, _, he⟩ := Finset.mem_image.mp hg
        have hpj : H p ≤ j := he.trans_le hgj
        exact component_forbids_late_neg n p hodd a j hpj
    have hLiars : liarCard n ≤ 2 * kernelCard n t (g - 1) :=
      liarCard_le_of_signed_power
        (sourceLiars_subset_signed_of_no_late_neg hgpos hgle hNoLateNeg)
    have hProd (j : ℕ) : kernelCard n t j = ∏ p, Nat.gcd (T p * 2 ^ H p) (t * 2 ^ j) := by
      rw [kernelCard_primeFactors_formula n t j hN0 hodd]
      apply Finset.prod_congr rfl
      intro p _
      rw [hT]
      rfl
    have hGrow : 2 ^ r * kernelCard n t (g - 1) = kernelCard n t g := by
      rw [hProd, hProd]
      have hrc : Fintype.card ↥n.primeFactors = r := Fintype.card_coe _
      rw [← hrc]
      exact scaled_gcd_product_adjacent T H t g ht hgpos hgH
    have hMon : kernelCard n t g ≤ kernelCard n t h := by
      have hsub : (powerMap n t g).ker ≤ (powerMap n t h).ker := by
        intro a ha
        change a ^ (t * 2 ^ g) = 1 at ha
        change a ^ (t * 2 ^ h) = 1
        have hd : t * 2 ^ g ∣ t * 2 ^ h := Nat.mul_dvd_mul_left t (pow_dvd_pow 2 hgle)
        exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_iff_pow_eq_one.mpr ha).trans hd)
      exact Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
    have hUnits : Nat.card (ZMod n)ˣ ≤ n - 1 := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
      exact Nat.le_sub_one_of_lt (Nat.totient_lt n hn)
    have hKerUnits : kernelCard n t h ≤ Nat.card (ZMod n)ˣ :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    by_cases hr3 : 3 ≤ r
    · have hEight : 8 ≤ (2 : ℕ) ^ r :=
        Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (i := 3) hr3
      calc
        _ ≤ 4 * (2 * kernelCard n t (g - 1)) := Nat.mul_le_mul_left 4 hLiars
        _ = 8 * kernelCard n t (g - 1) := by ring
        _ ≤ 2 ^ r * kernelCard n t (g - 1) :=
          Nat.mul_le_mul_right _ hEight
        _ = kernelCard n t g := hGrow
        _ ≤ kernelCard n t h := hMon
        _ ≤ Nat.card (ZMod n)ˣ := hKerUnits
        _ ≤ _ := hUnits
    · have hr2 : r = 2 := by omega
      have hTwo : 2 * kernelCard n t h ≤ Nat.card (ZMod n)ˣ :=
        twice_kernelCard_le_of_nontrivial_power
          (primeFactors_card_two_has_nontrivial_power n hn hodd hnp hr2)
      calc
        _ ≤ 4 * (2 * kernelCard n t (g - 1)) := Nat.mul_le_mul_left 4 hLiars
        _ = 2 * (2 ^ r * kernelCard n t (g - 1)) := by rw [hr2]; ring
        _ = 2 * kernelCard n t g := by rw [hGrow]
        _ ≤ 2 * kernelCard n t h := Nat.mul_le_mul_left _ hMon
        _ ≤ Nat.card (ZMod n)ˣ := hTwo
        _ ≤ _ := hUnits
  · have hEnum := Nat.prod_primeFactors_pow_factorization hN0
    change ¬ 2 ≤ n.primeFactors.card at hr
    rcases (show n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 by omega) with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, Finset.prod_empty] at hEnum
      omega
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
      have hpMem : p ∈ n.primeFactors := by simp [hp]
      have hpPrime := Nat.prime_of_mem_primeFactors hpMem
      have hpDvd := Nat.dvd_of_mem_primeFactors hpMem
      have hpOdd := hodd.of_dvd_nat hpDvd
      rw [hp, Finset.prod_singleton] at hEnum
      have hePos := hpPrime.factorization_pos_of_dvd hN0 hpDvd
      have he : 1 < n.factorization p := by
        by_contra hNot
        have heq : n.factorization p = 1 := by omega
        rw [heq, pow_one] at hEnum
        exact hnp (hEnum.symm ▸ hpPrime)
      have hPower := (odd_prime_power_liars p (n.factorization p) hpPrime hpOdd he).2.2.2.2
      rw [← hEnum] at hPower
      exact hPower

/-- Theorem 10.3, under the standing odd n>1 hypothesis of §10.2. -/
theorem strong_liar_bound (n : ℕ) (hn : 1 < n) (hodd : Odd n) :
    (n.Prime → sourceLiars n = Set.univ) ∧
    (¬ n.Prime → 4 * liarCard n ≤ n-1) := ⟨sourceLiars_univ_of_prime n, strong_liar_bound_composite n hn hodd⟩
end ANT.Ch10
