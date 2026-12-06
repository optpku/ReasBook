/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.ExponentFactoring
import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch10.Lemma_10_4_3
import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch2.Theorem_2_9_7
import Mathlib.NumberTheory.Padics.PadicVal.Basic
/-! The per-prime-power images and the CRT image of ρ. The types use
p_i^e_i, correcting the missing exponent typography in the extracted JSON.
The indices attaining g need no arbitrary ordering to state the two cases. -/
@[expose] public section
namespace ANTLocal.Ch10.CRTImages
open ANTLocal.Primality ANTLocal.ExponentFactoring
private theorem foldl_max_spec (xs : List ℕ) (a : ℕ) :
    let m := xs.foldl max a
    a ≤ m ∧ (∀ x ∈ xs, x ≤ m) ∧ (m = a ∨ m ∈ xs) := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    change a ≤ xs.foldl max (max a x) ∧ (∀ y ∈ x :: xs, y ≤ xs.foldl max (max a x)) ∧
      (xs.foldl max (max a x) = a ∨ xs.foldl max (max a x) ∈ x :: xs)
    obtain ⟨hstart, hle, hmem⟩ := ih (max a x)
    refine ⟨(le_max_left _ _).trans hstart, ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact (le_max_right _ _).trans hstart
      · exact hle y hy
    · rcases hmem with h | h
      · rw [h, max_def]
        split <;> simp
      · exact Or.inr (List.mem_cons_of_mem _ h)

private theorem order_eq_exponent {n r : ℕ} (F : OddFactorization n r) (i : Fin r) :
    componentOrder F i = Monoid.exponent (ZMod (F.p i ^ F.e i))ˣ := by
  have hp2 : F.p i ≠ 2 := by obtain ⟨k, hk⟩ := F.odd i; omega
  have hd := ArithmeticFunction.carmichael_pow_of_prime_ne_two (F.e i) (F.prime i) hp2
  rw [ArithmeticFunction.carmichael_eq_exponent (pow_ne_zero _ (F.prime i).ne_zero),
    Nat.totient_prime_pow (F.prime i) (F.exponent_pos i)] at hd
  exact hd.symm

private theorem two_part_factorization (m : ℕ) :
    m = 2 ^ m.factorization 2 * m.divMaxPow 2 := by
  rw [Nat.factorization_def _ Nat.prime_two, Nat.pow_padicValNat_mul_divMaxPow]

private theorem oddPart_eq_divMaxPow (m : ℕ) : ExponentFactoring.oddPart m = m.divMaxPow 2 := by
  unfold ExponentFactoring.oddPart twoExp
  apply Nat.div_eq_of_eq_mul_left (by positivity)
  calc
    m = 2 ^ m.factorization 2 * m.divMaxPow 2 := two_part_factorization m
    _ = _ := by rw [Nat.mul_comm]

private theorem oddParts_dvd {a f : ℕ} (ha : a ≠ 0) (hd : a ∣ f) :
    a.divMaxPow 2 ∣ ExponentFactoring.oddPart f := by
  have ha' : a.divMaxPow 2 ∣ a := dvd_mul_of_dvd_right (dvd_refl _) _ |>.trans
    (dvd_of_eq (two_part_factorization a).symm)
  have hcop : Nat.Coprime (a.divMaxPow 2) (2 ^ f.factorization 2) := by
    apply Nat.Coprime.pow_right
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_divMaxPow (by decide) ha)).symm
  have h := ha'.trans hd
  rw [two_part_factorization f] at h
  rw [oddPart_eq_divMaxPow]
  exact hcop.dvd_of_dvd_mul_left h

theorem image_classification (n r f : ℕ) (F : OddFactorization n r) (hr : 2≤r)
    (hf : 0<f) (hlambda : reducedTotient n∣f) :
    (∃ i : Fin r, componentH F i=maximumH F) ∧
    (∀ i : Fin r,
      (componentH F i=maximumH F → componentImage F f i=Subgroup.zpowers (-1)) ∧
      (componentH F i<maximumH F → componentImage F f i=⊥)) ∧
    (∀ b : Π i : Fin r, (ZMod (F.p i^F.e i))ˣ,
      (∃ a : (ZMod n)ˣ, crt F (a^mainExponent F f)=b) ↔
        ∀ i, b i∈componentImage F f i) := by
  classical
  let g := maximumH F
  have maxInfo := foldl_max_spec (List.ofFn (componentH F)) 0
  have hupper (i : Fin r) : componentH F i ≤ g :=
    maxInfo.2.1 _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  have hg : 1 ≤ g := (Ch10.exponentFactoring_maximumH_bounds n r f F hr hf hlambda).1
  obtain ⟨i, hi⟩ : ∃ i : Fin r, componentH F i = g := by
    have hg0 : g ≠ 0 := by omega
    have hm : g ∈ List.ofFn (componentH F) :=
      maxInfo.2.2.resolve_left hg0
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hm
    exact ⟨i, hi⟩
  have hodd : ¬2 ∣ ExponentFactoring.oddPart f := by
    rw [oddPart_eq_divMaxPow]
    exact Nat.not_dvd_divMaxPow (by decide) hf.ne'
  have hnz : ExponentFactoring.oddPart f ≠ 0 := fun h ↦ hodd (h.symm ▸ dvd_zero 2)
  have hmainVal : padicValNat 2 (mainExponent F f) = g - 1 := by
    unfold mainExponent
    change padicValNat 2 (ExponentFactoring.oddPart f * 2 ^ (g - 1)) = g - 1
    have hz : padicValNat 2 (ExponentFactoring.oddPart f) = 0 := by
      by_contra h
      have h2 := (Nat.pow_dvd_iff_le_padicValNat (p := 2) (k := 1) (by decide) hnz).mpr
        (Nat.pos_of_ne_zero h)
      exact hodd (by simpa only [pow_one] using h2)
    rw [Nat.mul_comm, padicValNat_base_pow_mul (by decide) hnz, hz, zero_add]
  have hdivPow (i : Fin r) {a : ℕ} (ha : componentH F i ≤ a) :
      componentOrder F i ∣ ExponentFactoring.oddPart f * 2 ^ a := by
    have hd : componentOrder F i ∣ f := by
      rw [order_eq_exponent, ← ArithmeticFunction.carmichael_eq_exponent
        (pow_ne_zero _ (F.prime i).ne_zero)]
      exact (ArithmeticFunction.carmichael_dvd (componentPow_dvd F i)).trans hlambda
    have hpos : componentOrder F i ≠ 0 := by
      unfold componentOrder
      have hn := (F.prime i).one_lt
      exact Nat.mul_ne_zero (pow_ne_zero _ (F.prime i).ne_zero) (by omega)
    rw [two_part_factorization (componentOrder F i), Nat.mul_comm (ExponentFactoring.oddPart f)]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 ha) (oddParts_dvd hpos hd)
  refine ⟨⟨i, hi⟩, ?_, ?_⟩
  · intro j
    letI : Fact (F.p j).Prime := ⟨F.prime j⟩
    let H := (ZMod (F.p j ^ F.e j))ˣ
    have signs (a : H) : a ^ mainExponent F f = 1 ∨ a ^ mainExponent F f = -1 := by
      apply (ZMod.sq_eq_one_iff_prime_pow_units _ _ (F.odd j) (F.exponent_pos j) _).mp
      rw [← pow_mul]
      apply (Monoid.exponent_dvd_iff_forall_pow_eq_one (G := H)).mp ?_ a
      rw [← order_eq_exponent, mainExponent, Nat.mul_assoc, ← pow_succ,
        show maximumH F - 1 + 1 = g by omega]
      exact hdivPow j (hupper j)
    have hasMinus (hj : componentH F j = g) : (-1 : H) ∈ componentImage F f j := by
      by_contra h
      have hall (a : H) : a ^ mainExponent F f = 1 := by
        rcases signs a with ha | ha
        · exact ha
        · exact (h ⟨a, ha⟩).elim
      have hexp : componentOrder F j ∣ mainExponent F f := by
        rw [order_eq_exponent]
        exact Monoid.exponent_dvd_of_forall_pow_eq_one (G := H) hall
      have hpow : 2 ^ componentH F j ∣ componentOrder F j := by
        unfold componentH
        rw [Nat.factorization_def _ Nat.prime_two]
        exact pow_padicValNat_dvd
      have hmod : 2 ^ g ∣ mainExponent F f := (hj ▸ hpow).trans hexp
      have hpos : mainExponent F f ≠ 0 := Nat.mul_ne_zero hnz (by positivity)
      have hle := (Nat.pow_dvd_iff_le_padicValNat (by decide) hpos).mp hmod
      omega
    constructor
    · intro hj
      apply le_antisymm
      · rintro a ⟨x, rfl⟩
        change x ^ mainExponent F f ∈ Subgroup.zpowers (-1 : H)
        rcases signs x with h | h
        · rw [h]; exact Subgroup.one_mem _
        · rw [h]; exact Subgroup.mem_zpowers _
      · exact Subgroup.zpowers_le.mpr (hasMinus hj)
    · intro hj
      apply le_antisymm ?_ bot_le
      rintro a ⟨x, rfl⟩
      change x ^ mainExponent F f ∈ (⊥ : Subgroup H)
      rw [Subgroup.mem_bot]
      apply (Monoid.exponent_dvd_iff_forall_pow_eq_one (G := H)).mp ?_ x
      rw [← order_eq_exponent]
      exact hdivPow j (by omega)
  · intro b
    constructor
    · rintro ⟨a, rfl⟩ j
      exact ⟨factorProjection F j a, (map_pow (factorProjection F j) a _).symm⟩
    · intro hb
      have he (j : Fin r) : ∃ a : (ZMod (F.p j ^ F.e j))ˣ,
          a ^ mainExponent F f = b j := hb j
      choose a ha using he
      let u := (crtEquiv F).symm a
      refine ⟨u, ?_⟩
      rw [← crtEquiv_apply, map_pow, MulEquiv.apply_symm_apply]
      funext j
      exact ha j
end ANTLocal.Ch10.CRTImages
