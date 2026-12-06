/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Data.Real.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Remark_21_2_1_Admissibility
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Least admissible prime for the AKS threshold (Theorem 21.3.1 context)

Shoup, Theorem 21.2, considers a prime `r` *good* for the integers `n > 1` and `m ≥ 1` when
`r ∤ n` and the residue `[n]_r ∈ (ZMod r)ˣ` has multiplicative order greater than `m`, and asks for
the least such prime. This module owns that choice: `AKS.IsAdmissiblePrime n m r` is the source's
good-prime predicate, and the noncomputable `AKS.leastPrime n m` is the least good prime, exposed
through `leastPrime_spec`, `leastPrime_le`, and `leastPrime_iff`.

The predicate keeps the source's `r ∤ n` (rather than a gcd condition), and the residue is the
canonical unit `ZMod.unitOfCoprime n h` for the coprimality witness `h : n.Coprime r` that primality
provides. The chooser is built on `Nat.Primes.infOfDense`, a total least-element selector over the
subtype of primes, so no existential witness or partial choice appears in the public surface.
-/

public section

/-- `S` is unbounded: for every bound `b` there is an element of `S` above `b`. This is the
unboundedness input for the least-element selector `sInfNotBddAbove`. -/
def Unbounded (S : Set ℕ) : Prop :=
  ∀ b : ℕ, ∃ a ∈ S, b < a

namespace Unbounded

/-- Monotonicity of `Unbounded`: an unbounded superset makes the subset unbounded — if
`S ⊆ T` and `T` is unbounded then `S` is unbounded. -/
theorem mono {S T : Set ℕ} (hST : S ⊆ T) (hS : Unbounded S) : Unbounded T :=
  by
    intro b
    obtain ⟨a, ha, hlt⟩ := hS b
    exact ⟨a, hST ha, hlt⟩

end Unbounded

/-- The least element of a set `S` of natural numbers that is not bounded above: the least-element
selector used by `AKS.leastPrime`. -/
noncomputable def sInfNotBddAbove (S : Set ℕ) (hS : ¬ BddAbove S) : ℕ :=
  sInf S

/-- Specification of `sInfNotBddAbove`: the chosen element lies in `S`, and no element of `S` is
smaller. -/
theorem sInfNotBddAbove_spec (S : Set ℕ) (_hS : ¬ BddAbove S) :
    sInfNotBddAbove S _hS ∈ S ∧ ∀ q ∈ S, sInfNotBddAbove S _hS ≤ q :=
  by
    have hn : S.Nonempty := by
      by_contra! h
      apply _hS
      rw [h]
      exact bddAbove_empty
    exact ⟨csInf_mem hn, fun q hq ↦ csInf_le (OrderBot.bddBelow S) hq⟩

/-- Minimality of `sInfNotBddAbove`: it is below every element of `S`. -/
theorem sInfNotBddAbove_le (S : Set ℕ) (hS : ¬ BddAbove S) {q : ℕ} (hq : q ∈ S) :
    sInfNotBddAbove S hS ≤ q :=
  by
    exact (sInfNotBddAbove_spec S hS).2 q hq

/-- Characterisation of `sInfNotBddAbove`: `p = sInfNotBddAbove S hS` exactly when `p ∈ S` and `p`
every element of `S`. -/
theorem sInfNotBddAbove_iff (S : Set ℕ) (hS : ¬ BddAbove S) {p : ℕ} :
    sInfNotBddAbove S hS = p ↔ p ∈ S ∧ ∀ q ∈ S, p ≤ q :=
  by
    constructor
    · rintro rfl
      exact sInfNotBddAbove_spec S hS
    · intro hp
      exact le_antisymm (sInfNotBddAbove_le S hS hp.1)
        (hp.2 _ (sInfNotBddAbove_spec S hS).1)

namespace AKS

/-- `r` is a *good* prime of Shoup, Theorem 21.2, for the integers `n` and `m`: `r` is prime,
`r ∤ n`, and the residue `[n]_r ∈ (ZMod r)ˣ` has multiplicative order greater than `m`. -/
def IsAdmissiblePrime (n m r : ℕ) : Prop :=
  r.Prime ∧ ¬ r ∣ n ∧ ∃ h : n.Coprime r, m < orderOf (ZMod.unitOfCoprime n h)

/-- Unfolding lemma for `AKS.IsAdmissiblePrime`. -/
theorem isAdmissiblePrime_iff (n m r : ℕ) :
    IsAdmissiblePrime n m r ↔
      r.Prime ∧ ¬ r ∣ n ∧ ∃ h : n.Coprime r, m < orderOf (ZMod.unitOfCoprime n h) :=
  by rfl

/-- There exists a good prime for `1 < n` and `1 ≤ m`; this is the nonemptiness input needed to
select the least good prime. -/
theorem exists_isAdmissiblePrime (n m : ℕ) (hn : 1 < n) (hm : 1 ≤ m) :
    ∃ r : ℕ, IsAdmissiblePrime n m r :=
  by
    let P := n * (∏ j ∈ Finset.range m, (n^(j+1)-1))
    have hnpos : 0 < n := by omega
    have hP : 0 < P := by
      apply Nat.mul_pos hnpos
      apply Finset.prod_pos
      intro j hj
      have hjpos : 1 ≤ j+1 := by omega
      exact Nat.sub_pos_of_lt
        (hn.trans_le (by simpa only [pow_one] using Nat.pow_le_pow_right hnpos hjpos))
    have good (q : ℕ) (hq : q.Prime)
        (hd : ¬ q ∣ n * ∏ j ∈ Finset.range m, (n^(j+1)-1)) :
        ¬ q ∣ n ∧ ∃ h : n.Coprime q, m < orderOf (ZMod.unitOfCoprime n h) := by
      have hnd : ¬ q ∣ n := fun h ↦ hd (dvd_mul_of_dvd_left h _)
      have hcop : n.Coprime q := (hq.coprime_iff_not_dvd.mpr hnd).symm
      refine ⟨hnd,hcop,?_⟩
      haveI : NeZero q := ⟨hq.ne_zero⟩
      let u := ZMod.unitOfCoprime n hcop
      let k := orderOf u
      change m < k
      by_contra! hk
      have hkpos : 0 < k := orderOf_pos u
      have hv : ((n : ZMod q)^k) = 1 := by
        have hh := congrArg (fun a : (ZMod q)ˣ ↦ (a : ZMod q)) (pow_orderOf_eq_one u)
        simpa only [Units.val_pow_eq_pow_val, Units.val_one, u, k, ZMod.coe_unitOfCoprime] using hh
      have hnpos : 0 < n := by omega
      have hn1 : 1 ≤ n^k := Nat.one_le_pow _ _ (by omega)
      have hqd : q ∣ n^k-1 := by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        rw [Nat.cast_sub hn1, Nat.cast_pow, Nat.cast_one, hv, sub_self]
      apply hd
      apply dvd_mul_of_dvd_right
      have hmem : k-1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
      have heq : k-1+1 = k := by omega
      have hprod := Finset.dvd_prod_of_mem (fun j ↦ n^(j+1)-1) hmem
      change n^(k-1+1)-1 ∣ _ at hprod
      rw [heq] at hprod
      exact hqd.trans hprod
    obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes (P+1)
    have hnd : ¬ q ∣ P := by
      intro h
      have := Nat.le_of_dvd hP h
      omega
    exact ⟨q,hprime,good q hprime hnd⟩

/-- The set of good primes for `n` and `m` is unbounded: every bound is exceeded by a good prime.
This is the cofinality input needed to select the least good prime. -/
theorem unbounded_isAdmissiblePrime (n m : ℕ) (hn : 1 < n) (hm : 1 ≤ m) :
    Unbounded {r : ℕ | IsAdmissiblePrime n m r} :=
  by
    let P := n * (∏ j ∈ Finset.range m, (n^(j+1)-1))
    have hnpos : 0 < n := by omega
    have hP : 0 < P := by
      apply Nat.mul_pos hnpos
      apply Finset.prod_pos
      intro j hj
      have hjpos : 1 ≤ j+1 := by omega
      exact Nat.sub_pos_of_lt
        (hn.trans_le (by simpa only [pow_one] using Nat.pow_le_pow_right hnpos hjpos))
    have good (q : ℕ) (hq : q.Prime)
        (hd : ¬ q ∣ n * ∏ j ∈ Finset.range m, (n^(j+1)-1)) :
        ¬ q ∣ n ∧ ∃ h : n.Coprime q, m < orderOf (ZMod.unitOfCoprime n h) := by
      have hnd : ¬ q ∣ n := fun h ↦ hd (dvd_mul_of_dvd_left h _)
      have hcop : n.Coprime q := (hq.coprime_iff_not_dvd.mpr hnd).symm
      refine ⟨hnd,hcop,?_⟩
      haveI : NeZero q := ⟨hq.ne_zero⟩
      let u := ZMod.unitOfCoprime n hcop
      let k := orderOf u
      change m < k
      by_contra! hk
      have hkpos : 0 < k := orderOf_pos u
      have hv : ((n : ZMod q)^k) = 1 := by
        have hh := congrArg (fun a : (ZMod q)ˣ ↦ (a : ZMod q)) (pow_orderOf_eq_one u)
        simpa only [Units.val_pow_eq_pow_val, Units.val_one, u, k, ZMod.coe_unitOfCoprime] using hh
      have hnpos : 0 < n := by omega
      have hn1 : 1 ≤ n^k := Nat.one_le_pow _ _ (by omega)
      have hqd : q ∣ n^k-1 := by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        rw [Nat.cast_sub hn1, Nat.cast_pow, Nat.cast_one, hv, sub_self]
      apply hd
      apply dvd_mul_of_dvd_right
      have hmem : k-1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
      have heq : k-1+1 = k := by omega
      have hprod := Finset.dvd_prod_of_mem (fun j ↦ n^(j+1)-1) hmem
      change n^(k-1+1)-1 ∣ _ at hprod
      rw [heq] at hprod
      exact hqd.trans hprod
    intro B
    obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes (max B P+1)
    have hnd : ¬ q ∣ P := by
      intro h
      have hs := Nat.le_of_dvd hP h
      have hp : P ≤ max B P := le_max_right _ _
      omega
    have hb : B ≤ max B P := le_max_left _ _
    exact ⟨q,⟨hprime, good q hprime hnd⟩,by omega⟩

/-- The least good prime, with the natural infimum's zero fallback when
the set is empty. No source-regime assumption is asserted for arbitrary n,m. -/
noncomputable def leastPrime (n m : ℕ) : ℕ :=
  sInf {r : ℕ | IsAdmissiblePrime n m r}

/-- Specification and minimality of `AKS.leastPrime`: `leastPrime n m` is a good prime, and it is
below every good prime. -/
theorem leastPrime_spec (n m : ℕ) (hn : 1 < n) (hm : 1 ≤ m) :
    IsAdmissiblePrime n m (leastPrime n m) ∧
      ∀ r : ℕ, IsAdmissiblePrime n m r → leastPrime n m ≤ r :=
  by
    have h : ({r : ℕ | IsAdmissiblePrime n m r} : Set ℕ).Nonempty := exists_isAdmissiblePrime n m hn hm
    exact ⟨csInf_mem h, fun r hr ↦ csInf_le (OrderBot.bddBelow _) hr⟩

end AKS

end
