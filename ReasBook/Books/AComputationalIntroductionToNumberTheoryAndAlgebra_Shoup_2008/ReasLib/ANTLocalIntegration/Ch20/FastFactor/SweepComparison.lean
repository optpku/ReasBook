/-
Authors: Yankun Wang
-/

module
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic

/-! Exercise 20.13(c). Indexing the two stored Frobenius tables and
identifying the monic factor extracted by each block comparison. -/
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial

/-- For a tested degree `k`, these indices select the giant and baby powers
whose exponent difference is `k`. Baby index zero denotes `X`. -/
def giantIndex (m k : ℕ) : ℕ := (k - 1) / m + 1
def babyIndex (m k : ℕ) : ℕ := m - 1 - (k - 1) % m

theorem sweep_indices {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (within : k ≤ (m-1)*m) :
    0 < giantIndex m k ∧ giantIndex m k < m ∧ babyIndex m k < m ∧
      giantIndex m k * m = k + babyIndex m k := by
  have quot : (k-1) / m < m-1 :=
    (Nat.div_lt_iff_lt_mul hm).2 (by omega)
  have rem := Nat.mod_lt (k-1) hm
  have decomp := Nat.div_add_mod (k-1) m
  simp only [giantIndex, babyIndex, Nat.add_mul, Nat.one_mul]
  rw [Nat.mul_comm m ((k-1)/m)] at decomp
  refine ⟨Nat.zero_lt_succ _, ?_, ?_, ?_⟩
  · have := Nat.succ_lt_succ quot
    omega
  · omega
  · omega

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
private theorem frobenius_sub (a b : F[X]) (i : ℕ) :
    (a-b)^(Fintype.card F^i) = a^(Fintype.card F^i) - b^(Fintype.card F^i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih]
    exact map_sub (FiniteField.frobeniusAlgHom F F[X]) _ _

omit [Fintype F] in
/-- Removing a positive Frobenius power from the test polynomial preserves
the normalized gcd with the square-free residual. -/
private theorem squarefree_gcd_pow {g t : F[X]} (hs : Squarefree g) {n : ℕ} (hn : 0 < n) :
    gcd g (t^n) = gcd g t := by
  apply dvd_antisymm_of_normalize_eq (normalize_gcd _ _) (normalize_gcd _ _)
  · apply dvd_gcd (gcd_dvd_left _ _)
    exact (hs.squarefree_of_dvd (gcd_dvd_left _ _)).isRadical n t (gcd_dvd_right _ _)
  · exact dvd_gcd (gcd_dvd_left _ _) ((gcd_dvd_right g t).pow hn.ne')

/-- The two precomputed powers are residues modulo the original input.
Their difference gives exactly the standard DDF gcd even after earlier
degree classes have been removed from the input. -/
theorem sweep_gcd_eq {f g giant baby : F[X]} {i j k : ℕ}
    (residual : g ∣ f) (sqfree : Squarefree g) (address : j = k+i)
    (giantRep : f ∣ giant - X^(Fintype.card F^j))
    (babyRep : f ∣ baby - X^(Fintype.card F^i)) :
    gcd g (giant-baby) = gcd g (X^(Fintype.card F^k)-X) := by
  have congruence : g ∣ (giant-baby) -
      (X^(Fintype.card F^j)-X^(Fintype.card F^i)) := by
    convert residual.trans (dvd_sub giantRep babyRep) using 1
    ring
  rw [gcd_eq_of_dvd_sub_right congruence, address, pow_add, pow_mul]
  rw [← frobenius_sub]
  exact squarefree_gcd_pow sqfree (pow_pos Fintype.card_pos _)

/-- Lookup of the two concrete indices recovers the single-degree DDF test. -/
theorem sweep_table_lookup {m k : ℕ} {f g : F[X]} (giant baby : ℕ → F[X])
    (hm : 0 < m) (hk : 0 < k) (within : k ≤ (m-1)*m)
    (residual : g ∣ f) (sqfree : Squarefree g)
    (giantTable : ∀ j, 0 < j → j < m → f ∣ giant j - X^(Fintype.card F^(j*m)))
    (babyTable : ∀ i, i < m → f ∣ baby i - X^(Fintype.card F^i)) :
    gcd g (giant (giantIndex m k) - baby (babyIndex m k)) =
      gcd g (X^(Fintype.card F^k)-X) := by
  obtain ⟨jp,jm,im,addr⟩ := sweep_indices hm hk within
  exact sweep_gcd_eq residual sqfree addr (giantTable _ jp jm) (babyTable _ im)

end ANTLocal.Ch20.FastFactor
