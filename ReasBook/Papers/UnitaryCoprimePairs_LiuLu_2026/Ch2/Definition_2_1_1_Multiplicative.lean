/-
Authors: Yankun Wang
-/

module
public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.GCD.BigOperators
public section
namespace MultiplicativeTuple
/-- Positive-integer tuples are the paper's domain. Values on zero coordinates
are only a totalization and are excluded from the nonzero condition. -/
@[expose] def PositiveTuple {r : ℕ} (n : Fin r → ℕ) : Prop := ∀ i, 1 ≤ n i
@[expose, simp] def tupleOne (r : ℕ) : Fin r → ℕ := fun _ ↦ 1
@[simp] theorem tupleOne_apply (r : ℕ) (i : Fin r) : tupleOne r i = 1 := rfl
@[expose, simp] def coordinatewiseMul {r : ℕ} (m n : Fin r → ℕ) : Fin r → ℕ := fun i ↦ m i * n i
@[simp] theorem coordinatewiseMul_apply {r : ℕ} (m n : Fin r → ℕ) (i : Fin r) :
    coordinatewiseMul m n i = m i * n i := rfl
/-- Definition 2.1.1, on the positive domain used in the source. -/
@[expose] def IsMultiplicative {r : ℕ} (f : (Fin r → ℕ) → ℂ) : Prop :=
  (∃ n, PositiveTuple n ∧ f n ≠ 0) ∧
  ∀ m n : Fin r → ℕ, PositiveTuple m → PositiveTuple n →
    Nat.gcd (∏ i, m i) (∏ i, n i) = 1 →
      f (coordinatewiseMul m n) = f m * f n
theorem isMultiplicative_iff {r : ℕ} {f : (Fin r → ℕ) → ℂ} :
    IsMultiplicative f ↔
      (∃ n, PositiveTuple n ∧ f n ≠ 0) ∧
      ∀ m n : Fin r → ℕ, PositiveTuple m → PositiveTuple n →
        Nat.gcd (∏ i, m i) (∏ i, n i) = 1 →
          f (coordinatewiseMul m n) = f m * f n := Iff.rfl
theorem IsMultiplicative.ne_zero {r : ℕ} {f : (Fin r → ℕ) → ℂ}
    (hf : IsMultiplicative f) : f ≠ 0 := by
  obtain ⟨n, _, hn⟩ := hf.1
  intro heq
  exact hn (congrFun heq n)
theorem prod_pos_of_pos {r : ℕ} {n : Fin r → ℕ} (hn : ∀ i, 1 ≤ n i) :
    1 ≤ ∏ i, n i := by
  exact Finset.one_le_prod (fun i _ ↦ hn i)
theorem IsMultiplicative.map_one {r : ℕ} (_hr : 1 ≤ r) {f : (Fin r → ℕ) → ℂ}
    (hf : IsMultiplicative f) : f (tupleOne r) = 1 := by
  obtain ⟨n, hn, hne⟩ := hf.1
  have h := hf.2 n (tupleOne r) hn (by simp [PositiveTuple]) (by simp)
  have heq : coordinatewiseMul n (tupleOne r) = n := by ext i; simp
  rw [heq] at h
  exact (mul_left_cancel₀ hne (h.symm.trans (mul_one (f n)).symm))
theorem IsMultiplicative.map_mul_of_coprime {r : ℕ} {f : (Fin r → ℕ) → ℂ}
    (hf : IsMultiplicative f) {m n : Fin r → ℕ} (hm : PositiveTuple m)
    (hn : PositiveTuple n) (h : Nat.gcd (∏ i, m i) (∏ i, n i) = 1) :
    f (coordinatewiseMul m n) = f m * f n := hf.2 m n hm hn h
@[expose] def ofArithmeticFunction (g : ArithmeticFunction ℂ) : (Fin 1 → ℕ) → ℂ := fun n ↦ g (n 0)
theorem ofArithmeticFunction_apply (g : ArithmeticFunction ℂ) (n : Fin 1 → ℕ) :
    ofArithmeticFunction g n = g (n 0) := rfl
theorem ofArithmeticFunction_isMultiplicative_iff (g : ArithmeticFunction ℂ) :
    IsMultiplicative (ofArithmeticFunction g) ↔ ArithmeticFunction.IsMultiplicative g := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa [ofArithmeticFunction] using h.map_one (by decide : 1 ≤ 1)
    · intro m n hc
      by_cases hm : m = 0
      · simp [hm]
      by_cases hn : n = 0
      · simp [hn]
      simpa [ofArithmeticFunction, PositiveTuple] using
        h.2 (fun _ ↦ m) (fun _ ↦ n) (fun _ ↦ Nat.one_le_iff_ne_zero.mpr hm)
          (fun _ ↦ Nat.one_le_iff_ne_zero.mpr hn) (by simpa using hc)
  · intro h
    refine ⟨⟨tupleOne 1, by simp [PositiveTuple], ?_⟩, ?_⟩
    · simp [ofArithmeticFunction, h.map_one]
    · intro m n _ _ hc
      simpa [ofArithmeticFunction] using h.map_mul_of_coprime (by simpa using hc)
@[expose] def primeTuple {r : ℕ} (p : ℕ) (k : Fin r → ℕ) : Fin r → ℕ := fun i ↦ p ^ k i
/-- Source prime-power determination, with one common prime and all exponent
vectors, including zero entries. No proof is claimed here. -/
@[expose] def PrimePowerDeterminationStatement (r : ℕ) : Prop :=
  ∀ f g : (Fin r → ℕ) → ℂ, IsMultiplicative f → IsMultiplicative g →
    (∀ p, p.Prime → ∀ k, f (primeTuple p k) = g (primeTuple p k)) →
    ∀ n, PositiveTuple n → f n = g n
@[expose, simp] def pointwiseMul {r : ℕ} (f g : (Fin r → ℕ) → ℂ) : (Fin r → ℕ) → ℂ := fun n ↦ f n * g n
@[simp] theorem pointwiseMul_apply {r : ℕ} (f g : (Fin r → ℕ) → ℂ) (n : Fin r → ℕ) :
    pointwiseMul f g n = f n * g n := rfl
theorem map_mul {r : ℕ} {f g : (Fin r → ℕ) → ℂ} (hf : IsMultiplicative f)
    (hg : IsMultiplicative g) : IsMultiplicative (pointwiseMul f g) := by
  have hf1 : f (tupleOne r) = 1 := by
    obtain ⟨n, hn, hne⟩ := hf.1
    have h := hf.2 n (tupleOne r) hn (by simp [PositiveTuple]) (by simp)
    have heq : coordinatewiseMul n (tupleOne r) = n := by ext i; simp
    rw [heq] at h
    exact mul_left_cancel₀ hne (h.symm.trans (mul_one (f n)).symm)
  have hg1 : g (tupleOne r) = 1 := by
    obtain ⟨n, hn, hne⟩ := hg.1
    have h := hg.2 n (tupleOne r) hn (by simp [PositiveTuple]) (by simp)
    have heq : coordinatewiseMul n (tupleOne r) = n := by ext i; simp
    rw [heq] at h
    exact mul_left_cancel₀ hne (h.symm.trans (mul_one (g n)).symm)
  refine ⟨⟨tupleOne r, by simp [PositiveTuple], by simp [hf1, hg1]⟩, ?_⟩
  intro m n hm hn hc
  simp only [pointwiseMul, hf.2 m n hm hn hc, hg.2 m n hm hn hc]
  ac_rfl
end MultiplicativeTuple
