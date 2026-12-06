/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.AbelSummation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Theorem 5.3.3 (Abel's identity)

Source (Shoup, §5.3, Theorem 5.12). Let `{cᵢ}` for `i ≥ k` be a sequence of real numbers, and
for each real `t` let `C(t) := ∑_{k ≤ i ≤ t} cᵢ`. If `f` is a function with a continuous
derivative `f'` on the interval `[k, x]`, `x ≥ k`, then

  ∑_{k ≤ i ≤ x} cᵢ f(i) = C(x) f(x) - ∫_k^x C(t) f'(t) dt.

As the source notes, `C` is a step function, so the integrand `C · f'` is piecewise continuous
and the integral is well defined. The source's bare sums `∑_{k ≤ i ≤ t} cᵢ` and
`∑_{k ≤ i ≤ x} cᵢ f(i)` are finite sums over the integers `i ∈ [k, ⌊t⌋]` and `i ∈ [k, ⌊x⌋]`;
this file states them as the finite sums `∑ i ∈ Finset.Icc k ⌊t⌋₊, c i` and
`∑ i ∈ Finset.Icc k ⌊x⌋₊, c i * f i`, and the integral `∫_k^x` as the interval integral
`∫ t in k..x, C t * f' t`.

The concrete source datum is the partial-sum step function `abelStepFunction c k`, and the three
source clauses are the atomic entries `abel_identity` (the identity, clause (1)),
`abel_partial_summation` (the discrete "integration by parts" form used in the source proof, clause
(2)), and `abel_identity_step` (the step-function sub-interval identity, clause (3)). The canonical
identity over the standard `0`-indexed partial sums is mathlib's
`sum_mul_eq_sub_sub_integral_mul` / `sum_mul_eq_sub_sub_integral_mul'`, recorded at the end of this
file by a labelled `#check` bridge: the source statement is that identity after the index shift
`c ↦ c (k + ·)`, so it is checked against the canonical owner rather than re-declared.
-/

@[expose] public section

open MeasureTheory Finset intervalIntegral

/-- The concrete partial-sum step function `C` of the source: `C(t) := ∑_{k ≤ i ≤ t} cᵢ`,
evaluated as the finite sum over the integer range `i ∈ [k, ⌊t⌋]`. This is the source's specific
data owner. -/
noncomputable abbrev abelStepFunction (c : ℕ → ℝ) (k : ℕ) : ℝ → ℝ :=
  fun t ↦ ∑ i ∈ Finset.Icc k ⌊t⌋₊, c i

/-- `abelStepFunction c k` unfolds definitionally to the source's partial-sum expression
`C(t) = ∑_{k ≤ i ≤ t} cᵢ`, so it is usable by `rfl`/`simp`-level reduction. -/
theorem abelStepFunction_apply (c : ℕ → ℝ) (k : ℕ) (t : ℝ) :
    abelStepFunction c k t = ∑ i ∈ Finset.Icc k ⌊t⌋₊, c i :=
  rfl

/-- `abelStepFunction c k` at an integer argument: `C(n) = ∑_{i = k}^{n} cᵢ`. -/
theorem abelStepFunction_apply_nat (c : ℕ → ℝ) (k n : ℕ) :
    abelStepFunction c k (n : ℝ) = ∑ i ∈ Finset.Icc k n, c i := by
  rw [abelStepFunction_apply, Nat.floor_natCast]

/-- Theorem 5.3.3 (1): for `x ≥ k` and the partial-sum step function `C = abelStepFunction c k`,
if `f` has derivative `f'` and `f'` is continuous on `[k, x]`, then

  ∑_{k ≤ i ≤ x} cᵢ f(i) = C(x) f(x) - ∫_k^x C(t) f'(t) dt.

This is the source's Theorem 5.12 verbatim: the finite sum on the left is over
`i ∈ [k, ⌊x⌋]`, the integral on the right is `∫ t in k..x, C t * f' t`, and `x ≥ k` is the source
hypothesis. -/
theorem abel_identity (c : ℕ → ℝ) (f f' : ℝ → ℝ) (x : ℝ) (k : ℕ)
    (hx : (k : ℝ) ≤ x) (hf : ∀ t ∈ Set.Icc (k : ℝ) x, HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Set.Icc (k : ℝ) x)) :
    ∑ i ∈ Finset.Icc k ⌊x⌋₊, c i * f i
      = abelStepFunction c k x * f x - ∫ t in (k : ℝ)..x, abelStepFunction c k t * f' t :=
  by
    let d : ℕ → ℝ := fun n => if k ≤ n then c n else 0
    have hsum (m : ℕ) : ∑ j ∈ Icc 0 m, d j = ∑ j ∈ Icc k m, c j := by
      simp only [d, ← Finset.sum_filter]
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.zero_le, true_and, and_comm]
    have hder t (ht : t ∈ Set.Icc (k : ℝ) x) : deriv f t = f' t := (hf t ht).deriv
    have hcont : ContinuousOn (deriv f) (Set.Icc (k : ℝ) x) := hf'.congr hder
    have h := sum_mul_eq_sub_sub_integral_mul d (Nat.cast_nonneg k) hx
      (fun t ht => (hf t ht).differentiableAt) hcont.integrableOn_Icc
    simp only [Nat.floor_natCast, hsum, Finset.Icc_self, Finset.sum_singleton] at h
    rw [← intervalIntegral.integral_of_le hx] at h
    have hprod : ∑ j ∈ Ioc k ⌊x⌋₊, f j * d j = ∑ j ∈ Ioc k ⌊x⌋₊, c j * f j := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [d, (Finset.mem_Ioc.mp hj).1.le, mul_comm]
    rw [hprod] at h
    have hint : (∫ t in (k : ℝ)..x, deriv f t * ∑ j ∈ Icc k ⌊t⌋₊, c j) =
        ∫ t in (k : ℝ)..x, abelStepFunction c k t * f' t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hx] at ht
      change deriv f t * (∑ j ∈ Icc k ⌊t⌋₊, c j) = abelStepFunction c k t * f' t
      rw [hder t ht, abelStepFunction_apply, mul_comm]
    rw [hint] at h
    have hkx : k ≤ ⌊x⌋₊ := (Nat.le_floor_iff ((Nat.cast_nonneg k).trans hx)).2 hx
    rw [Finset.Icc_eq_cons_Ioc hkx, Finset.sum_cons, abelStepFunction_apply, h]
    ring

/-- Theorem 5.3.3 (2), the discrete "integration by parts" form of the source proof: for
`n = ⌊x⌋`, the partial sum `∑_{i = k}^{n} cᵢ f(i)` equals
`∑_{i = k}^{n-1} C(i) (f(i) - f(i + 1)) + C(n) f(n)`, where `C = abelStepFunction c k`. This is
the identity into which the source's proof first transforms the left-hand side of clause (1). -/
theorem abel_partial_summation (c : ℕ → ℝ) (f : ℝ → ℝ) (k n : ℕ) (hkn : k ≤ n) :
    ∑ i ∈ Finset.Icc k n, c i * f i
      = (∑ i ∈ Finset.Ico k n, abelStepFunction c k (i : ℝ) * (f i - f (i + 1)))
          + abelStepFunction c k (n : ℝ) * f n :=
  by
    induction n, hkn using Nat.le_induction with
    | base => simp [abelStepFunction_apply_nat]
    | succ n hkn ih =>
      simp only [abelStepFunction_apply_nat] at ih ⊢
      have hkn' : k ≤ n + 1 := hkn.trans (Nat.le_succ n)
      rw [Finset.sum_Icc_succ_top hkn', Finset.sum_Ico_succ_top hkn, ih, Finset.sum_Icc_succ_top hkn']
      simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
      ring

/-- Theorem 5.3.3 (3), the step-function sub-interval identity: because `C = abelStepFunction c k`
is constant on each half-open unit interval, for each integer `i` with `k ≤ i ≤ x`,
`C(i) (f(i) - f(i + 1)) = -∫_i^{i+1} C(t) f'(t) dt`. This is the source's key observation that
reduces the discretely summed telescoping terms of clause (2) to interval integrals. -/
theorem abel_identity_step (c : ℕ → ℝ) (f f' : ℝ → ℝ) (x : ℝ) (k : ℕ) (i : ℕ)
    (hki : k ≤ i) (hix : (i : ℝ) ≤ x)
    (hf : ∀ t ∈ Set.Icc (i : ℝ) ((i : ℝ) + 1), HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Set.Icc (i : ℝ) ((i : ℝ) + 1))) :
    abelStepFunction c k (i : ℝ) * (f i - f (i + 1))
      = -∫ t in (i : ℝ)..((i : ℝ) + 1), abelStepFunction c k t * f' t :=
  by
    have hi : (i : ℝ) ≤ (i : ℝ) + 1 := by linarith
    have hfint : IntervalIntegrable f' volume (i : ℝ) ((i : ℝ) + 1) :=
      hf'.intervalIntegrable_of_Icc hi
    have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (by simpa only [Set.uIcc_of_le hi] using hf) hfint
    have hc : (∫ t in (i : ℝ)..((i : ℝ) + 1), abelStepFunction c k t * f' t) =
        abelStepFunction c k (i : ℝ) * ∫ t in (i : ℝ)..((i : ℝ) + 1), f' t := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr_Ioo_of_le hi
      intro t ht
      have hfloor := Nat.floor_eq_on_Ico i t ⟨ht.1.le, ht.2⟩
      simp only [abelStepFunction_apply, Nat.floor_natCast, hfloor]
    rw [hc, hft]
    ring

-- Canonical mathlib owner of Abel's summation formula. Mathlib's
-- `sum_mul_eq_sub_sub_integral_mul` / `sum_mul_eq_sub_sub_integral_mul'` state the identity
-- over the standard `0`-indexed partial sums `∑ k ∈ Icc 0 ⌊t⌋₊, c k`, i.e. the source's
-- identity after the index shift `c ↦ c (k + ·)`; the source's `k`-indexed partial-sum step
-- function `abelStepFunction` is the new data owner, so the source statement is not
-- re-declared as a fourth labelled entry.
--
-- The canonical real-endpoint owner has left side `∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k * c k`, the
-- endpoint terms `f b * (∑ k ∈ Icc 0 ⌊b⌋₊, c k) - f a * (∑ k ∈ Icc 0 ⌊a⌋₊, c k)`, and
-- integral `∫ t in Set.Ioc a b, deriv f t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k`:
#check sum_mul_eq_sub_sub_integral_mul

-- The canonical `Nat`-endpoint owner, closest to the source's integer summation range:
#check sum_mul_eq_sub_sub_integral_mul'
