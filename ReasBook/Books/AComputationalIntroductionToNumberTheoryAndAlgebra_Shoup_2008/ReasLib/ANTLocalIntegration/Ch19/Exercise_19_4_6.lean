/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.Trace.Defs
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Exercise 19.4.6: irreducibility and splitting of `X ^ p - X - a`

Let `F` be a finite field of characteristic `p` and let `a ∈ F`. For the polynomial
`f := X ^ p - X - C a ∈ F[X]`, the trace `Tr_{F/ℤ_p}(a) = Algebra.trace (ZMod p) F a`
governs its factorization:

* if `Tr_{F/ℤ_p}(a) ≠ 0`, then `f` is irreducible;
* if `Tr_{F/ℤ_p}(a) = 0`, then `f` splits into distinct monic linear factors over `F`.

The textbook's concrete case `F = ℤ_p`, `a ≠ 0` is recovered as a specialization, since
`Tr_{ℤ_p/ℤ_p}(a) = a`. The `a = 0` model case `X ^ p - X` is the canonical
`GaloisField.splits_zmod_X_pow_sub_X` / `FiniteField.splits_X_pow_card_sub_X`.

The reusable owners are the two trace-governed theorems
`Polynomial.X_pow_sub_X_sub_C_irreducible_of_trace_ne_zero`,
`Polynomial.X_pow_sub_X_sub_C_splits_and_nodup_of_trace_eq_zero` and
`Polynomial.X_pow_sub_X_sub_C_monic`; the source-facing entries are the trace-governed
statements themselves together with their concrete `ZMod p` specialization.
-/

public section

open Polynomial

namespace Polynomial

universe u

/-- Exercise 19.4.6 (1): let `F` be a finite field of characteristic `p` with `a : F`. If the
field trace `Tr_{F/ℤ_p}(a) = Algebra.trace (ZMod p) F a` is nonzero, then the polynomial
`X ^ p - X - C a` is irreducible over `F`. This is clause (b) of the source, the
nonzero-trace half of the dichotomy. -/
theorem X_pow_sub_X_sub_C_irreducible_of_trace_ne_zero (p : ℕ) [Fact p.Prime]
    {F : Type u} [Field F] [Finite F] [CharP F p] [Algebra (ZMod p) F] (a : F)
    (h : Algebra.trace (ZMod p) F a ≠ 0) :
    Irreducible (X ^ p - X - C a : F[X]) := sorry

/-- Exercise 19.4.6 (2): let `F` be a finite field of characteristic `p` with `a : F`. If the
field trace `Tr_{F/ℤ_p}(a) = Algebra.trace (ZMod p) F a` is zero, then `X ^ p - X - C a`
splits over `F` with pairwise distinct roots, i.e. the "distinct" half of "splits into
distinct monic linear factors" in clause (b) of the source. -/
theorem X_pow_sub_X_sub_C_splits_and_nodup_of_trace_eq_zero (p : ℕ) [Fact p.Prime]
    {F : Type u} [Field F] [Finite F] [CharP F p] [Algebra (ZMod p) F] (a : F)
    (h : Algebra.trace (ZMod p) F a = 0) :
    (X ^ p - X - C a : F[X]).Splits ∧ ((X ^ p - X - C a : F[X]).roots).Nodup := sorry

/-- Exercise 19.4.6 (3): for any finite field `F` and any `a : F`, the polynomial
`X ^ p - X - C a` is monic. This is the "monic" half of "splits into distinct monic linear
factors" in clause (b) of the source; it holds without any trace hypothesis. -/
theorem X_pow_sub_X_sub_C_monic (p : ℕ) [Fact p.Prime]
    {F : Type u} [Field F] (a : F) : (X ^ p - X - C a : F[X]).Monic := sorry

/-- Source-facing aggregate of clause (b) of Exercise 19.4.6: if the field trace
`Tr_{F/ℤ_p}(a) = Algebra.trace (ZMod p) F a` vanishes, then `X ^ p - X - C a` splits over `F`
into distinct monic linear factors in the normal form
`Splits ∧ roots.Nodup ∧ Monic`; combines the (2) and (3) halves. -/
theorem X_pow_sub_X_sub_C_splits_of_trace_eq_zero (p : ℕ) [Fact p.Prime]
    {F : Type u} [Field F] [Finite F] [CharP F p] [Algebra (ZMod p) F] (a : F)
    (h : Algebra.trace (ZMod p) F a = 0) :
    (X ^ p - X - C a : F[X]).Splits ∧ ((X ^ p - X - C a : F[X]).roots).Nodup ∧
      (X ^ p - X - C a : F[X]).Monic := sorry

/-- Exercise 19.4.6 (4): for `F = ℤ_p` and `a ≠ 0`, the polynomial `X ^ p - X - C a` is
irreducible over `ZMod p`. This is clause (a) of the source, the concrete prime-field case,
since for `F = ZMod p` the trace `Tr_{ℤ_p/ℤ_p}(a)` is `a`, so `a ≠ 0` gives a nonzero trace. -/
theorem zmod_X_pow_sub_X_sub_C_irreducible_of_ne_zero (p : ℕ) [Fact p.Prime] (a : ZMod p)
    (ha : a ≠ 0) : Irreducible (X ^ p - X - C a : (ZMod p)[X]) := sorry

end Polynomial

/-
Canonical vocabulary behind Exercise 19.4.6: the prime-field trace and the model case
`X ^ p - X` splitting into distinct monic linear factors.
-/
#check @Algebra.trace
#check FiniteField.trace_to_zmod_nondegenerate
#check @GaloisField.splits_zmod_X_pow_sub_X
#check @FiniteField.splits_X_pow_card_sub_X

end
