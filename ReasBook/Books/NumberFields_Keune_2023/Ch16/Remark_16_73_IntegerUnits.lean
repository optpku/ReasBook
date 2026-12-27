/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

@[expose] public section

namespace RationalHilbertSymbol

/-- The element of `ℚˣ` attached to a nonzero integer `t`, whose underlying rational number is
`t` itself; it is the canonical integer argument of the quadratic Hilbert symbols of `ℚ`. -/
noncomputable def intUnit (t : ℤ) (ht : t ≠ 0) : ℚˣ :=
  Units.mk0 (t : ℚ) (by exact_mod_cast ht)

/-- Specification of `intUnit`: the underlying rational number is the integer `t` itself. -/
@[simp]
theorem intUnit_val (t : ℤ) (ht : t ≠ 0) : ((intUnit t ht : ℚˣ) : ℚ) = t :=
  Units.val_mk0 _

/-- `intUnit` is injective on nonzero integers. -/
theorem intUnit_injective :
    Function.Injective fun t : {t : ℤ // t ≠ 0} ↦ intUnit t.1 t.2 := by
  intro a b h
  apply Subtype.ext
  have hcast := congrArg (fun q : ℚˣ ↦ (q : ℚ)) h
  simpa only [intUnit_val, Int.cast_inj] using hcast

end RationalHilbertSymbol
