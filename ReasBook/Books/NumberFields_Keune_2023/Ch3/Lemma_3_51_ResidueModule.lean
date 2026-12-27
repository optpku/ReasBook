/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.RingTheory.Ideal.Span

@[expose] public section

noncomputable section

universe u

open scoped NumberField

namespace NumberField.RingOfIntegers

variable {K : Type u} [Field K] [NumberField K]

instance instModuleZModQuotientSpanNat (p : ℕ) :
    Module (ZMod p) (𝓞 K ⧸ Ideal.span {(p : 𝓞 K)}) :=
  QuotientAddGroup.zmodModule (H := (Ideal.span {(p : 𝓞 K)}).toAddSubgroup)
    (fun x ↦ (nsmul_eq_mul p x) ▸ Ideal.mem_span_singleton.mpr (dvd_mul_right (p : 𝓞 K) x))

/-- The scalar action of `ZMod p` on `𝓞 K ⧸ p 𝓞 K` is induced by the natural-number
representative: for `c : ZMod p` and `x : 𝓞 K` one has
`c • (x mod p 𝓞 K) = (c.val • x) mod p 𝓞 K`. -/
theorem zmod_smul_quotient_mk (p : ℕ) [NeZero p] (c : ZMod p) (x : 𝓞 K) :
    c • Ideal.Quotient.mk (Ideal.span {(p : 𝓞 K)}) x =
      Ideal.Quotient.mk (Ideal.span {(p : 𝓞 K)}) (c.val • x) := by
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]

end NumberField.RingOfIntegers
