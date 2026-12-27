/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.NumberTheory.NumberField.Basic

@[expose] public section

noncomputable section

universe u

namespace NumberField.Ramification

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L]

/-- The global `𝔮`-adic exponent `v_𝔮(∂_K(L))` of the different at an ideal `q` of `𝓞 L`: the
multiplicity of `q` in the factorization of `differentIdeal (𝓞 K) (𝓞 L)`. -/
noncomputable def globalDifferentExponent (q : Ideal (𝓞 L)) : ℕ :=
  (Associates.mk q).count
    (Associates.mk (_root_.differentIdeal (𝓞 K) (𝓞 L))).factors

/-- The defining expression of `globalDifferentExponent q` as the multiplicity of `q` in the
factorization of the different `∂_K(L) = differentIdeal (𝓞 K) (𝓞 L)`. -/
theorem globalDifferentExponent_def (q : Ideal (𝓞 L)) :
    globalDifferentExponent (K := K) q =
      (Associates.mk q).count
        (Associates.mk (_root_.differentIdeal (𝓞 K) (𝓞 L))).factors :=
  rfl

end NumberField.Ramification
