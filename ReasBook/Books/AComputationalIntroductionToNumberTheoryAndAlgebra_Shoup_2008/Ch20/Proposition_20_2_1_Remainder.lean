/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Remainder representatives modulo a monic polynomial

Generic `Polynomial.modByMonic` facts behind Shoup's Proposition 20.2.1, stated over an
arbitrary field `F` and an arbitrary polynomial `f`, with no `minpoly` content.
-/

open Polynomial

public section

namespace Polynomial

/-- The computational representative `g := φ %ₘ f` of the residue class of `φ` modulo `f`. -/
noncomputable def remainderRepresentative {F : Type u} [Field F] (f φ : F[X]) : F[X] :=
  φ %ₘ f

/-- For every `φ`, the residue class of `φ %ₘ f` in `F[X]/(f)` equals the evaluation
`aeval (root f) φ` in the quotient. -/
theorem mk_remainderRepresentative {F : Type u} [Field F] (f : F[X]) (hf : f.Monic)
    (φ : F[X]) :
    AdjoinRoot.mk f (remainderRepresentative f φ) = aeval (AdjoinRoot.root f) φ :=
  sorry

/-- The representative `g = φ %ₘ f` has degree less than `ℓ = f.natDegree` when `f` is monic
of positive degree. -/
theorem remainderRepresentative_natDegree_lt {F : Type u} [Field F] (f : F[X]) (hf : f.Monic)
    (h0 : 0 < f.natDegree) (φ : F[X]) :
    (remainderRepresentative f φ).natDegree < f.natDegree :=
  sorry

/-- The remainder congruence `φ ≡ φ %ₘ f (mod f)`, i.e. `f ∣ φ - (φ %ₘ f)`. -/
theorem remainderRepresentative_sub_dvd {F : Type u} [Field F] (f : F[X]) (hf : f.Monic)
    (φ : F[X]) :
    f ∣ φ - remainderRepresentative f φ :=
  sorry

/-- If `k = φ.natDegree < ℓ = f.natDegree`, the remainder representative is already `φ`. -/
theorem remainderRepresentative_eq_self_of_natDegree_lt {F : Type u} [Field F] (f : F[X])
    (hf : f.Monic) (φ : F[X]) (hk : φ.natDegree < f.natDegree) :
    remainderRepresentative f φ = φ :=
  sorry

/-- If `φ` is monic of degree `k = ℓ = f.natDegree`, the remainder representative is `φ - f`. -/
theorem remainderRepresentative_eq_sub_of_natDegree_eq {F : Type u} [Field F] (f : F[X])
    (hf : f.Monic) (φ : F[X]) (hφm : φ.Monic) (hk : φ.natDegree = f.natDegree) :
    remainderRepresentative f φ = φ - f :=
  sorry

/-- If `φ` is monic of degree at most `ℓ = f.natDegree`, then `φ` is recovered from
`g = φ %ₘ f` as `g` (when `k < ℓ`) or `g + f` (when `k = ℓ`). -/
theorem eq_remainderRepresentative_or_add {F : Type u} [Field F] (f : F[X]) (hf : f.Monic)
    (h0 : 0 < f.natDegree) (φ : F[X]) (hφm : φ.Monic) (hk : φ.natDegree ≤ f.natDegree) :
    φ = remainderRepresentative f φ ∨ φ = remainderRepresentative f φ + f :=
  sorry

/-- If `φ` is monic of degree at most `ℓ = f.natDegree`, the remainder `g = φ %ₘ f` differs
from `φ` by at most the leading coefficient of `φ` times `f`. -/
theorem sub_remainderRepresentative_eq_C_mul {F : Type u} [Field F] (f : F[X]) (hf : f.Monic)
    (h0 : 0 < f.natDegree) (φ : F[X]) (hφm : φ.Monic) :
    φ - remainderRepresentative f φ = C φ.leadingCoeff * f :=
  sorry

end Polynomial

end
