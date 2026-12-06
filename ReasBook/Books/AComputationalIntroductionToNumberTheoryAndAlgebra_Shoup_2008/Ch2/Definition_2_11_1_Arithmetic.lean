/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Defs

/-!
# Arithmetic functions on the positive integers

Reusable foundation for Definition 2.11.1 (Shoup, §2.9 "Summations over divisors"): the
source-faithful owner `Shoup.ArithmeticFunction R := {n : ℕ // 0 < n} → R` together with the
constructor from total maps on `ℕ` and the bridge to mathlib's canonical owner
`ArithmeticFunction R := ZeroHom ℕ R` (extension by `0` at `0`).

The source is indexed by the *positive* integers and imposes no value at `0`, so the mathlib owner
is an analogue rather than the same object; `toZeroHom` transports into the canonical owner that
carries the Dirichlet-product / multiplicativity / Möbius-inversion theory.

-/

public section

namespace Shoup

/-- An arithmetic function with values in `R` is a function from the positive integers into `R`,
i.e. a map `{n : ℕ // 0 < n} → R`. The source's literal value type is `ℝ`; the parameter `R`
records the usual generalization to complex-valued arithmetic functions. -/
@[expose] def ArithmeticFunction (R : Type u) :=
  {n : ℕ // 0 < n} → R

namespace ArithmeticFunction

/-- Constructor companion: restrict a total map `ℕ → R` to the positive integers. -/
def ofNatFun {R : Type u} (f : ℕ → R) : Shoup.ArithmeticFunction R :=
  fun n ↦ f n.1

/-- Evaluation of a function restricted to a positive index. -/
theorem ofNatFun_apply {R : Type u} (f : ℕ → R) (n : ℕ) (hn : 0 < n) :
    ofNatFun f ⟨n, hn⟩ = f n := by
  unfold ofNatFun
  rfl

/-- Bridge companion: extend a source arithmetic function to `ℕ` by `0` at `0`, producing the
canonical mathlib arithmetic function. -/
def toZeroHom {R : Type u} [Zero R] (f : Shoup.ArithmeticFunction R) :
    _root_.ArithmeticFunction R :=
  ⟨fun n ↦ if h : 0 < n then f ⟨n, h⟩ else 0, by simp⟩

/-- Value-level defining equation for the bridge `Shoup.ArithmeticFunction.toZeroHom`. -/
theorem toZeroHom_apply {R : Type u} [Zero R] (f : Shoup.ArithmeticFunction R) (n : ℕ) :
    ((toZeroHom f : _root_.ArithmeticFunction R) : ℕ → R) n =
      if h : 0 < n then f ⟨n, h⟩ else 0 := by
  unfold toZeroHom
  rfl

/-- The bridge to mathlib's canonical owner is injective: a source arithmetic function is determined
by its extension by `0`. -/
theorem toZeroHom_injective {R : Type u} [Zero R] :
    Function.Injective (toZeroHom (R := R)) := by
  intro f g h
  funext n
  have hn := congrArg (fun u : _root_.ArithmeticFunction R ↦ u n.val) h
  simpa only [toZeroHom_apply, dif_pos n.property] using hn

end ArithmeticFunction

end Shoup

end
