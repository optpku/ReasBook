/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Algorithm IPT: the irreducibility test loop

Reusable foundation for the pipeline item `Algorithm 20.1.1` (Algorithm IPT of Shoup,
*A Computational Introduction to Number Theory and Algebra*, §20.1). On a monic
`f ∈ F[X]` of degree `ℓ > 0`, Algorithm IPT runs

`h ← X mod f`
`for k ← 1 to ⌊ℓ/2⌋ do`
`  h ← h^q mod f`
`  if gcd(h - X, f) ≠ 1 then return false`
`return true`

Here `F` is a finite field, so the exponent `q` is `Fintype.card F`. The loop state
`Ipt.State` carries the running value `h` and a `Option Bool` verdict: `none` while the loop is
running, `some false` after a firing test (`return false`), and `some true` after all
`⌊ℓ/2⌋` tests have run without firing (`return true`). `Ipt.step` is one position of the loop
body and `Ipt.IsIpt` is the resulting executable `Bool`. The correctness theorem
`Ipt.isIpt_iff_irreducible` identifies a true verdict with `Irreducible f`.

The source has no failure branch for a non-monic or constant input; the executable definition
is total on `F[X]`, while its irreducibility specification carries the source's hypotheses
`f.Monic` and `0 < f.natDegree`.
-/

open Polynomial

public section

universe u

namespace Ipt

variable {F : Type u} [Field F]

/-- A finite field has decidable equality, recovered from `[Fintype F]` so that callers of
`Ipt.IsIpt` never spell out `[DecidableEq F]`. -/
noncomputable instance instDecidableEqOfFintype : DecidableEq F :=
  fun a b => Classical.propDecidable (a = b)

variable [Fintype F]

section

/-- The initial value `h ← X mod f` of Algorithm IPT: the canonical remainder of `X` modulo `f`. -/
noncomputable def init (f : F[X]) : F[X] :=
  X %ₘ f

/-- The exponent `q ← |F|` of the source's update `h ← h^q mod f`, namely the cardinality of the
finite field `F`. -/
abbrev cardOf (F : Type u) [Fintype F] : ℕ :=
  Fintype.card F

/-- The monic gcd differs from one precisely when the Euclidean gcd is a nonunit. -/
noncomputable def test (h f : F[X]) : Bool :=
  @decide (¬ IsUnit (EuclideanDomain.gcd (h - X) f))
    (Classical.propDecidable _)

/-- The number `⌊ℓ/2⌋` of tests `k = 1, …, ⌊ℓ/2⌋` performed by the source loop on an input `f` of
degree `ℓ = f.natDegree`. A degree-one input performs zero tests. -/
def tests (f : F[X]) : ℕ :=
  f.natDegree / 2

/-- The loop state of Algorithm IPT after `history` tests: the current `h`, the loop verdict, and
the number of tests already performed. The verdict is `none` while running, `some false` after
the source's `return false`, and `some true` after the source's `return true`. -/
structure State (F : Type u) [Field F] where
  /-- The current value `h`, maintained as the source's `h ← h^q mod f`. -/
  h : F[X]
  /-- The loop verdict: `none` while running, `some false` after `return false`, `some true`
  after completing all tests without firing. -/
  verdict : Option Bool
  /-- The number of tests `k = 1, …, history` already performed. -/
  history : ℕ

/-- The initial state `(X mod f, none, 0)` of Algorithm IPT: `h ← X mod f` with the loop
running and no test performed yet. -/
noncomputable def initialState (f : F[X]) : State F :=
  ⟨init f, if tests f = 0 then some true else none, 0⟩

/-- Construction companion for `Ipt.State`: the loop state with current value `h`, verdict `v`,
and `n` tests already performed. -/
noncomputable def State.ofLoop (h : F[X]) (v : Option Bool) (n : ℕ) : State F :=
  ⟨h, v, n⟩

/-- One loop position (the `k`-th test): when no verdict is set, raise `h` to the power `q` and
reduce modulo `f`, then test `gcd(h - X, f) ≠ 1`, recording `some false` upon firing. When the
test does not fire and this is the last test `k = ⌊f.natDegree / 2⌋ = tests f`, the state
records the source's `return true` as `some true`. Once a verdict is set the state is kept
unchanged, so later scheduled positions do not overwrite the halted computation. -/
noncomputable def step (q : ℕ) (f : F[X]) (s : State F) : State F :=
  if s.verdict.isSome then
    s
  else
    let h' := s.h ^ q %ₘ f
    if test h' f then ⟨h', some false, s.history + 1⟩
    else if s.history + 1 = tests f then ⟨h', some true, s.history + 1⟩
    else ⟨h', none, s.history + 1⟩

/-- `state q f n` schedules `n` loop positions. Only a running position performs
one update and test. The verdict and history persist after the loop stops. -/
noncomputable def state (q : ℕ) (f : F[X]) : ℕ → State F
  | 0 => initialState f
  | n + 1 => step q f (state q f n)

/-- The Boolean result after `n` positions of the loop: the resulting verdict, with `true` as the
default once the loop has completed without any firing test. -/
noncomputable def verdict (q : ℕ) (f : F[X]) (n : ℕ) : Bool :=
  (state q f n).verdict.getD true

/-- The number `⌊ℓ/2⌋ + 1` of `Ipt.state` positions needed to perform the source's tests
`k = 1, …, ⌊ℓ/2⌋`: the initial position plus one update per test. -/
def iterations (f : F[X]) : ℕ :=
  tests f + 1

/-- Algorithm IPT: the `Bool` obtained by running the source loop on `f`, with `q = |F|` and
the tests `k = 1, …, tests f = ⌊f.natDegree / 2⌋`. A true verdict is the source's final
`return true`. -/
noncomputable def IsIpt (f : F[X]) : Bool :=
  verdict (cardOf F) f (iterations f)

/-- The loop state starts at the source's initialization `h ← X mod f`, verdict `none`. -/
theorem state_zero (q : ℕ) (f : F[X]) :
    state q f 0 = initialState f := sorry

/-- One position of the loop is `Ipt.step`, so the state takes the source's single iteration. -/
theorem state_succ (q : ℕ) (f : F[X]) (n : ℕ) :
    state q f (n + 1) = step q f (state q f n) := sorry

/-- Once the source has a verdict (`return false` or `return true`), it persists through all later
loop positions. -/
theorem state_done {q : ℕ} {f : F[X]} {n : ℕ} (hne : (state q f n).verdict ≠ none) :
    (state q f (n + 1)).verdict = (state q f n).verdict := sorry

/-- A position of the loop that has not yet recorded a verdict increments the number of tests
performed by exactly one. -/
theorem state_history_succ {q : ℕ} {f : F[X]} {n : ℕ}
    (hv : (state q f n).verdict = none) :
    (state q f (n + 1)).history = (state q f n).history + 1 := sorry

/-- The exponent is determined by the number of updates actually executed. -/
theorem h_modByMonic (q : ℕ) (f : F[X]) (n : ℕ) :
    (state q f n).h ≡ X ^ (q ^ (state q f n).history) [PMOD f] := sorry

/-- The `h` component after `n + 1` positions is the source's reduction of the previous
`h` to the `q`-th power modulo `f`, unless the loop has already halted. -/
theorem state_h_succ (q : ℕ) (f : F[X]) (n : ℕ)
    (hv : (state q f n).verdict = none) :
    (state q f (n + 1)).h = (state q f n).h ^ q %ₘ f := sorry

/-- The verdict of the source loop after the tests `k = 1, …, ⌊ℓ/2⌋` is `true` exactly when no
test `gcd(h' - X, f) ≠ 1` fires at the emitted value `h'` of the loop, and it is `some false`
when one fires. -/
theorem verdict_iterations_eq_some_true_iff {f : F[X]} :
    (state (cardOf F) f (iterations f)).verdict = some true ↔
      ∀ k ∈ Finset.Ioc 0 (tests f),
        IsUnit (EuclideanDomain.gcd ((state (cardOf F) f k).h - X) f) := sorry

/-- The source's literal Boolean test `gcd(h - X, f) ≠ 1`, i.e. the canonical gcd of `h - X` and
`f` in `F[X]` is not a unit. -/
theorem test_eq_true_iff (h f : F[X]) :
    test h f = true ↔ ¬ IsUnit (EuclideanDomain.gcd (h - X) f) := sorry

/-- If every literal source test at the loop's emitted values `h'`, `gcd(h' - X, f) ≠ 1`, fails
to fire, then Algorithm IPT returns `true`. -/
theorem isIpt_eq_true_of_coprime {f : F[X]}
    (hc : ∀ k ∈ Finset.Ioc 0 (tests f),
      IsCoprime ((state (cardOf F) f k).h - X) f) :
    IsIpt f = true := sorry

/-- `Ipt.IsIpt f` is the verdict of the source loop after the tests
`k = 1, …, tests f = ⌊f.natDegree / 2⌋`, with exponent `q = |F|`. -/
theorem IsIpt_def (f : F[X]) :
    IsIpt f = verdict (cardOf F) f (iterations f) := sorry

/-- The executable test of Algorithm IPT equals the source's all-gcd condition: no monic
divisor of `f` has degree in `(0, ℓ/2]`. -/
theorem isIpt_iff_no_late_gcd {f : F[X]} (hf : f.Monic)
    (hdeg : 0 < f.natDegree) :
    IsIpt f = true ↔
      ¬ ∃ g, g.Monic ∧ g ∣ f ∧ g.natDegree ∈ Finset.Ioc 0 (f.natDegree / 2) := sorry

/-- Correctness of Algorithm IPT: on a monic polynomial `f` of positive degree, the algorithm
returns `true` exactly when `f` is irreducible. -/
theorem isIpt_iff_irreducible {f : F[X]} (hf : f.Monic)
    (hdeg : 0 < f.natDegree) :
    IsIpt f = true ↔ Irreducible f := sorry

/-- The source-semantic companion to `Ipt.isIpt_iff_no_late_gcd`: a `true` verdict is equivalent to
the absence of any monic divisor of `f` with degree in `(0, ℓ/2]`, and the loop is total on `F[X]`
regardless of the monicity of `f`. -/
theorem isIpt_spec {f : F[X]} (hf : f.Monic) (hdeg : 0 < f.natDegree) :
    IsIpt f = true ↔ ¬ ∃ g, g.Monic ∧ g ∣ f ∧ g.natDegree ∈ Finset.Ioc 0 (f.natDegree / 2) := sorry

/-- The recognizer form of IPT correctness: the executable `Bool` is `decide (Irreducible f)`. -/
theorem isIpt_eq_decide_irreducible
    {f : F[X]} [Decidable (Irreducible f)] (hf : f.Monic) (hdeg : 0 < f.natDegree) :
    IsIpt f = decide (Irreducible f) := sorry

/-- Soundness direction of Algorithm IPT: a `true` verdict yields irreducibility. -/
theorem isIpt_irreducible {f : F[X]} (hf : f.Monic)
    (hdeg : 0 < f.natDegree) (h : IsIpt f = true) :
    Irreducible f := sorry

/-- Completeness direction of Algorithm IPT: an irreducible monic `f` of positive degree gives
the verdict `true`. -/
theorem isIpt_of_irreducible {f : F[X]} (hf : f.Monic)
    (hdeg : 0 < f.natDegree) (h : Irreducible f) :
    IsIpt f = true := sorry

/-- Degree-one monic inputs pass the empty test loop. -/
theorem isIpt_of_natDegree_eq_one {f : F[X]} (hf : f.Monic)
    (hdeg : f.natDegree = 1) :
    IsIpt f = true := sorry

end

end Ipt

end
