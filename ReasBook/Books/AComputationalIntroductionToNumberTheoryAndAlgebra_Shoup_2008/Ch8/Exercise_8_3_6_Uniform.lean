/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.UniformOn

/-!
# Uniform law on `{0, …, n - 1}` and the residue map `X mod d`

The reusable primitives behind Exercise 8.3.6. The source's value set `{0, …, n - 1}` is the
canonical Lean type `Fin n`, so the uniform law `X ~ uniform_on {0, …, n - 1}` is owned by the
plain measure `uniformFin n := uniformOn Set.univ`. The source's reduction `X_d := X mod d` is
owned by the concrete function `reduceMod n d : Fin n → Fin d` with underlying value `x.val % d`.

Both are explicit data (no `Classical.choice`, no `Nonempty`): `uniformFin` is `uniformOn` and
`reduceMod` is `Nat.mod`. Later Chapter 8 uniform/counting items may import this module directly.
-/

open MeasureTheory ProbabilityTheory

@[expose] public section

namespace ProbabilityTheory

/-- The uniform distribution on the value set `{0, …, n - 1}`, realized on the canonical Lean
type `Fin n` as `uniformFin n := uniformOn Set.univ`. This is the law of the random variable `X`
of Exercise 8.3.6. -/
noncomputable def uniformFin (n : ℕ) : Measure (Fin n) := uniformOn (Set.univ : Set (Fin n))

/-- The uniform law `uniformFin n` is a probability measure on `Fin n` whenever `n` is
nonzero. -/
instance isProbabilityMeasure_uniformFin (n : ℕ) [NeZero n] : IsProbabilityMeasure (uniformFin n) :=
  instIsProbabilityMeasure_uniformOn_univ

/-- Value reading of the uniform law: on a finite event `s ⊆ {0, …, n - 1}`, `uniformFin n`
assigns the ratio `#s / n` of the cardinality of `s` to `n`. -/
theorem uniformFin_apply_finset [NeZero n] (s : Finset (Fin n)) :
    uniformFin n (s : Set (Fin n)) = s.card / n := sorry

/-- Point-mass reading of the uniform law: each of the `n` outcomes `i ∈ {0, …, n - 1}` carries
mass `1 / n`. -/
theorem uniformFin_apply_singleton [NeZero n] (i : Fin n) :
    uniformFin n ({i} : Set (Fin n)) = 1 / n := sorry

/-- The reduction random variable `X_d := X mod d` of Exercise 8.3.6, realized as the concrete
map `Fin n → Fin d` sending `x : Fin n` to the residue `x.val % d` seen as an element of
`Fin d`. The hypothesis `d > 0` is the source's positivity requirement on the divisor `d`; it
is exactly what makes the residue land in `{0, …, d - 1}`. -/
def reduceMod (n d : ℕ) (hd : 0 < d) : Fin n → Fin d :=
  fun x ↦ ⟨x.val % d, Nat.mod_lt _ hd⟩

/-- Value reading of the reduction: the underlying value of `reduceMod n d x` in `{0, …, d - 1}`
is the residue `x.val % d` of `x` modulo `d`. -/
theorem reduceMod_apply (n d : ℕ) (hd : 0 < d) (x : Fin n) :
    (reduceMod n d hd x).val = x.val % d := rfl

/-- The reduction map `reduceMod n d` is measurable for any measurable space structures on
`Fin n` and `Fin d`. -/
theorem reduceMod_measurable (n d : ℕ) (hd : 0 < d) [MeasurableSpace (Fin n)]
    [MeasurableSpace (Fin d)] : Measurable (reduceMod n d hd) := sorry

end ProbabilityTheory
