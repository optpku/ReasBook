/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Function.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Real.Basic

/-!
# Elementary symmetric sums of a finite family

The reusable owner behind Exercise 8.39 (pipeline label `Exercise 8.6.6`): for a finset `s` of
indices, a family `f : ι → ℝ` and `n : ℕ`, the *n-th elementary symmetric sum*
`Finset.esymmSum s f n = ∑ t ∈ s.powersetCard n, ∏ i ∈ t, f i`, i.e. the source function
`Pₙ(α₁, …, α_m) = ∑_{T ∈ S⁽ⁿ⁾} ∏_{t ∈ T} α_t` for non-negative reals `α` summing to `1` on
`S = {1, …, m}` (here `s = Finset.univ`, `S⁽ⁿ⁾ = s.powersetCard n`).

The quantity is concrete `ℝ`-valued data computed from `f`, so the owner lives in `Type`, not
`Prop`. It is definitionally the source expression and equals `Multiset.esymm (s.map f) n`, the
canonical mathlib owner of the invariant; `esymmSum_eq_esymm` records that bridge. The transfer
vector `Finset.smooth` realizes the hint's replacement of a pair `(f s, f t)` by
`(f s + ε, f t − ε)`. Only the companion laws are proof obligations.

The characteristic values (`n = 0`: `1`; `n = 1`: `∑ i, f i`; `n = 2`: `∑_{i<j} f i f j`) are
exposed as readable specializations rather than baked into the owner.
-/

open Function

public section

universe u

namespace Finset

variable {ι : Type u}

/-- `Finset.esymmSum s f n` is the `n`-th elementary symmetric sum
`∑ t ∈ s.powersetCard n, ∏ i ∈ t, f i` of the family `f` over the finite index set `s`, i.e. the sum
of the `n`-fold products `∏ i ∈ t, f i` over all `n`-element subsets `t ⊆ s`. This is the
concrete `ℝ`-valued data owner of the source function `Pₙ : ∑_{T ∈ S⁽ⁿ⁾} ∏_{t ∈ T} α_t`. -/
noncomputable def esymmSum (s : Finset ι) (f : ι → ℝ) (n : ℕ) : ℝ :=
  ∑ t ∈ s.powersetCard n, ∏ i ∈ t, f i

/-- The source-facing elementary symmetric sum `Finset.esymmSum s f n` agrees with the canonical
mathlib owner `Multiset.esymm (s.map f) n` of the invariant; this is `Finset.esymm_map_val`. -/
theorem esymmSum_eq_esymm (s : Finset ι) (f : ι → ℝ) (n : ℕ) :
    esymmSum s f n = (s.val.map f).esymm n :=
  sorry

/-- `Finset.smooth f s t ε` is the vector obtained from `f` by transferring `ε` from `t` to `s`,
replacing the pair `(f s, f t)` by `(f s + ε, f t − ε)`, fixing all other coordinates. It is the
concrete transfer vector of the hint in the source. -/
noncomputable def smooth [DecidableEq ι] (f : ι → ℝ) (s t : ι) (ε : ℝ) : ι → ℝ :=
  Function.update (Function.update f s (f s + ε)) t (f t - ε)

/-- The transferred vector `Finset.smooth f s t ε` takes the value `f s + ε` at the source index
`s`, recording the concrete data of the transfer of `ε` to `s`. -/
theorem smooth_apply_self [DecidableEq ι] (f : ι → ℝ) (s t : ι) (ε : ℝ) :
    smooth f s t ε s = f s + ε :=
  sorry

/-- The transferred vector `Finset.smooth f s t ε` takes the value `f t − ε` at the target index `t`
for distinct `s`, recording the concrete data of the transfer of `ε` away from `t`. -/
theorem smooth_apply_other [DecidableEq ι] (f : ι → ℝ) {s t : ι} (hst : t ≠ s) (ε : ℝ) :
    smooth f s t ε t = f t - ε :=
  sorry

/-- The transferred vector fixes every coordinate other than `s` and `t`: for `u` distinct from
both, `Finset.smooth f s t ε u = f u`. -/
theorem smooth_apply_ne [DecidableEq ι] (f : ι → ℝ) {s t u : ι} (hs : u ≠ s) (ht : u ≠ t)
    (ε : ℝ) : smooth f s t ε u = f u :=
  sorry

/-- The transfer `Finset.smooth f s t ε` preserves the sum of the family:
`∑ i, smooth f s t ε i = ∑ i, f i`, since it moves `ε` between coordinates. -/
theorem smooth_sum [Fintype ι] [DecidableEq ι] (f : ι → ℝ) (s t : ι) (ε : ℝ) :
    ∑ i, smooth f s t ε i = ∑ i, f i :=
  sorry

/-- `Finset.esymmSum s (fun _ ↦ c) n` evaluates on a constant family to the binomial average
`(Nat.choose s.card n : ℝ) * c ^ n`; this is the source's uniform value `(1/m)ⁿ · C(m, n)`. -/
theorem esymmSum_const (s : Finset ι) (c : ℝ) (n : ℕ) :
    esymmSum s (fun _ ↦ c) n = (Nat.choose s.card n : ℝ) * c ^ n :=
  sorry

/-- `Finset.esymmSum s f 0 = 1` for `f : ι → ℝ`: the zeroth elementary symmetric sum is the empty
product over the unique `0`-element subset of `s`. This is the source case `P₀ = 1`. -/
theorem esymmSum_zero (s : Finset ι) (f : ι → ℝ) : esymmSum s f 0 = 1 :=
  sorry

/-- `Finset.esymmSum s f 1 = ∑ i ∈ s, f i` for `f : ι → ℝ`: the first elementary symmetric sum is
the sum of the family over `s`, matching the source's `P₁ = ∑ i, α i`. -/
theorem esymmSum_one (s : Finset ι) (f : ι → ℝ) :
    esymmSum s f 1 = ∑ i ∈ s, f i :=
  sorry

/-- `Finset.esymmSum s f 2 = ∑ i ∈ s, ∑ j ∈ s.filter (i < j), f i * f j` for `f : ι → ℝ`: the second
elementary symmetric sum is the sum of the pairwise products `∑_{i<j} f i f j`, matching the
source's `P₂ = ∑_{i<j} α i α j`. -/
theorem esymmSum_two [LinearOrder ι] (s : Finset ι) (f : ι → ℝ) :
    esymmSum s f 2 = ∑ i ∈ s, ∑ j ∈ s.filter (i < ·), f i * f j :=
  sorry

end Finset
