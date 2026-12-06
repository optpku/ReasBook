/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Nat.Size
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Well-behaved complexity functions

Section 3.5 "Faster integer arithmetic" of the source starts from the running time of the
quadratic-time algorithms of §3.3 for integer multiplication and division, and immediately notes
that these "are by no means the fastest possible". To compare the competing multiplication
algorithms that follow, the source assumes "that we have an algorithm that multiplies two integers
of length at most `ℓ` in time at most `M (ℓ)`", and "it is convenient (and reasonable) to assume
that `M` is a well-behaved complexity function". By this the source means: `M` maps positive
integers to positive real numbers, and there is a constant `γ ≥ 1` such that for all positive
integers `a` and `b`,
`1 ≤ M (a + b) / (M a + M b) ≤ γ`.

The source displays this as a single two-sided chain `1 ≤ M (a + b) / (M a + M b) ≤ γ`. Because one
inequality with `1 ≤ γ` also admits bounded `M` such as the constant function `M ≡ 1` — for which
Exercise 3.42 fails — the owner `WellBehavedComplexity.WellBehaved` below stores three conditions
faithful to the source's intent: positivity on positive integers, the lower bound
`M a + M b ≤ M (a + b)`, and the existence of a constant `γ ≥ 1` with the upper bound
`M (a + b) ≤ γ * (M a + M b)`. The `γ ≥ 1` clause is a redundancy given positivity: the upper bound
already forces `γ ≥ 1`, by taking `a = b`.

A proof of `WellBehavedComplexity.WellBehaved M` only records that such a `γ` exists, so the chosen
constant is not observable. The data-carrying counterpart is the structure
`WellBehavedComplexity.WithGamma`, which stores the function, the constant, and the two conditions
together; later running-time statements that need to name the constant use it (or the projection
`WellBehavedComplexity.chosenGamma`, defined by choice) and record the `1 ≤ γ` normalization.

This module is the reusable foundation for `Ch3/Definition_3_9_1.lean`. Later items of the chapter
(Exercises 3.42–3.47 and the polynomial-arithmetic developments that invoke "`M` is a well-behaved
complexity function") import this module directly to obtain `M`, `γ`, positivity, the
two-subadditivity bound, the ratio bound, and the strictly increasing growth fact that Exercise 3.42
derives from them.
-/

public section

namespace WellBehavedComplexity

/-- `M : ℕ → ℝ` is a *well-behaved complexity function* in the sense of the source's §3.5: `M`
maps positive integers to positive real numbers, `∀ a, 0 < a → 0 < M a`, its values on the positive
integers are subadditive from below, `M a + M b ≤ M (a + b)`, and there is a constant `γ` with
`1 ≤ γ` bounding them from above, `M (a + b) ≤ γ * (M a + M b)`. Together these say the ratio
`M (a + b) / (M a + M b)` lies in `[1, γ]`, exactly the source's two-sided inequality. Since `M` is
positive the bound `1 ≤ γ` is in fact forced, so it is a redundant presentation of the same content
rather than an independent assumption.

This is the active, reusable interface through which the chapter's Exercises 3.42–3.47 and the
polynomial-arithmetic running-time statements consume the source's complexity hypothesis. The
constant `γ` is existentially quantified (with the source's `1 ≤ γ` normalization recorded) so that
the class is proof-irrelevant; use `WithGamma` when the constant must be
named. -/
structure WellBehaved (M : ℕ → ℝ) : Prop where
  /-- `M` takes positive values on positive integers: `0 < M a` whenever `0 < a`. -/
  pos : ∀ a : ℕ, 0 < a → 0 < M a
  /-- The source's lower-bound clause `M a + M b ≤ M (a + b)` for all positive integers `a`, `b`.
  This is the `1 ≤ M (a + b) / (M a + M b)` half of the source's two-sided inequality, an
  independent condition that a bounded `M` such as `M ≡ 1` fails. -/
  add_mono : ∀ a b : ℕ, 0 < a → 0 < b → M a + M b ≤ M (a + b)
  /-- The source's upper-bound clause with the constant `γ` and its normalization `1 ≤ γ`: there is
  `γ` with `1 ≤ γ` and `M (a + b) ≤ γ * (M a + M b)` for all positive `a`, `b`. Together with `pos`
  and `add_mono` this says the ratio `M (a + b) / (M a + M b)` lies in `[1, γ]`. -/
  exists_gamma :
    ∃ γ : ℝ, 1 ≤ γ ∧ ∀ a b : ℕ, 0 < a → 0 < b → M (a + b) ≤ γ * (M a + M b)

/-- The observable form of a well-behaved complexity function: the function `M` together with an
explicitly stored subadditivity constant `gamma` and the two source conditions. Unlike the
`Prop`-valued owner `WellBehavedComplexity.WellBehaved`, this structure keeps the constant as data, so
downstream running-time statements can name the `γ` they use (for example in an `O`-constant) and
transport it along an equivalence of complexity functions. -/
structure WithGamma (M : ℕ → ℝ) where
  /-- `M` takes positive values on positive integers. -/
  pos : ∀ a : ℕ, 0 < a → 0 < M a
  /-- The source's lower-bound clause `M a + M b ≤ M (a + b)` on the positive integers. -/
  add_mono : ∀ a b : ℕ, 0 < a → 0 < b → M a + M b ≤ M (a + b)
  /-- The stored bounding constant `γ` of the source's definition. -/
  gamma : ℝ
  /-- The source's normalization `γ ≥ 1`. -/
  one_le_gamma : 1 ≤ gamma
  /-- The source's upper-bound inequality `M (a + b) ≤ γ * (M a + M b)` at the stored `γ`. -/
  add_le : ∀ a b : ℕ, 0 < a → 0 < b → M (a + b) ≤ gamma * (M a + M b)

/-- Forgetting the chosen constant of a `WithGamma` witness recovers the proof-irrelevant owner
`WellBehavedComplexity`. -/
def WithGamma.toWellBehaved {M : ℕ → ℝ} (G : WithGamma M) : WellBehaved M :=
  ⟨G.pos, G.add_mono, G.gamma, G.one_le_gamma, G.add_le⟩

/-- The canonical construction of a `WithGamma` witness from the source's two conditions and an
explicit constant `γ`: positivity of `M`, the normalization `1 ≤ γ`, and the subadditivity
inequality `M (a + b) ≤ γ * (M a + M b)`. -/
def WithGamma.ofGamma {M : ℕ → ℝ} (gamma : ℝ) (hgamma : 1 ≤ gamma)
    (hpos : ∀ a : ℕ, 0 < a → 0 < M a)
    (hmono : ∀ a b : ℕ, 0 < a → 0 < b → M a + M b ≤ M (a + b))
    (hadd : ∀ a b : ℕ, 0 < a → 0 < b → M (a + b) ≤ gamma * (M a + M b)) :
    WithGamma M :=
  ⟨hpos, hmono, gamma, hgamma, hadd⟩

/-- The defining content of a well-behaved complexity function, exhibiting the function `M`
together with the constant `γ` and the source conditions in one statement: `M` is positive on
positive integers, satisfies the lower bound `M a + M b ≤ M (a + b)`, and satisfies the upper bound
`M (a + b) ≤ γ * (M a + M b)` for all positive `a`, `b`. This is the source-semantic `_spec`
companion for `WellBehavedComplexity.WellBehaved`. -/
theorem spec (M : ℕ → ℝ) (h : WellBehaved M) :
    (∀ a : ℕ, 0 < a → 0 < M a) ∧
        (∀ a b : ℕ, 0 < a → 0 < b → M a + M b ≤ M (a + b)) ∧
      ∃ γ : ℝ, 1 ≤ γ ∧ ∀ a b : ℕ, 0 < a → 0 < b → M (a + b) ≤ γ * (M a + M b) :=
  sorry

/-- Recognition criterion for well-behaved complexity functions: `M` is well behaved exactly when
`M` is positive on positive integers, satisfies the source's lower bound `M a + M b ≤ M (a + b)`,
and admits a constant `γ` with the source's upper bound `M (a + b) ≤ γ * (M a + M b)`. The source's
normalization `1 ≤ γ` is omitted on the right because it follows from positivity (see
`one_le_gamma`); this `_iff` normal form lets later items build the owner from the informative
source conditions and recover them from an existing witness. -/
theorem iff (M : ℕ → ℝ) :
    WellBehaved M ↔
      (∀ a : ℕ, 0 < a → 0 < M a) ∧
        (∀ a b : ℕ, 0 < a → 0 < b → M a + M b ≤ M (a + b)) ∧
          ∃ γ : ℝ, ∀ a b : ℕ, 0 < a → 0 < b → M (a + b) ≤ γ * (M a + M b) :=
  sorry

/-- A well-behaved complexity function is positive at every positive integer, the first of the two
source conditions made available as a projection for downstream running-time estimates. -/
theorem pos_apply {M : ℕ → ℝ} (h : WellBehaved M) {a : ℕ} (ha : 0 < a) : 0 < M a :=
  sorry

/-- A well-behaved complexity function is nonvanishing at every positive integer: the
well-definedness condition for the ratio `M (a + b) / (M a + M b)` used throughout the chapter. -/
theorem ne_zero {M : ℕ → ℝ} (h : WellBehaved M) {a : ℕ} (ha : 0 < a) : M a ≠ 0 :=
  sorry

/-- The chosen subadditivity constant of a well-behaved complexity function, defined by choice from
the existential `exists_gamma` field. This is a `def` (not a class field) so that the
`Prop`-valued owner stays proof-irrelevant; use `chosenGamma_spec` for its defining property. -/
noncomputable def chosenGamma (M : ℕ → ℝ) (h : WellBehaved M) : ℝ :=
  Classical.choose h.exists_gamma

/-- The defining specification of `chosenGamma`: it satisfies `1 ≤ chosenGamma M h` and the
source's subadditivity inequality `M (a + b) ≤ chosenGamma M h * (M a + M b)` for all positive
`a`, `b`. -/
theorem chosenGamma_spec {M : ℕ → ℝ} (h : WellBehaved M) :
    1 ≤ chosenGamma M h ∧
      ∀ a b : ℕ, 0 < a → 0 < b → M (a + b) ≤ chosenGamma M h * (M a + M b) :=
  sorry

/-- The source's explicit normalization `γ ≥ 1` for a well-behaved complexity function, recovered
from the upper-bound inequality at `a = b` rather than assumed. -/
theorem one_le_gamma {M : ℕ → ℝ} (h : WellBehaved M) : 1 ≤ chosenGamma M h :=
  sorry

/-- The source's upper ratio inequality `M (a + b) / (M a + M b) ≤ γ` on its own, the half of the
two-sided definition that carries the growth information. -/
theorem ratio_le_gamma {M : ℕ → ℝ} (h : WellBehaved M) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    M (a + b) / (M a + M b) ≤ chosenGamma M h :=
  sorry

/-- The source's two-sided ratio inequality `1 ≤ M (a + b) / (M a + M b) ≤ γ`, made available on
its own for downstream estimates. Both halves now come from the owner's conditions: the lower bound
from `add_mono` together with positivity, the upper bound from the stored constant. -/
theorem ratio_bounds {M : ℕ → ℝ} (h : WellBehaved M) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    1 ≤ M (a + b) / (M a + M b) ∧ M (a + b) / (M a + M b) ≤ chosenGamma M h :=
  sorry

/-- The source's lower-bound ratio inequality `1 ≤ M (a + b) / (M a + M b)`. This is the
`1 ≤` half of the source's two-sided display; on the owner it follows from the lower-bound clause
`add_mono` together with positivity, so it is a genuine consequence of the definition rather than an
extra assumption. -/
theorem one_le_ratio {M : ℕ → ℝ} (h : WellBehaved M) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    1 ≤ M (a + b) / (M a + M b) :=
  sorry

/-- Exercise 3.42 (main clause): a well-behaved complexity function is strictly increasing on the
positive integers. This is the source's immediate consequence of the definition, and it is the
fact later running-time statements use to compare `M (len a)` across arguments. -/
theorem strictMonoOn_pos {M : ℕ → ℝ} (h : WellBehaved M) :
    StrictMonoOn M {n : ℕ | 0 < n} :=
  sorry

/-- Exercise 3.42 (comparison form): for a well-behaved complexity function and positive integers
`a`, `b` with `a < b`, one has `M a < M b`. -/
theorem lt_of_lt {M : ℕ → ℝ} (h : WellBehaved M) {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    M a < M b :=
  sorry

/-- Exercise 3.42 (monotonicity form): a well-behaved complexity function is monotone on the
positive integers, `a ≤ b → M a ≤ M b` for `0 < a`. This is the order-theoretic normal form of
`strictMonoOn_pos` used by running-time comparisons. -/
theorem monotoneOn_pos {M : ℕ → ℝ} (h : WellBehaved M) :
    MonotoneOn M {n : ℕ | 0 < n} :=
  sorry

/-- The source's model `M (ℓ) := α * ℓ ^ β` with `α > 0`, `β ≥ 1` is a well-behaved complexity
function: `M` is positive on positive integers, and `(a + b) ^ β ≤ 2 ^ β * (a ^ β + b ^ β)` gives
the subadditivity constant `γ := α * 2 ^ β / α = 2 ^ β`. This is the canonical standard model
witnessing that the notion is non-vacuous, recorded as a named theorem for later reuse (see
Exercise 3.44). -/
theorem powerLaw (α β : ℝ) (hα : 0 < α) (hβ : 1 ≤ β) :
    WellBehaved (fun ℓ : ℕ => α * (ℓ : ℝ) ^ β) :=
  sorry

/-- The canonical standard model of a well-behaved complexity function together with its stored
constant: the power law `M (ℓ) := α * ℓ ^ β` with `α > 0`, `β ≥ 1` and `γ := 2 ^ β`. The carrier
`M`, the lower-bound law, and the constant `γ` are constructed as data (the lower bound is proved
from `0 < a ≤ a + b` and `β ≥ 1`); the upper-bound law is supplied by the explicit proof argument
`hadd`, so this `def` has no data-valued `sorryAx`. The source-faithful statement that the upper law
holds for the power law is the companion theorem `powerLawWithGamma_spec`. -/
noncomputable def powerLawWithGamma (α β : ℝ) (hα : 0 < α) (hβ : 1 ≤ β)
    (hadd : ∀ a b : ℕ, 0 < a → 0 < b →
      α * ((a + b : ℕ) : ℝ) ^ β ≤ (2 : ℝ) ^ β * (α * (a : ℝ) ^ β + α * (b : ℝ) ^ β)) :
    WithGamma (fun ℓ : ℕ => α * (ℓ : ℝ) ^ β) where
  pos a ha := mul_pos hα (Real.rpow_pos_of_pos (by exact_mod_cast ha) β)
  add_mono a b _ _ := by
    have h0a : (0 : ℝ) ≤ (a : ℝ) := by positivity
    have h0b : (0 : ℝ) ≤ (b : ℝ) := by positivity
    have hsum : (0 : ℝ) ≤ ((a + b : ℕ) : ℝ) := by positivity
    have hb1 : (0 : ℝ) ≤ β - 1 := by linarith
    have key : ∀ x : ℝ, (x = (a : ℝ) ∨ x = (b : ℝ)) → x ^ β ≤ x * ((a + b : ℕ) : ℝ) ^ (β - 1) := by
      intro x hx
      have hx0 : 0 ≤ x := by rcases hx with h | h <;> simp [h, h0a, h0b]
      have hxs : x ≤ ((a + b : ℕ) : ℝ) := by
        rcases hx with h | h
        · rw [h]; exact_mod_cast Nat.le_add_right a b
        · rw [h]; exact_mod_cast Nat.le_add_left b a
      calc x ^ β = x * x ^ (β - 1) := by
            rw [show β = 1 + (β - 1) by ring, Real.rpow_one_add' hx0 (by linarith)]
            ring
        _ ≤ x * ((a + b : ℕ) : ℝ) ^ (β - 1) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx0 hxs hb1) hx0
    have e : ((a : ℝ) + (b : ℝ)) = ((a + b : ℕ) : ℝ) := by push_cast; ring
    calc α * (a : ℝ) ^ β + α * (b : ℝ) ^ β
        = α * ((a : ℝ) ^ β + (b : ℝ) ^ β) := by ring
      _ ≤ α * ((a + b : ℕ) : ℝ) ^ β := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hα)
          calc (a : ℝ) ^ β + (b : ℝ) ^ β
              ≤ (a : ℝ) * ((a + b : ℕ) : ℝ) ^ (β - 1)
                  + (b : ℝ) * ((a + b : ℕ) : ℝ) ^ (β - 1) :=
                add_le_add (key a (Or.inl rfl)) (key b (Or.inr rfl))
            _ = ((a : ℝ) + (b : ℝ)) * ((a + b : ℕ) : ℝ) ^ (β - 1) := by ring
            _ = ((a + b : ℕ) : ℝ) * ((a + b : ℕ) : ℝ) ^ (β - 1) := by rw [e]
            _ = ((a + b : ℕ) : ℝ) ^ β := by
                rw [show β = 1 + (β - 1) by ring, Real.rpow_one_add' hsum (by linarith)]
                ring
  gamma := 2 ^ β
  one_le_gamma := Real.one_le_rpow (by norm_num) (by linarith)
  add_le := hadd

/-- The source's power-law model `M (ℓ) := α * ℓ ^ β` with `α > 0`, `β ≥ 1` satisfies the upper
defining law of a well-behaved complexity function at the constant `γ := 2 ^ β`, witnessed by
`powerLawWithGamma`: the normalization `1 ≤ 2 ^ β` and the subadditivity inequality
`(a + b) ^ β ≤ 2 ^ β * (a ^ β + b ^ β)` for positive integers `a`, `b` (see Exercise 3.44). -/
theorem powerLawWithGamma_spec (α β : ℝ) (hα : 0 < α) (hβ : 1 ≤ β) :
    1 ≤ (2 : ℝ) ^ β ∧
      ∀ a b : ℕ, 0 < a → 0 < b →
        α * ((a + b : ℕ) : ℝ) ^ β ≤ (2 : ℝ) ^ β * (α * (a : ℝ) ^ β + α * (b : ℝ) ^ β) :=
  sorry

end WellBehavedComplexity

end
