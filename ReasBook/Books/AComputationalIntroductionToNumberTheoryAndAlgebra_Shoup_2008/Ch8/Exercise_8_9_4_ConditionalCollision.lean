/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ENNReal.Real
import Mathlib.Tactic.FieldSimp

/-!
# Conditional collision probability of a joint law

The reusable owners behind clause (a) of the book's Exercise 8.71 (Exercise 8.9.4): for a joint law
`q : PMF (S × V)` of a pair `(X, Z)`, the *conditional self-collision* at a value `u` of `Z`,

* `PMF.condSelfCollision q u = ∑ s, (P[X = s ∧ Z = u] / P[Z = u]) ^ 2`,

the source's `β(u) = ∑_{s ∈ S} P[X = s | Z = u] ^ 2`, and its `Z`-average, the *mean conditional
collision*

* `PMF.condCollisionMean q = ∑_{u : P[Z = u] ≠ 0} P[Z = u] * β(u)`,

the source's `β' = ∑_{u ∈ U} β(u) * P[Z = u]`, where `U` is the set of values taken by `Z` with
non-zero probability.

Both quantities are concrete real-valued data computed from `q`, so the owners live in `Type`, not
`Prop`; only their companion laws are proof obligations. The conditional probability
`P[X = s | Z = u]` is read from the ratio `q (s, u) / (q.map Prod.snd) u` of the joint and marginal
masses, and the sum defining `condCollisionMean` runs over the finite filter
`{u | (q.map Prod.snd) u ≠ 0}` of `U`, so no division by zero is exposed. These primitive owners are
imported directly by `Ch8/Exercise_8_9_4.lean` and by the still-unformalized leftover hash lemma
(Theorem 8.37), where `β'` is the collision term of the radicand `m * β' + α`.
-/

open MeasureTheory ProbabilityTheory ENNReal

@[expose] public section

universe u v

namespace ProbabilityTheory

namespace PMF

variable {S : Type u} {V : Type v}

/-- `PMF.condSelfCollision q u` is the conditional self-collision `β(u) = ∑ s, P[X = s | Z = u] ^ 2`
of a joint law `q : PMF (S × V)` for the pair `(X, Z)`, at a value `u` of `Z`. The conditional
probability `P[X = s | Z = u]` is the ratio `q (s, u) / (q.map Prod.snd) u` of the joint mass to the
marginal mass of `Z`. This is the concrete real-valued data owner of the quantity `β(u)` of
clause (a) of the book's Exercise 8.71 (Exercise 8.9.4). -/
noncomputable def condSelfCollision [Fintype S] (q : PMF (S × V)) (u : V) : ℝ :=
  ∑ s, ((q (s, u)).toReal / ((q.map Prod.snd) u).toReal) ^ 2

/-- Defining formula for `PMF.condSelfCollision`: it is the finite sum of squared conditional
masses `∑ s, (q (s, u) / (q.map Prod.snd) u) ^ 2`. -/
theorem condSelfCollision_def [Fintype S] (q : PMF (S × V)) (u : V) :
    condSelfCollision q u =
      ∑ s, ((q (s, u)).toReal / ((q.map Prod.snd) u).toReal) ^ 2 :=
  rfl

/-- `PMF.condCollisionMean q` is the mean conditional collision
`β' = ∑_{u ∈ U} β(u) * P[Z = u]` of a joint law `q : PMF (S × V)` for the pair `(X, Z)`, where `U`
is the set of values `u` with `P[Z = u] ≠ 0`. It is the concrete real-valued data owner of the
quantity `β'` of clause (a) of the book's Exercise 8.71 (Exercise 8.9.4), and the collision term of
the radicand `m * β' + α`. -/
noncomputable def condCollisionMean [Fintype S] [Fintype V] [DecidableEq V]
    (q : PMF (S × V)) : ℝ :=
  ∑ u ∈ Finset.univ.filter (fun u : V => q.map Prod.snd u ≠ 0),
    ((q.map Prod.snd) u).toReal * condSelfCollision q u

/-- Defining formula for `PMF.condCollisionMean`: it is the finite sum
`∑_{u ∈ U} P[Z = u] * β(u)` over the values `u` of `Z` with non-zero probability. -/
theorem condCollisionMean_def [Fintype S] [Fintype V] [DecidableEq V] (q : PMF (S × V)) :
    condCollisionMean q =
      ∑ u ∈ Finset.univ.filter (fun u : V => q.map Prod.snd u ≠ 0),
        ((q.map Prod.snd) u).toReal * condSelfCollision q u :=
  rfl

/-- The mean conditional collision `β'` is nonnegative, `0 ≤ β'`; it is a weighted average of the
nonnegative conditional self-collisions `β(u)`. -/
theorem condCollisionMean_nonneg [Fintype S] [Fintype V] [DecidableEq V] (q : PMF (S × V)) :
    0 ≤ condCollisionMean q :=
  Finset.sum_nonneg fun _u _ ↦
    mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The conditional collision mean of the graph law of a uniform draw from `S'`.
On an occupied fiber of size `n`, the conditional collision probability is `1/n`
and the marginal probability is `n/|S'|`. Each occupied fiber contributes `1/|S'|`. -/
noncomputable def implicitCollisionMean [DecidableEq V]
    (S' : Finset S) (f : S → V) : ℝ :=
  ((S'.image f).card : ℝ) / (S'.card : ℝ)

theorem implicitCollisionMean_def [DecidableEq V]
    (S' : Finset S) (f : S → V) :
    implicitCollisionMean S' f =
      ∑ _u ∈ S'.image f, (S'.card : ℝ)⁻¹ := by
  simp [implicitCollisionMean, div_eq_mul_inv, nsmul_eq_mul]

theorem implicitCollisionMean_nonneg [DecidableEq V]
    (S' : Finset S) (f : S → V) : 0 ≤ implicitCollisionMean S' f :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The cardinality formula holds for every function `f`. -/
theorem implicitCollisionMean_eq_card_image_div [DecidableEq V]
    (S' : Finset S) (f : S → V) :
    implicitCollisionMean S' f = ((S'.image f).card : ℝ) / (S'.card : ℝ) :=
  rfl

open scoped Classical in
private theorem graph_joint [Fintype S] [DecidableEq V]
    (s : Finset S) (hs : s.Nonempty) (f : S → V) (x : S) (u : V) :
    (_root_.PMF.uniformOfFinset s hs).map (fun a ↦ (a, f a)) (x, u) =
      if x ∈ s.filter (fun a ↦ f a = u) then (s.card : ℝ≥0∞)⁻¹ else 0 := by
  classical
  rw [_root_.PMF.map_apply, tsum_fintype, Finset.sum_eq_single x]
  · by_cases h : f x = u
    · simp [_root_.PMF.uniformOfFinset_apply, h]
    · simp [h, Ne.symm h]
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

private theorem graph_marginal [Fintype S] [DecidableEq V]
    (s : Finset S) (hs : s.Nonempty) (f : S → V) (u : V) :
    ((_root_.PMF.uniformOfFinset s hs).map (fun a ↦ (a, f a))).map Prod.snd u =
      ((s.filter (fun a ↦ f a = u)).card : ℝ≥0∞) * (s.card : ℝ≥0∞)⁻¹ := by
  classical
  rw [_root_.PMF.map_comp, _root_.PMF.map_apply, tsum_fintype, ← nsmul_eq_mul, ← Finset.sum_const]
  let t := s.filter (fun a ↦ f a = u)
  change _ = ∑ _a ∈ t, (s.card : ℝ≥0∞)⁻¹
  have ht : t = Finset.univ.filter (fun a ↦ a ∈ t) := by simp
  conv_rhs => rw [ht, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : f a = u
  · simp [t, _root_.PMF.uniformOfFinset_apply, h]
  · simp [t, h, Ne.symm h]

/-- The graph-law average equals the cardinality formula in Exercise 8.71(b). -/
theorem condCollisionMean_uniform_graph [Fintype S] [Fintype V] [DecidableEq V]
    (s : Finset S) (hs : s.Nonempty) (f : S → V) :
    condCollisionMean ((_root_.PMF.uniformOfFinset s hs).map (fun x ↦ (x, f x))) =
      implicitCollisionMean s f := by
  classical
  let q := (_root_.PMF.uniformOfFinset s hs).map (fun x ↦ (x, f x))
  let fiber : V → Finset S := fun u ↦ s.filter (fun x ↦ f x = u)
  have hcard : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  have hmem (u : V) : (fiber u).Nonempty ↔ u ∈ s.image f := by
    simp [Finset.Nonempty, fiber, Finset.mem_image]
  unfold condCollisionMean
  change (∑ u ∈ Finset.univ.filter (fun u ↦ q.map Prod.snd u ≠ 0),
    (q.map Prod.snd u).toReal * condSelfCollision q u) = _
  rw [implicitCollisionMean_def]
  apply Finset.sum_congr
  · ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [show q.map Prod.snd u = ((fiber u).card : ℝ≥0∞) * (s.card : ℝ≥0∞)⁻¹
      from graph_marginal s hs f u]
    simp [← Finset.nonempty_iff_ne_empty, ← hmem]
  · intro u hu
    have hne : ((fiber u).card : ℝ) ≠ 0 := by
      exact_mod_cast ((hmem u).2 hu).card_ne_zero
    have hMarginal : (q.map Prod.snd u).toReal =
        ((fiber u).card : ℝ) * (s.card : ℝ)⁻¹ := by
      rw [show q.map Prod.snd u = ((fiber u).card : ℝ≥0∞) * (s.card : ℝ≥0∞)⁻¹
        from graph_marginal s hs f u]
      simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have hJoint (x : S) : (q (x, u)).toReal =
        if x ∈ fiber u then (s.card : ℝ)⁻¹ else 0 := by
      rw [show q (x, u) = if x ∈ fiber u then (s.card : ℝ≥0∞)⁻¹ else 0
        from graph_joint s hs f x u]
      simp only [apply_ite ENNReal.toReal, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        ENNReal.toReal_zero]
    rw [condSelfCollision_def, hMarginal]
    simp_rw [hJoint]
    have hratio : (s.card : ℝ)⁻¹ / (((fiber u).card : ℝ) * (s.card : ℝ)⁻¹) =
        ((fiber u).card : ℝ)⁻¹ := by field_simp
    simp_rw [apply_ite (fun z : ℝ ↦ (z / (((fiber u).card : ℝ) * (s.card : ℝ)⁻¹)) ^ 2),
      zero_div, zero_pow (by decide : 2 ≠ 0), hratio]
    rw [← Finset.sum_filter]
    have hf : Finset.univ.filter (fun x ↦ x ∈ fiber u) = fiber u := by simp
    rw [hf, Finset.sum_const, nsmul_eq_mul]
    field_simp

end PMF

end ProbabilityTheory
