/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_3_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Theorem_1_3_9
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_64
import ReasLib.Optimization.Oracle.Deferred.Price
import ReasLib.Optimization.Oracle.Orthogonal.CenterLimit
import ReasLib.Optimization.Oracle.Scalar.Scale

open scoped NesterovInfinity

/-!
# Exact-value lower bounds for (3.2.8)

For the product construction an objective is built as the maximum of zero and a sequence of affine
coordinate cuts. Every reply remains equal to the final function value.
The integer estimate retains the actual number of cuts on a least-used
coordinate. In one dimension a pair of possible interval replacements can
share the same reply. This preserves the printed logarithmic coefficient at
all accuracies. For at least 33 dimensions, blocks of orthogonal
queries give the same coefficient with the dimension factor. An explicit
query count extends the finite precision result in dimensions 2 through 32.
-/
noncomputable section

universe v

open EuclideanSpace
open scoped ConvexLipschitz
variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "coordEquiv" => EuclideanSpace.equiv (Fin n) ℝ

/-- Helper for Theorem 3.50: membership in the coordinate image of `B∞(0, R)` is exactly
membership of the transported point in `B∞(0, R)`. -/
private theorem mem_coordImage_linftyClosedBall_iff
    {R : NNReal} {x : Fin n → ℝ} :
    x ∈ coordEquiv '' (linftyClosedBall R : Set E) ↔
      (EuclideanSpace.equiv (Fin n) ℝ).symm x ∈ linftyClosedBall R := by
  constructor
  · intro hx
    rcases hx with ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    refine ⟨(EuclideanSpace.equiv (Fin n) ℝ).symm x, hx, ?_⟩
    simpa using (EuclideanSpace.equiv (Fin n) ℝ).apply_symm_apply x

/-- On `B∞(0, R)`, the textbook `ℓ∞`-Lipschitz estimate is equivalent to the Chapter 1
coordinate-transported `LipschitzOnWith` bridge. The source-facing Theorem 3.50 class keeps the
`‖·‖∞` surface and uses this theorem only as a companion view. -/
theorem linftyClosedBall_lipschitz_iff_lipschitzOnWith_coordImage
    {f : E → ℝ} {R M : NNReal} :
    (∀ x ∈ linftyClosedBall R, ∀ y ∈ linftyClosedBall R,
      |f x - f y| ≤ (M : ℝ) * ‖x - y‖∞) ↔
      LipschitzOnWith M (f ∘ (EuclideanSpace.equiv (Fin n) ℝ).symm)
        (coordEquiv '' (linftyClosedBall R : Set E)) := by
  -- Rewrite the canonical `LipschitzOnWith` owner into the source-facing `ℓ∞` inequality.
  rw [lipschitzOnWith_iff_dist_le_mul]
  constructor
  · intro hf x hx y hy
    have hx' : (EuclideanSpace.equiv (Fin n) ℝ).symm x ∈ linftyClosedBall R :=
      mem_coordImage_linftyClosedBall_iff.mp hx
    have hy' : (EuclideanSpace.equiv (Fin n) ℝ).symm y ∈ linftyClosedBall R :=
      mem_coordImage_linftyClosedBall_iff.mp hy
    -- Transport the pointwise bound back from coordinates to the original `ℓ∞` surface.
    simpa [Function.comp, Real.dist_eq, linftyNorm_eq_coordNorm] using!
      hf ((EuclideanSpace.equiv (Fin n) ℝ).symm x) hx'
        ((EuclideanSpace.equiv (Fin n) ℝ).symm y) hy'
  · intro hf x hx y hy
    have hx' : coordEquiv x ∈ coordEquiv '' (linftyClosedBall R : Set E) := by
      exact ⟨x, hx, rfl⟩
    have hy' : coordEquiv y ∈ coordEquiv '' (linftyClosedBall R : Set E) := by
      exact ⟨y, hy, rfl⟩
    -- The coordinate-image Lipschitz estimate is exactly the source-facing one after rewriting.
    simpa [Function.comp, Real.dist_eq, linftyNorm_eq_coordNorm] using!
      hf (coordEquiv x) hx' (coordEquiv y) hy'

namespace SetConstrainedMinimizationProblem

/-- The constrained problem class used in Theorem 3.50 is the Chapter 1 owner
`SetConstrainedMinimizationProblem` together with the textbook hypotheses that the feasible set is
nonempty and convex, lies in the ambient closed `ℓ∞`-ball `B∞(0, R)`, and belongs to the
source-facing Chapter 3 class `𝓕_{M}^{0,0}(B∞(0, R))`. The ball radius is carried on the canonical
nonnegative owner `R : NNReal`, rather than as a raw real plus a separate positivity guard. -/
class IsInLinftyConstrainedProblemClass
    (problem : SetConstrainedMinimizationProblem E) (R M : NNReal) : Prop where
  feasibleSet_nonempty : problem.feasibleSet.Nonempty
  feasibleSet_convex : Convex ℝ problem.feasibleSet
  feasibleSet_subset_linftyClosedBall : problem.feasibleSet ⊆ linftyClosedBall R
  objective_mem_F00 : problem.objective ∈ 𝓕⁰⁰[M](linftyClosedBall R)

theorem isInLinftyConstrainedProblemClass_iff
    (problem : SetConstrainedMinimizationProblem E) (R M : NNReal) :
    problem.IsInLinftyConstrainedProblemClass R M ↔
      problem.feasibleSet.Nonempty ∧
        Convex ℝ problem.feasibleSet ∧
        problem.feasibleSet ⊆ linftyClosedBall R ∧
        problem.objective ∈ 𝓕⁰⁰[M](linftyClosedBall R) := by
  constructor
  · intro h
    exact ⟨h.feasibleSet_nonempty, h.feasibleSet_convex,
      h.feasibleSet_subset_linftyClosedBall, h.objective_mem_F00⟩
  · rintro ⟨h_nonempty, h_convex, h_subset, h_mem⟩
    exact ⟨h_nonempty, h_convex, h_subset, h_mem⟩

end SetConstrainedMinimizationProblem

namespace DeterministicValueOracleMethod

/-- A deterministic value-oracle method solves the constrained problem class from Theorem 3.50
within `T` calls when, for every admissible constrained problem, the feasible-set-specialized
method queries only inside `B∞(0, R)` and its transcript-based output is an `ε`-approximate
minimizer in the canonical Chapter 1 sense. -/
def SolvesLinftyConstrainedProblemClassWithin
    (method : Set E → DeterministicValueOracleMethod E)
    (R M : NNReal) (ε : ℝ) (T : ℕ) : Prop :=
  ∀ problem : SetConstrainedMinimizationProblem E,
    problem.IsInLinftyConstrainedProblemClass R M →
      (∀ t : ℕ, t < T → (method problem.feasibleSet).queryAfter problem t ∈ linftyClosedBall R) ∧
        problem.IsApproximateMinimizer ε ((method problem.feasibleSet).outputAfter problem T)

end DeterministicValueOracleMethod

/-- Helper for Theorem 3.50: the ambient closed `ℓ∞`-ball is convex. -/
private theorem linftyClosedBall_convex (R : NNReal) :
    Convex ℝ (linftyClosedBall R : Set E) := by
  -- The ball is the closed ball of the chapter's `ℓ∞` seminorm owner.
  simpa [EuclideanSpace.linftyClosedBall] using
    (EuclideanSpace.linftySeminorm n).convex_closedBall (0 : E) (R : ℝ)

namespace DeterministicValueOracleMethod

/-- Keep the full ordered list from Chapter 1. -/
def asProtocol (m : DeterministicValueOracleMethod E) :
    ValueAdversary.Protocol (Fin n) (List (E × ℝ)) where
  initial := []
  query := m.query
  advance h v := h ++ [(m.query h, v)]
  output := m.output

theorem asProtocol_run (m : DeterministicValueOracleMethod E) (f : E → ℝ) (T : ℕ) :
    m.asProtocol.run f T = m.oracleTranscript f T := by
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [ValueAdversary.Protocol.run, ih]
    rfl

end DeterministicValueOracleMethod

private theorem controlled_lipschitz {f : E → ℝ} {M : NNReal}
    (h : ValueAdversary.Controlled f M) : LipschitzWith M f := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.dist_eq, abs_le]
  have he (x y : E) : f x - f y ≤ M * dist x y := by
    refine h x y _ dist_nonneg (fun i => ?_)
    rw [dist_eq_norm]
    simpa using (PiLp.norm_apply_le (x-y) i)
  have hh := he y x
  rw [dist_comm] at hh
  exact ⟨by linarith only [hh], he x y⟩

private theorem controlled_output_le_add {R M : NNReal} {ε : ℝ} {T : ℕ}
    (method : Set E → DeterministicValueOracleMethod E)
    (hmethod : DeterministicValueOracleMethod.SolvesLinftyConstrainedProblemClassWithin
      method R M ε T) {f : E → ℝ} {z : E}
    (hc : ConvexOn ℝ Set.univ f) (hl : ValueAdversary.Controlled f M)
    (hz : ∀ i, |z i| ≤ R) :
    f ((method (linftyClosedBall R)).asProtocol.output
      ((method (linftyClosedBall R)).asProtocol.run f T)) ≤ f z + ε := by
  let Q : Set E := linftyClosedBall R
  let m := method Q
  have hz' : z ∈ Q := by
    rw [show Q = linftyClosedBall R from rfl, mem_linftyClosedBall_iff, linftyNorm_eq_coordNorm]
    exact (pi_norm_le_iff_of_nonneg R.2).mpr hz
  let P := SetConstrainedMinimizationProblem.mk Q f
  have hQ := linftyClosedBall_convex (n := n) R
  have hP : P.IsInLinftyConstrainedProblemClass R M := by
    exact ⟨⟨z, hz'⟩, hQ, Set.Subset.rfl, ConvexLipschitzOn.mem_F00
      (hc.subset (Set.subset_univ Q) hQ) (controlled_lipschitz hl).lipschitzOnWith⟩
  have htest := (hmethod P hP).2.2
  have ht : f (m.outputAfter f T) ≤ f z + ε := by
    have h := htest.trans (add_le_add_left (P.optimalValue_le_of_mem_feasibleSet hz')
      (ε : EReal))
    change ((f (m.outputAfter f T) : ℝ) : EReal) ≤ (f z : EReal) + (ε : EReal) at h
    exact_mod_cast h
  change f (m.asProtocol.output (m.asProtocol.run f T)) ≤ f z + ε
  rw [m.asProtocol_run]
  exact ht

private theorem controlled_output_le {R M : NNReal} {ε : ℝ} {T : ℕ}
    (method : Set E → DeterministicValueOracleMethod E)
    (hmethod : DeterministicValueOracleMethod.SolvesLinftyConstrainedProblemClassWithin
      method R M ε T) {f : E → ℝ} {z : E}
    (hc : ConvexOn ℝ Set.univ f) (hl : ValueAdversary.Controlled f M)
    (_hp : ∀ x, 0 ≤ f x) (hz : ∀ i, |z i| ≤ R) (he : f z = 0) :
    f ((method (linftyClosedBall R)).asProtocol.output
      ((method (linftyClosedBall R)).asProtocol.run f T)) ≤ ε := by
  simpa only [he, zero_add] using controlled_output_le_add method hmethod hc hl hz

/-- An integer lower bound for exact function values. The construction also
satisfies the stronger coordinate sup-norm Lipschitz condition. -/
theorem deterministic_value_oracle_query_lower_bound_discrete
    (b : ValueAdversary.Plan) (hn : 1 ≤ n) {R M : NNReal} {ε : ℝ} {T : ℕ}
    (method : Set E → DeterministicValueOracleMethod E)
    (hmethod : DeterministicValueOracleMethod.SolvesLinftyConstrainedProblemClassWithin
      method R M ε T) :
    ∃ d : ℕ, n * d ≤ T ∧ b.a d * ((M : ℝ) * R * b.weight d) ≤ ε := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let Q : Set E := linftyClosedBall R
  let m := method Q
  obtain ⟨f, z, d, hd, hc, hl, hp, hz, he, hb⟩ :=
    m.asProtocol.hard_instance b R.coe_nonneg M.coe_nonneg T
  exact ⟨d, by simpa using hd, hb.trans (controlled_output_le method hmethod hc hl hp hz he)⟩

/-- For fewer than `(d+1)n` calls the worst-case error is at least `MR` for
zero completed rounds and `MR/(6·5^(d-1))` for positive `d`. -/
theorem deterministic_value_oracle_query_budget
    (hn : 1 ≤ n) {R M : NNReal} {ε : ℝ} {T d : ℕ}
    (method : Set E → DeterministicValueOracleMethod E)
    (hR : 0 < (R : ℝ)) (hM : 0 < (M : ℝ))
    (hmethod : DeterministicValueOracleMethod.SolvesLinftyConstrainedProblemClassWithin
      method R M ε T)
    (ht : T < n * (d+1)) :
    (M : ℝ) * R / ValueAdversary.budget d ≤ ε := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let m := method (linftyClosedBall R)
  obtain ⟨f, z, hc, hl, hp, hz, he, hb⟩ := m.asProtocol.box_instance (d := d) (T := T)
    hM hR (by simpa using ht)
  exact hb.trans (controlled_output_le method hmethod hc hl hp hz he)

namespace DeterministicValueOracleMethod

/-- A nonempty seed-indexed family of deterministic value-oracle methods is the model for
randomization with a guarantee for every seed. This does not impose or infer any distributional
success probability. -/
def SeededSolvesLinftyConstrainedProblemClassWithin
    {Ω : Type v} [Nonempty Ω]
    (method : Ω → Set E → DeterministicValueOracleMethod E)
    (R M : NNReal) (ε : ℝ) (T : ℕ) : Prop :=
  ∀ ω : Ω, SolvesLinftyConstrainedProblemClassWithin (method ω) R M ε T

@[simp] theorem seededSolvesLinftyConstrainedProblemClassWithin_iff
    {Ω : Type v} [Nonempty Ω]
    (method : Ω → Set E → DeterministicValueOracleMethod E)
    (R M : NNReal) (ε : ℝ) (T : ℕ) :
    SeededSolvesLinftyConstrainedProblemClassWithin method R M ε T ↔
      ∀ ω : Ω, SolvesLinftyConstrainedProblemClassWithin (method ω) R M ε T :=
  Iff.rfl

end DeterministicValueOracleMethod


/-- Two rigorous bounds from exact function values. The first holds on
the entire accuracy range with a logarithm to base seven. The second
retains the unit coefficient up to three calls per coordinate. -/
theorem deterministic_value_oracle_query_lower_bound_of_uniform_epsilon_guarantee
    (hn : 1 ≤ n) {R M : NNReal} {ε : ℝ} {T : ℕ}
    (method : Set E → DeterministicValueOracleMethod E)
    (hR : 0 < (R : ℝ)) (hM : 0 < (M : ℝ)) (hε : 0 < ε)
    (hmethod : DeterministicValueOracleMethod.SolvesLinftyConstrainedProblemClassWithin
      method R M ε T) :
    (n : ℝ) * Real.log (3 * M * R / (7 * ε)) / Real.log 7 ≤ T ∧
    (n : ℝ) * min 3 (Real.log ((M : ℝ) * R / (8 * ε))) ≤ T := by
  constructor
  · obtain ⟨d, hd, hp⟩ := deterministic_value_oracle_query_lower_bound_discrete
      ValueAdversary.stationary hn method hmethod
    rw [ValueAdversary.stationary_weight] at hp
    rw [div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 7))]
    apply ValueAdversary.log_bound hR hM hε hd
    simpa [ValueAdversary.stationary, div_eq_mul_inv] using hp
  · obtain ⟨d, hd, hp⟩ := deterministic_value_oracle_query_lower_bound_discrete
      ValueAdversary.shortPlan hn method hmethod
    exact ValueAdversary.short_bound hR hM hε hd hp

/-- The all-accuracy result also applies to each seed separately. -/
theorem value_oracle_query_bounds_of_uniform_epsilon_guarantee
    (hn : 1 ≤ n) {Ω : Type v} [Nonempty Ω]
    {R M : NNReal} {ε : ℝ} {T : ℕ}
    (method : Ω → Set E → DeterministicValueOracleMethod E)
    (hR : 0 < (R : ℝ)) (hM : 0 < (M : ℝ)) (hε : 0 < ε)
    (hmethod : DeterministicValueOracleMethod.SeededSolvesLinftyConstrainedProblemClassWithin
      method R M ε T) :
    (n : ℝ) * Real.log (3 * M * R / (7 * ε)) / Real.log 7 ≤ T ∧
    (n : ℝ) * min 3 (Real.log ((M : ℝ) * R / (8 * ε))) ≤ T := by
  let ω := Classical.choice ‹Nonempty Ω›
  exact deterministic_value_oracle_query_lower_bound_of_uniform_epsilon_guarantee
    hn (method ω) hR hM hε (hmethod ω)

/-- The two-slope construction, applied to the original ordered value transcript.
The guarantee need only hold for the chosen seed. -/
theorem value_oracle_query_bounds_asymmetric
    (hn : 1 ≤ n) {Ω : Type v} [Nonempty Ω]
    {R M : NNReal} {ε : ℝ} {T : ℕ}
    (method : Ω → Set E → DeterministicValueOracleMethod E)
    (hR : 0 < (R : ℝ)) (hM : 0 < (M : ℝ)) (hε : 0 < ε)
    (hmethod : DeterministicValueOracleMethod.SeededSolvesLinftyConstrainedProblemClassWithin
      method R M ε T) :
    (n : ℝ) * Real.log (5 * M * R / (6 * ε)) / Real.log 5 ≤ T ∧
    (n : ℝ) * min 4 (Real.log ((M : ℝ) * R / (8 * ε))) ≤ T := by
  let ω := Classical.choice ‹Nonempty Ω›
  have hlt : T < n * (T / n + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    have hmod := Nat.mod_lt T (show 0 < n from hn)
    have he := Nat.mod_add_div T n
    omega
  have hb := deterministic_value_oracle_query_budget hn (method ω) hR hM (hmethod ω) hlt
  have hd := Nat.mul_div_le T n
  exact ⟨ValueAdversary.budget_log hM hR hε hd hb,
    ValueAdversary.budget_first_four hM hR hε hd hb⟩

/-- A one-coordinate instance for any positive dimension. The first query
is answered on a fixed tail of an interval of length `R`. All later queries
are charged against the ten-frame strategy. -/
theorem deterministic_value_oracle_scalar_budget
    (hn : 1 ≤ n) {R M : NNReal} {ε : ℝ} {k : ℕ}
    (method : Set E → DeterministicValueOracleMethod E)
    (hR : 0 < (R : ℝ)) (hM : 0 < (M : ℝ))
    (hmethod : DeterministicValueOracleMethod.SolvesLinftyConstrainedProblemClassWithin
      method R M ε (k+1)) :
    (M : ℝ) * R / 12 * (46/125 : ℝ)^k ≤ ε := by
  let m := method (linftyClosedBall R)
  obtain ⟨f,z,hc,hl,hz,hb⟩ := m.asProtocol.scalar_instance ⟨0,hn⟩ hM hR k
  exact le_of_add_le_add_left (hb.trans (controlled_output_le_add method hmethod hc hl hz))

/-- In particular the unit coefficient on the natural logarithm holds
for every accuracy in one dimension. The denominator here is `9/2`. -/
theorem deterministic_value_oracle_scalar_log
    (hn : 1 ≤ n) {R M : NNReal} {ε : ℝ} {T : ℕ}
    (method : Set E → DeterministicValueOracleMethod E)
    (hR : 0 < (R : ℝ)) (hM : 0 < (M : ℝ)) (hε : 0 < ε)
    (hmethod : DeterministicValueOracleMethod.SolvesLinftyConstrainedProblemClassWithin
      method R M ε T) :
    Real.log (2*M*R/(9*ε)) ≤ T := by
  cases T with
  | zero =>
    have ht := deterministic_value_oracle_query_budget (d := 0) hn method hR hM hmethod
      (by simpa using (show 0 < n from hn))
    simp [ValueAdversary.budget] at ht
    rw [Nat.cast_zero]
    exact Real.log_nonpos (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  | succ k =>
    rw [Nat.cast_succ]
    exact ValueAdversary.Scalar.log_bound hR hM hε
      (deterministic_value_oracle_scalar_budget hn method hR hM hmethod)

/-- The full bound in Theorem 3.2.8 in dimension one, for every seed
of a method with the stated uniform guarantee, at every accuracy. -/
theorem value_oracle_query_lower_bound_one_dimension
    {Ω : Type v} [Nonempty Ω]
    {R M : NNReal} {ε : ℝ} {T : ℕ}
    (method : Ω → Set (EuclideanSpace ℝ (Fin 1)) →
      DeterministicValueOracleMethod (EuclideanSpace ℝ (Fin 1)))
    (hR : 0 < (R : ℝ)) (hM : 0 < (M : ℝ)) (hε : 0 < ε)
    (hmethod : DeterministicValueOracleMethod.SeededSolvesLinftyConstrainedProblemClassWithin
      method R M ε T) :
    Real.log ((M : ℝ)*R/(8*ε)) ≤ T := by
  have hb := deterministic_value_oracle_scalar_log le_rfl (method (Classical.choice ‹Nonempty Ω›))
    hR hM hε (hmethod _)
  refine (Real.log_le_log (by positivity) ?_).trans hb
  field_simp
  norm_num

/-- The printed constant of Theorem 3.2.8 (JSON 3.50) in the indicated
range. Additional all-accuracy results are given separately. -/
theorem value_oracle_query_lower_bound_of_uniform_epsilon_guarantee
    (hn : 1 ≤ n) {Ω : Type v} [Nonempty Ω]
    {R M : NNReal} {ε : ℝ} {T : ℕ}
    (method : Ω → Set E → DeterministicValueOracleMethod E)
    (hR : 0 < (R : ℝ)) (hM : 0 < (M : ℝ)) (hε : 0 < ε)
    (hmethod : DeterministicValueOracleMethod.SeededSolvesLinftyConstrainedProblemClassWithin
      method R M ε T)
    (hrange : Real.log ((M : ℝ) * R / (8 * ε)) ≤ 4 ∨ T < 4 * n) :
    (n : ℝ) * Real.log ((M : ℝ) * R / (8 * ε)) ≤ T := by
  have h := (value_oracle_query_bounds_asymmetric
    hn method hR hM hε hmethod).2
  by_cases hc : Real.log ((M : ℝ) * R / (8 * ε)) ≤ 4
  · rwa [min_eq_right hc] at h
  rw [min_eq_left (le_of_not_ge hc)] at h
  have ht : (T : ℝ) < 4 * n := by exact_mod_cast hrange.resolve_left hc
  linarith

private theorem oracle_accurate {R M : NNReal} {ε : ℝ} {T : ℕ}
    (method : Set E → DeterministicValueOracleMethod E)
    (hmethod : DeterministicValueOracleMethod.SolvesLinftyConstrainedProblemClassWithin
      method R M ε T) :
    ValueAdversary.Orthogonal.Accurate (method (linftyClosedBall R)).asProtocol R M ε T :=
  fun _ _ hf hl hz => controlled_output_le_add method hmethod hf hl hz

/-- A finite horizon estimate for any positive block size B, with d full
blocks and q remaining dimensions controlling the coordinate sizes. -/
theorem deterministic_value_oracle_orthogonal_budget
    {R M : NNReal} {ε : ℝ} {T B q d : ℕ}
    (method : Set E → DeterministicValueOracleMethod E)
    (hR : 0 < (R : ℝ)) (hM : 0 < (M : ℝ))
    (hmethod : DeterministicValueOracleMethod.SolvesLinftyConstrainedProblemClassWithin
      method R M ε T)
    (hq : 0 < q) (hc : d + B + q ≤ n) (hlo : d * B ≤ T) (hhi : T < (d+1)*B) :
    (M:ℝ)*R * Real.sqrt q ≤ ε * Real.sqrt n *
      (ValueAdversary.Orthogonal.Finite.size d * ValueAdversary.Orthogonal.Finite.width d) := by
  simpa using ValueAdversary.Orthogonal.Accurate.finite _ hR hM hq
    (by simpa using hc) hlo hhi (oracle_accurate method hmethod)

/-- A horizon-independent memory cost of twenty axes suffices for any
number d of completed blocks. -/
theorem deterministic_value_oracle_recovery_budget
    {R M : NNReal} {ε : ℝ} {T B q d : ℕ}
    (method : Set E → DeterministicValueOracleMethod E)
    (hR : 0 < (R : ℝ)) (hM : 0 < (M : ℝ))
    (hmethod : DeterministicValueOracleMethod.SolvesLinftyConstrainedProblemClassWithin
      method R M ε T)
    (hq : 0 < q) (hc : 20 + B + q ≤ n) (hlo : d * B ≤ T) (hhi : T < (d+1)*B) :
    (M:ℝ)*R * Real.sqrt q * 0.48 ≤ ε * Real.sqrt n * (25/7 * (1250/549:ℝ)^d) := by
  simpa using ValueAdversary.Orthogonal.Accurate.recovery _ hR hM hq
    (by simpa using hc) hlo hhi (oracle_accurate method hmethod)

/-- The seven-center price also applies when the dimension is too small
to recover the printed coefficient for all accuracies. -/
theorem deterministic_value_oracle_center_budget (hn : 7 < n)
    {R M : NNReal} {ε : ℝ} {T d : ℕ}
    (method : Set E → DeterministicValueOracleMethod E)
    (hR : 0 < (R : ℝ)) (hM : 0 < (M : ℝ)) (hε : 0 < ε)
    (hmethod : DeterministicValueOracleMethod.SolvesLinftyConstrainedProblemClassWithin
      method R M ε T)
    (ht : T < ValueAdversary.Orthogonal.capacity 7 n (d+1)) :
    (M:ℝ)*R ≤ ε * Real.sqrt n * ((9/4 * 1.4152) * (1600/729:ℝ)^d) := by
  simpa using ValueAdversary.Orthogonal.Accurate.center_price _ hR hM
    (by simpa using hn) hε (d := d) (by simpa using ht) (oracle_accurate method hmethod)

/-- The sharper estimate uses exact displacements at the end of the history. -/
theorem deterministic_value_oracle_center_budget_refined (hn : 7 < n)
    {R M : NNReal} {ε : ℝ} {T d : ℕ}
    (method : Set E → DeterministicValueOracleMethod E)
    (hR : 0 < (R : ℝ)) (hM : 0 < (M : ℝ)) (hε : 0 < ε)
    (hmethod : DeterministicValueOracleMethod.SolvesLinftyConstrainedProblemClassWithin
      method R M ε T)
    (hd : 6 ≤ d)
    (ht : T < ValueAdversary.Orthogonal.capacity 7 n (d+1)) :
    (M:ℝ)*R ≤ ε * Real.sqrt n * ((0.97 * 1.41606) * (10000000000/4561516521:ℝ)^d) := by
  simpa using ValueAdversary.Orthogonal.Accurate.center_price_refined _ hR hM
    (by simpa using hn) hε hd (by simpa using ht) (oracle_accurate method hmethod)

/-- Theorem 3.2.8 with the printed constants for all accuracies when
there are at least 33 coordinates. -/
theorem deterministic_value_oracle_large_dimension (hn : 33 ≤ n)
    {R M : NNReal} {ε : ℝ} {T : ℕ}
    (method : Set E → DeterministicValueOracleMethod E)
    (hR : 0 < (R : ℝ)) (hM : 0 < (M : ℝ)) (hε : 0 < ε)
    (hmethod : DeterministicValueOracleMethod.SolvesLinftyConstrainedProblemClassWithin
      method R M ε T) :
    (n : ℝ) * Real.log ((M : ℝ) * R / (8 * ε)) ≤ T := by
  simpa using ValueAdversary.Orthogonal.Accurate.from_thirty_three _ hR hM hε
    (oracle_accurate method hmethod) (by simpa using hn)

/-- Uniform over all seeds, without any limit on the target accuracy. -/
theorem value_oracle_query_lower_bound_large_dimension
    (hn : 33 ≤ n) {Ω : Type v} [Nonempty Ω]
    {R M : NNReal} {ε : ℝ} {T : ℕ}
    (method : Ω → Set E → DeterministicValueOracleMethod E)
    (hR : 0 < (R : ℝ)) (hM : 0 < (M : ℝ)) (hε : 0 < ε)
    (hmethod : DeterministicValueOracleMethod.SeededSolvesLinftyConstrainedProblemClassWithin
      method R M ε T) :
    (n : ℝ) * Real.log ((M : ℝ) * R / (8 * ε)) ≤ T :=
  deterministic_value_oracle_large_dimension hn (method (Classical.choice ‹Nonempty Ω›))
    hR hM hε (hmethod _)

/-- For any dimension, the original coefficient holds through a quadratic
number of exact queries. The inequality here also gives the cutoff itself
if a smaller error is prescribed. -/
theorem deterministic_value_oracle_quadratic
    {R M : NNReal} {ε : ℝ} {T : ℕ}
    (method : Set E → DeterministicValueOracleMethod E)
    (hR : 0 < (R : ℝ)) (hM : 0 < (M : ℝ)) (hε : 0 < ε)
    (hmethod : DeterministicValueOracleMethod.SolvesLinftyConstrainedProblemClassWithin
      method R M ε T) :
    (n : ℝ) * min (max 4 (0.42*(n:ℝ))) (Real.log ((M : ℝ) * R / (8 * ε))) ≤ T := by
  simpa using ValueAdversary.Orthogonal.Accurate.quadratic _ hR hM hε
    (oracle_accurate method hmethod)

/-- A common entry for all the ranges where the exact coefficient is proved.
The hypothesis limits only dimension, requested precision or query count. -/
theorem value_oracle_query_lower_bound_covered
    {Ω : Type v} [Nonempty Ω]
    {R M : NNReal} {ε : ℝ} {T : ℕ}
    (method : Ω → Set E → DeterministicValueOracleMethod E)
    (hR : 0 < (R : ℝ)) (hM : 0 < (M : ℝ)) (hε : 0 < ε)
    (hmethod : DeterministicValueOracleMethod.SeededSolvesLinftyConstrainedProblemClassWithin
      method R M ε T)
    (hrange : n = 1 ∨ 33 ≤ n ∨ Real.log ((M : ℝ) * R / (8 * ε)) ≤ max 4 (0.42*(n:ℝ)) ∨
      (T:ℝ) < n * max 4 (0.42*(n:ℝ))) :
    (n : ℝ) * Real.log ((M : ℝ) * R / (8 * ε)) ≤ T := by
  rcases hrange with hn|hn|hd
  · subst n
    simpa using value_oracle_query_lower_bound_one_dimension method hR hM hε hmethod
  · exact value_oracle_query_lower_bound_large_dimension hn method hR hM hε hmethod
  have h := deterministic_value_oracle_quadratic (method (Classical.choice ‹Nonempty Ω›))
    hR hM hε (hmethod _)
  by_cases hc : Real.log ((M : ℝ)*R/(8*ε)) ≤ max 4 (0.42*(n:ℝ))
  · rwa [min_eq_right hc] at h
  rw [min_eq_left (le_of_not_ge hc)] at h
  exact False.elim ((hd.resolve_left hc).not_ge h)


/-- Exact integer thresholds for n from 8 to 32, inclusively. -/
theorem center_limit_table :
    (List.range 25).map (fun i => ValueAdversary.Orthogonal.centerLimit (i+8)) =
      [35,42,52,60,68,82,91,108,118,138,149,172,197,224,253,284,
       334,388,465,548,700,908,1293,2164,6178] := by
  decide

/-- The original logarithm or the explicit integer floor, whichever is smaller. -/
theorem value_oracle_query_lower_bound_center_limit
    (hn : 7 < n) (hu : n ≤ 32)
    {Ω : Type v} [Nonempty Ω]
    {R M : NNReal} {ε : ℝ} {T : ℕ}
    (method : Ω → Set E → DeterministicValueOracleMethod E)
    (hR : 0 < (R : ℝ)) (hM : 0 < (M : ℝ)) (hε : 0 < ε)
    (hmethod : DeterministicValueOracleMethod.SeededSolvesLinftyConstrainedProblemClassWithin
      method R M ε T) :
    min (ValueAdversary.Orthogonal.centerLimit n : ℝ)
      ((n:ℝ) * Real.log ((M : ℝ) * R / (8 * ε))) ≤ T := by
  rcases le_or_gt (ValueAdversary.Orthogonal.centerLimit n) T with h|h
  · exact min_le_of_left_le (by exact_mod_cast h)
  apply min_le_of_right_le
  let ω := Classical.choice ‹Nonempty Ω›
  simpa using ValueAdversary.Orthogonal.Accurate.through_center_limit _ hR hM
    (by simpa using hn) (by simpa using hu) hε
    (oracle_accurate (method ω) (hmethod ω)) (by simpa using h)

/-- The precision condition includes equality. The query condition is strict. -/
theorem value_oracle_query_lower_bound_center_covered
    (hn : 7 < n) (hu : n ≤ 32) {Ω : Type v} [Nonempty Ω]
    {R M : NNReal} {ε : ℝ} {T : ℕ}
    (method : Ω → Set E → DeterministicValueOracleMethod E)
    (hR : 0 < (R : ℝ)) (hM : 0 < (M : ℝ)) (hε : 0 < ε)
    (hmethod : DeterministicValueOracleMethod.SeededSolvesLinftyConstrainedProblemClassWithin
      method R M ε T)
    (hrange : (n:ℝ) * Real.log ((M : ℝ) * R / (8 * ε)) ≤
      ValueAdversary.Orthogonal.centerLimit n ∨ T < ValueAdversary.Orthogonal.centerLimit n) :
    (n:ℝ) * Real.log ((M : ℝ) * R / (8 * ε)) ≤ T := by
  have ht := value_oracle_query_lower_bound_center_limit hn hu method hR hM hε hmethod
  rcases hrange with h|h
  · rwa [min_eq_right h] at ht
  exact (min_le_iff.mp ht).resolve_left
    (show (T:ℝ) < ValueAdversary.Orthogonal.centerLimit n by exact_mod_cast h).not_ge

/-- With four exact values per dimension, one coordinate can still
defer its orientation until the proposed output is known. -/
theorem deterministic_value_oracle_four_budget (hn : 0 < n)
    {R M : NNReal} {ε : ℝ}
    (method : Set E → DeterministicValueOracleMethod E)
    (hR : 0 < (R : ℝ)) (hM : 0 < (M : ℝ))
    (hmethod : DeterministicValueOracleMethod.SolvesLinftyConstrainedProblemClassWithin
      method R M ε (4*n)) : (M:ℝ)*R ≤ 425*ε := by
  exact ValueAdversary.Deferred.price_four (method (linftyClosedBall R)).asProtocol
    hR hM (by simpa using hn) (by simpa using oracle_accurate method hmethod)

/-- The uniform lower bound capped at 4n+1 works in every dimension. -/
theorem value_oracle_query_lower_bound_deferred
    {Ω : Type v} [Nonempty Ω]
    {R M : NNReal} {ε : ℝ} {T : ℕ}
    (method : Ω → Set E → DeterministicValueOracleMethod E)
    (hR : 0 < (R : ℝ)) (hM : 0 < (M : ℝ)) (hε : 0 < ε)
    (hmethod : DeterministicValueOracleMethod.SeededSolvesLinftyConstrainedProblemClassWithin
      method R M ε T) :
    min ((4*n+1:ℕ) : ℝ) ((n:ℝ) * Real.log ((M : ℝ) * R / (8 * ε))) ≤ T := by
  let ω := Classical.choice ‹Nonempty Ω›
  simpa using ValueAdversary.Deferred.four_limit _ hR hM hε
    (oracle_accurate (method ω) (hmethod ω))

/-- The range is unlimited in dimension one and from dimension 33.
Between these, the threshold can be checked either on precision or
on the number of queries. -/
def valueOracleThreshold (d : ℕ) : ℕ :=
  if d ≤ 7 then 4*d+1 else ValueAdversary.Orthogonal.centerLimit d

theorem value_oracle_threshold_table :
    (List.range 31).map (fun i => valueOracleThreshold (i+2)) =
      [9,13,17,21,25,29,35,42,52,60,68,82,91,108,118,138,149,172,197,224,
       253,284,334,388,465,548,700,908,1293,2164,6178] := by
  decide

theorem value_oracle_query_lower_bound_range
    {Ω : Type v} [Nonempty Ω]
    {R M : NNReal} {ε : ℝ} {T : ℕ}
    (method : Ω → Set E → DeterministicValueOracleMethod E)
    (hR : 0 < (R : ℝ)) (hM : 0 < (M : ℝ)) (hε : 0 < ε)
    (hmethod : DeterministicValueOracleMethod.SeededSolvesLinftyConstrainedProblemClassWithin
      method R M ε T)
    (hrange : n = 1 ∨ 33 ≤ n ∨
      (n:ℝ) * Real.log ((M : ℝ)*R/(8*ε)) ≤ valueOracleThreshold n ∨ T < valueOracleThreshold n) :
    (n:ℝ) * Real.log ((M : ℝ)*R/(8*ε)) ≤ T := by
  by_cases h : n = 1
  · subst n
    simpa using value_oracle_query_lower_bound_one_dimension method hR hM hε hmethod
  by_cases hu : 33 ≤ n
  · exact value_oracle_query_lower_bound_large_dimension hu method hR hM hε hmethod
  have he := (hrange.resolve_left h).resolve_left hu
  unfold valueOracleThreshold at he
  split at he
  · have ht := value_oracle_query_lower_bound_deferred method hR hM hε hmethod
    rcases he with h'|h'
    · rwa [min_eq_right h'] at ht
    exact (min_le_iff.mp ht).resolve_left (show (T:ℝ) < ↑(4*n+1:ℕ) by exact_mod_cast h').not_ge
  · exact value_oracle_query_lower_bound_center_covered (by omega) (by omega)
      method hR hM hε hmethod he

end
