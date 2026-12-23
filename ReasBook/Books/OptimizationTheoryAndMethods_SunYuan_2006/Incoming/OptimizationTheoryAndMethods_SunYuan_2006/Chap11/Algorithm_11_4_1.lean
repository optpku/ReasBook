/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Optimization.EqualityConstrained.ProjectedGradient

-- Semantic recall: `lean_leansearch` surfaced only generic orthogonal-projection and
-- decomposition APIs, not a canonical projected-gradient owner with the textbook QR and
-- correction-loop data. Following nearby Chapter 11 algorithm files, this item is formalized as
-- explicit stagewise Euclidean, matrix, reduced-gradient, and backtracking data.

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap11/Algorithm_11_4_1.lean
a projected gradient method on `ℝ^ambientDim` with constraint
map `C : ℝ^ambientDim → ℝ^constraintDim` records a feasible initial point `x₁ ∈ X`, tolerances
`ε ≥ 0` and `ε̄ > 0`, a positive integer bound `N` for the Step-4 correction loop, and for
each active stage `k ≥ 1` concrete QR data `Y_k`, `Z_k`, `R_k`, reduced gradient `ḡ_k`,
search direction `d_k`, initial trial step `α_k^(0)`, dyadic backtracking count, accepted
step size `α_k`, accepted correction count, and accepted trial point `y_k`. The feasible set is
the zero set of `constraint`, the QR data satisfy `∇ C(x_k)ᵀ = Y_k R_k`, `R_k` is upper
triangular, and `[Y_k  Z_k]`
forms an orthogonal block decomposition via orthonormality, cross-orthogonality, and the
identity decomposition `Y_k Y_kᵀ + Z_k Z_kᵀ = 1`; active stages carry explicit
`DifferentiableAt` hypotheses for `objective` and `constraint` at `x_k`; Step 2 computes
`ḡ_k = Z_kᵀ ∇ f(x_k)` and, on continuing stages, `d_k = -Z_k ḡ_k`; the active stages satisfy
`active (k + 1) ↔ active k ∧ ε < ‖ḡ_k‖`; Step 4 uses the explicit nonsingularity of `R_k`
for the correction map, and accepts `y_k` after a positive number of explicit correction
steps bounded by `N`, with failure of all earlier correction iterates;
and every earlier dyadic backtracking exponent fails to yield any accepted Step-4 outcome,
with `x_(k + 1) = y_k`.
-/
#check (_root_.EqualityConstrained.ProjectedGradient.Run : ℕ → ℕ → ℕ → Type)
