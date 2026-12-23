/-
Authors: Zichen Wang, Wanli Ma, Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib
import ReasLib.Analysis.Real.FiniteSum
import ReasLib.Analysis.MetricSpace.Sequence
import ReasLib.Analysis.MetricSpace.Axioms
import ReasLib.Analysis.Normed.Lp.PiLp
import ReasLib.Analysis.MetricSpace.Discrete
import ReasLib.Analysis.Real.UnitInterval

/- Preserved source documentation.
/-- Theorem 1.1: summing `(-a i) * b i` gives the negative of the sum of `a i * b i`. -/
/-- Theorem 1.1: negation does not change the sum of squares. -/
/-- Theorem 1.1: the upper bound for the Cauchy--Schwarz sum. -/
/-- Theorem 1.1: the lower bound for the Cauchy--Schwarz sum. -/
/-- Theorem 1.1: absolute-value form of the finite Cauchy--Schwarz inequality. -/
/-- Theorem 1.1 (Cauchy--Schwarz inequality): let `n ≥ 1` and `a b : Fin n → ℝ`. Then
`|∑ i, a i * b i| ≤ (∑ i, (a i)^2)^{1/2} * (∑ i, (b i)^2)^{1/2}`. -/
/-- Helper for Theorem 1.2: expand the sum of squares of `a i + b i`. -/
/-- Helper for Theorem 1.2: squared form of the triangle inequality. -/
/-- Theorem 1.2 (Triangle inequality in `ℝ^n` for the Euclidean norm): let `n ≥ 1` and
`a b : Fin n → ℝ`. Then
`(∑ i, (a i + b i)^2)^{1/2} ≤ (∑ i, (a i)^2)^{1/2} + (∑ i, (b i)^2)^{1/2}`. -/
/-- Definition 1.1 (Convergence of a real sequence from index `m`). -/
/-- Definition 1.2: the distance function on `ℝ`. -/
/-- Lemma 1.1: a real sequence starting at `m` converges to `x` iff
`lim_{n→∞} d(x_n,x)=0`, where `d(a,b)=|a-b|` is the usual metric on `ℝ`. -/
/-- Definition 1.3 (Metric space): a metric satisfies the usual axioms. -/
/-- If `d x x = 0` and `d x y = 0 → x = y`, then `d x y = 0 ↔ x = y`. -/
/-- From `d x y = 0 ↔ x = y` we get `d x x = 0`. -/
/-- From `d x y = 0 ↔ x = y` we get `d x y = 0 → x = y`. -/
/-- Proposition 1.1: the standard zero-distance formulations are equivalent. -/
/-- The distance of a metric space satisfies `TaoMetricAxioms`. -/
/-- The real distance satisfies `TaoMetricAxioms`. -/
/-- A metric satisfies `d x x = 0`. -/
/-- The real distance equals the absolute value of the difference. -/
/-- The absolute value of a difference equals the real distance. -/
/-- Definition 1.4 (Standard metric on `ℝ`). -/
/-- The standard metric agrees with `realDist` on `ℝ`. -/
/-- The standard metric on `ℝ` satisfies `TaoMetricAxioms`. -/
/-- Definition 1.5: for a metric space `(X, d)` and `Y ⊆ X`, the induced metric on `Y` is the restriction `d|_{Y×Y}` given by `d|_{Y×Y}(y1, y2) = d(y1, y2)`; the subspace induced by `Y` is the metric space `(Y, d|_{Y×Y})`. -/
/-- The metric space structure on a subset induced by the ambient metric. -/
/-- Definition 1.6: for `n ≥ 1`, the Euclidean (ℓ^2) metric on `ℝ^n` is `d_{ℓ^2}(x,y) = √(∑ i, (x i - y i)^2)`; the metric space `(ℝ^n, d_{ℓ^2})` is called Euclidean space of dimension `n`. -/
/-- Definition 1.7: for `n ≥ 1`, the taxicab (ℓ^1) metric on `ℝ^n` is
`d_{ℓ^1}(x,y) = ∑ i, |x i - y i|`, where `x = (x_1, ..., x_n)` and
`y = (y_1, ..., y_n)`. -/
/-- The ℓ^2 distance on `ℝ^n` given by `sqrt (∑ i, |x i - y i|^2)`. -/
/-- Proposition 1.2: the sum of squares of `|x i - y i|` is bounded by the square of the sum. -/
/-- Proposition 1.2: the ℓ² distance is bounded above by the ℓ¹ distance. -/
/-- Proposition 1.2: the ℓ¹ distance is bounded by `√n` times the ℓ² distance. -/
/-- Proposition 1.2: Let `n ≥ 1` and `x,y ∈ ℝ^n`. Define
`d_{ℓ^1}(x,y) = ∑ i, |x i - y i|` and
`d_{ℓ^2}(x,y) = (∑ i, |x i - y i|^2)^{1/2}`. Then
`d_{ℓ^2}(x,y) ≤ d_{ℓ^1}(x,y) ≤ √n * d_{ℓ^2}(x,y)`. -/
/-- Definition 1.8: for `n ≥ 1`, the sup norm (ℓ^∞) metric on `ℝ^n` is
`d_{ℓ^∞}(x,y) = sup { |x i - y i| : 1 ≤ i ≤ n }`, where `x = (x_1, ..., x_n)` and
`y = (y_1, ..., y_n)`. -/
/-- Proposition 1.3: the range of coordinate differences is nonempty when `n ≥ 1`. -/
/-- Proposition 1.3: the range of coordinate differences is bounded above. -/
/-- Proposition 1.3: each coordinate difference is bounded by the sup norm metric. -/
/-- Proposition 1.3: the sup norm metric is nonnegative. -/
/-- Proposition 1.3: each coordinate difference is bounded by the ℓ² distance. -/
/-- Proposition 1.3: the ℓ² distance is bounded by `√n` times the sup norm metric. -/
/-- Proposition 1.3: Let `n ≥ 1`. For all `x,y ∈ ℝ^n`, the metrics
`d_{ℓ^∞}` and `d_{ℓ^2}` satisfy `(1/√n) d_{ℓ^2}(x,y) ≤ d_{ℓ^∞}(x,y) ≤ d_{ℓ^2}(x,y)`.
Equivalently, for all `v ∈ ℝ^n`, `(1/√n) ‖v‖_2 ≤ ‖v‖_∞ ≤ ‖v‖_2`. -/
/-- Definition 1.9 (Convergence of sequences in metric spaces): a sequence
`(x^{(n)})_{n=m}^∞` in a metric space converges to `x` if for every `ε > 0`
there exists an integer `N ≥ m` such that `dist (x n) x ≤ ε` for all `n ≥ N`
(equivalently, `dist (x n) x → 0` as `n → ∞`). -/
/-- Proposition 1.4: if a sequence in a metric space converges to `x0` from index `m`,
then any tail starting at `m' ≥ m` also converges to `x0`. -/
/-- Convergence from index `m` with respect to a specified distance function. -/
/-- Proposition 1.5: transfer convergence when one distance is pointwise bounded by another. -/
/-- Proposition 1.5: transfer convergence under a pointwise bound by a positive multiple. -/
/-- Proposition 1.5: a uniform index for finitely many coordinate bounds. -/
/-- Proposition 1.5 (Equivalence of `ℓ^1`, `ℓ^2`, `ℓ^∞` convergence in `ℝ^n`):
let `n ∈ ℕ`, let `(x^{(k)})_{k=m}^∞` be a sequence in `ℝ^n` with
`x^{(k)} = (x_1^{(k)}, ..., x_n^{(k)})`, and let `x = (x_1, ..., x_n)`.
Then the following are equivalent: (a) `x^{(k)} → x` with respect to `d_{ℓ^2}`,
(b) `x^{(k)} → x` with respect to `d_{ℓ^1}`, (c) `x^{(k)} → x` with respect to
`d_{ℓ^∞}`, and (d) for every `1 ≤ j ≤ n`, the real sequence `(x_j^{(k)})_{k=m}^∞`
converges to `x_j`. -/
/-- The discrete metric on a type: `d(a,b)=0` if `a=b` and `d(a,b)=1` otherwise. -/
/-- Proposition 1.6: in the discrete metric, the bound `≤ 1/2` forces equality. -/
/-- Proposition 1.6: convergence in the discrete metric implies eventual equality. -/
/-- Proposition 1.6: eventual equality implies convergence in the discrete metric. -/
/-- Proposition 1.6 (Convergence in the discrete metric): a sequence converges to `x0` with
respect to the discrete metric iff it is eventually constantly equal to `x0`. -/
/-- Proposition 1.7 (Uniqueness of limits): if a sequence converges to `x0` and also to `x1`
with respect to a metric `d`, then `x0 = x1`. -/
/-- Proposition 1.8: Let `(X, d)` be a metric space and let `f : X → X` be a
bijection. Define `d'(x,y) = d (f x) (f y)`. Then `d'` is a metric on `X`. -/
/-- Proposition 1.9 (prop:1.9): `0` and `1` lie in the closed unit interval. -/
/-- Proposition 1.9 (prop:1.9): the map on the closed unit interval that sends
`0` to `1`, `1` to `0`, and fixes every `x ∈ (0,1)`. -/
/-- Proposition 1.9 (prop:1.9): the metric `d'(x,y)=|f(x)-f(y)|` on the closed
unit interval induced by `swapEndpointsOnUnitInterval`. -/
/-- Proposition 1.9 (prop:1.9): `1/n` lies in `[0,1]` for positive `n`. -/
-/

section Chap01
section Section01

/- Analysis2_Tao_2022:Chap01/section01_part1.lean: Theorem 1.1 -/
lemma sum_neg_mul_eq_neg_sum_mul (n : ℕ) (a b : Fin n → ℝ) :
    Finset.univ.sum (fun i : Fin n => (-a i) * b i) =
      - Finset.univ.sum (fun i : Fin n => a i * b i) := by
  simp [neg_mul]

/- Analysis2_Tao_2022:Chap01/section01_part1.lean: Theorem 1.1 -/
lemma sum_neg_sq_eq_sum_sq (n : ℕ) (a : Fin n → ℝ) :
    Finset.univ.sum (fun i : Fin n => (-a i) ^ (2 : ℕ)) =
      Finset.univ.sum (fun i : Fin n => (a i) ^ (2 : ℕ)) := by
  simp

/- Analysis2_Tao_2022:Chap01/section01_part1.lean: Theorem 1.1 -/
#check _root_.Real.sum_mul_le_sqrt_mul_sqrt
/- Analysis2_Tao_2022:Chap01/section01_part1.lean: Theorem 1.1 -/
#check _root_.Real.neg_sqrt_mul_sqrt_le_sum_mul
/- Analysis2_Tao_2022:Chap01/section01_part1.lean: Theorem 1.1 -/
#check _root_.Real.abs_sum_mul_le_sqrt_mul_sqrt

/-- Theorem 1.1 (Cauchy--Schwarz inequality): let `n ≥ 1` and `a b : Fin n → ℝ`. Then
`|∑ i, a i * b i| ≤ (∑ i, (a i)^2)^{1/2} * (∑ i, (b i)^2)^{1/2}`. -/
theorem cauchySchwarz_fin_sum_real (n : ℕ) (hn : 1 ≤ n) (a b : Fin n → ℝ) :
    |Finset.univ.sum (fun i : Fin n => a i * b i)| ≤
      Real.sqrt (Finset.univ.sum (fun i : Fin n => (a i) ^ (2 : ℕ))) *
        Real.sqrt (Finset.univ.sum (fun i : Fin n => (b i) ^ (2 : ℕ))) := by
  simpa using (Real.abs_sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n)) a b)

/- Analysis2_Tao_2022:Chap01/section01_part1.lean: Theorem 1.2 -/
#check _root_.Real.sum_add_sq
/- Analysis2_Tao_2022:Chap01/section01_part1.lean: Theorem 1.2 -/
#check _root_.Real.sum_add_sq_le_rhs_sq

/-- Theorem 1.2 (Triangle inequality in `ℝ^n` for the Euclidean norm): let `n ≥ 1` and
`a b : Fin n → ℝ`. Then
`(∑ i, (a i + b i)^2)^{1/2} ≤ (∑ i, (a i)^2)^{1/2} + (∑ i, (b i)^2)^{1/2}`. -/
theorem triangle_inequality_euclidean_norm_fin (n : ℕ) (hn : 1 ≤ n) (a b : Fin n → ℝ) :
    Real.sqrt (Finset.univ.sum (fun i : Fin n => (a i + b i) ^ (2 : ℕ))) ≤
      Real.sqrt (Finset.univ.sum (fun i : Fin n => (a i) ^ (2 : ℕ))) +
        Real.sqrt (Finset.univ.sum (fun i : Fin n => (b i) ^ (2 : ℕ))) := by
  simpa using (Real.sqrt_sum_add_sq_le (Finset.univ : Finset (Fin n)) a b)

/- Analysis2_Tao_2022:Chap01/section01_part1.lean: Definition 1.1 -/
#check _root_.RealSeqConvergesFrom
/- Analysis2_Tao_2022:Chap01/section01_part1.lean: Lemma 1.1 -/
#check _root_.RealSeqConvergesFrom.dist_iff
/- Analysis2_Tao_2022:Chap01/section01_part1.lean: Definition 1.3 -/
#check _root_.MetricAxioms
/- Analysis2_Tao_2022:Chap01/section01_part1.lean: Proposition 1.1 -/
#check _root_.MetricAxioms.zero_iff
/- Analysis2_Tao_2022:Chap01/section01_part1.lean: Definition 1.3 -/
#check _root_.MetricAxioms.dist
/- Analysis2_Tao_2022:Chap01/section01_part1.lean: Definition 1.3 -/
#check _root_.MetricAxioms.self
/- Analysis2_Tao_2022:Chap01/section01_part1.lean: Definition 1.2 -/
#check _root_.Real.dist_eq
/- Analysis2_Tao_2022:Chap01/section01_part1.lean: Definition 1.5 -/
#check _root_.MetricSpace.induced
/- Analysis2_Tao_2022:Chap01/section01_part1.lean: Definition 1.6 -/
#check _root_.EuclideanSpace
/- Analysis2_Tao_2022:Chap01/section01_part1.lean: Definition 1.6 -/
#check dist

/- Analysis2_Tao_2022:Chap01/section01_part1.lean: Proposition 1.2 -/
#check _root_.taxicabMetric
/- Analysis2_Tao_2022:Chap01/section01_part1.lean: Proposition 1.2 -/
#check _root_.l2Distance
/- Analysis2_Tao_2022:Chap01/section01_part1.lean: Proposition 1.2 -/
#check _root_.Finset.sum_sq_le_sq_sum_of_nonneg
/- Analysis2_Tao_2022:Chap01/section01_part1.lean: Proposition 1.2 -/
#check _root_.l2Distance_le_taxicabMetric
/- Analysis2_Tao_2022:Chap01/section01_part1.lean: Proposition 1.2 -/
#check _root_.taxicabMetric_le_sqrt_n_mul_l2Distance
/- Analysis2_Tao_2022:Chap01/section01_part1.lean: Proposition 1.2 -/
#check _root_.l2Distance_le_l1Distance_le_sqrt_n_l2Distance
/- Analysis2_Tao_2022:Chap01/section01_part1.lean: Proposition 1.3 -/
#check _root_.supNormMetric
/- Analysis2_Tao_2022:Chap01/section01_part1.lean: Proposition 1.3 -/
#check _root_.abs_sub_le_supNormMetric
/- Analysis2_Tao_2022:Chap01/section01_part1.lean: Proposition 1.3 -/
#check _root_.supNormMetric_nonneg
/- Analysis2_Tao_2022:Chap01/section01_part1.lean: Proposition 1.3 -/
#check _root_.abs_sub_le_l2Distance
/- Analysis2_Tao_2022:Chap01/section01_part1.lean: Proposition 1.3 -/
#check _root_.l2Distance_le_sqrt_n_mul_supNormMetric
/- Analysis2_Tao_2022:Chap01/section01_part1.lean: Proposition 1.3 -/
#check _root_.one_div_sqrt_n_l2Distance_le_supNormMetric_le_l2Distance
/- Analysis2_Tao_2022:Chap01/section01_part1.lean: Proposition 1.5 -/
#check _root_.SeqConvergesFromWith
/- Analysis2_Tao_2022:Chap01/section01_part1.lean: Proposition 1.5 -/
#check _root_.seqConvergesFromWith_of_le
/- Analysis2_Tao_2022:Chap01/section01_part1.lean: Proposition 1.5 -/
#check _root_.seqConvergesFromWith_of_le_mul
/- Analysis2_Tao_2022:Chap01/section01_part1.lean: Proposition 1.5 -/
/-- Proposition 1.5: a uniform index for finitely many coordinate bounds. -/
lemma exists_uniform_index_forall_fin (n : ℕ) (m : ℕ) {P : Fin n → ℕ → Prop}
    (h : ∀ j : Fin n, ∃ Nj ≥ m, ∀ k ≥ Nj, P j k) :
    ∃ N ≥ m, ∀ k ≥ N, ∀ j : Fin n, P j k := by
  classical
  cases n with
  | zero =>
      refine ⟨m, le_rfl, ?_⟩
      intro k hk j
      exact (Fin.elim0 j)
  | succ n' =>
      let Nfun : Fin (Nat.succ n') → ℕ := fun j => Classical.choose (h j)
      have hNfun_m : ∀ j, m ≤ Nfun j := by
        intro j
        exact (Classical.choose_spec (h j)).1
      have hNfun_prop : ∀ j, ∀ k ≥ Nfun j, P j k := by
        intro j
        exact (Classical.choose_spec (h j)).2
      let N : ℕ := (Finset.univ : Finset (Fin (Nat.succ n'))).sup Nfun
      have hN_le : ∀ j, Nfun j ≤ N := by
        intro j
        have hj : j ∈ (Finset.univ : Finset (Fin (Nat.succ n'))) := Finset.mem_univ j
        exact
          Finset.le_sup (s := (Finset.univ : Finset (Fin (Nat.succ n')))) (f := Nfun) hj
      have hNm : m ≤ N := by
        have j0 : Fin (Nat.succ n') := ⟨0, Nat.succ_pos n'⟩
        exact le_trans (hNfun_m j0) (hN_le j0)
      refine ⟨N, hNm, ?_⟩
      intro k hk j
      have hk' : Nfun j ≤ k := le_trans (hN_le j) hk
      exact hNfun_prop j k hk'

/- Analysis2_Tao_2022:Chap01/section01_part1.lean: Proposition 1.5 -/
#check _root_.equiv_l1_l2_linf_convergence_Rn
/- Analysis2_Tao_2022:Chap01/section01_part1.lean: Definition 1.9 -/
#check _root_.MetricSeqConvergesFrom
/- Analysis2_Tao_2022:Chap01/section01_part1.lean: Proposition 1.4 -/
#check _root_.MetricSeqConvergesFrom.tail
/- Analysis2_Tao_2022:Chap01/section01_part1.lean: Proposition 1.6 -/
#check _root_.discreteMetric
/- Analysis2_Tao_2022:Chap01/section01_part1.lean: Proposition 1.6 -/
#check _root_.discreteMetric_le_one_half_iff_eq
/- Analysis2_Tao_2022:Chap01/section01_part1.lean: Proposition 1.6 -/
#check _root_.discreteMetric_converges_iff_eventually_eq
/- Analysis2_Tao_2022:Chap01/section01_part1.lean: Proposition 1.7 -/
#check _root_.SeqConvergesFromWith.unique
/- Analysis2_Tao_2022:Chap01/section01_part1.lean: Proposition 1.8 -/
#check _root_.MetricAxioms.comap
/- Analysis2_Tao_2022:Chap01/section01_part1.lean: Proposition 1.9 -/
#check _root_.zero_mem_Icc_zero_one_and_one_mem_Icc_zero_one
/- Analysis2_Tao_2022:Chap01/section01_part1.lean: Proposition 1.9 -/
#check _root_.swapEndpointsOnUnitInterval
/- Analysis2_Tao_2022:Chap01/section01_part1.lean: Proposition 1.9 -/
#check _root_.swapEndpointsMetric
/- Analysis2_Tao_2022:Chap01/section01_part1.lean: Proposition 1.9 -/
#check _root_.one_div_mem_Icc_zero_one_of_nat_pos

end Section01
end Chap01
