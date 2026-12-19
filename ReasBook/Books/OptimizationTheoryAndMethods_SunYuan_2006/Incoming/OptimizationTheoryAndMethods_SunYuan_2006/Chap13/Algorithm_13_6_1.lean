/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter13.Algorithm_13_6_1

namespace PowellYuanTrustRegionMethod

variable {m n : ℕ}

/-- The candidate is passed on unconditionally at a live stage. The corrected penalty
agrees with it only when Step 3 accepts the candidate at the next live stage. -/
theorem sigma_succ_eq
    (method : @PowellYuanTrustRegionMethod m n) {k : ℕ} (hk : 1 ≤ k)
    (h_not_term : ¬ method.terminatedAt k)
    (h_next : ¬ method.terminatedAt (k + 1))
    (h_accept : method.step3AcceptsAt (k + 1)) :
    method.sigma (k + 1) = method.sigma k :=
  (method.sigma_eq_candidate_of_step3 (k + 1) (Nat.succ_pos _) h_next h_accept).trans
    (method.sigmaCandidate_succ_eq hk h_not_term)

end PowellYuanTrustRegionMethod
