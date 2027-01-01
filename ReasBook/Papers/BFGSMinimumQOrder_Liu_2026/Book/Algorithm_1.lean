/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yin Liu
-/

import ReasLib.Optimization.BFGS.Realization

/- Algorithm 1 on infinite runs. The zero-gradient stopping case is excluded in Run. -/
#check BFGS.identity_eq_one
#check BFGS.isTrajectory_iff
#check BFGS.searchDirection_spec
#check LineSearch.isExact_iff
#check BFGS.update_posDef
#check BFGS.update_secant
