/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yin Liu
-/

import ReasLib.Optimization.BFGS.ScalarTest
import ReasLib.Optimization.BFGS.Projection

/- Lemma 3. Only the norm consequence of the gradient recurrence is needed. -/
#check BFGS.Projection.step_norm
#check BFGS.ScalarData.bounds
#check BFGS.ScalarData.ratio_zero
#check BFGS.ScalarData.two_step
#check BFGS.ScalarData.failure
