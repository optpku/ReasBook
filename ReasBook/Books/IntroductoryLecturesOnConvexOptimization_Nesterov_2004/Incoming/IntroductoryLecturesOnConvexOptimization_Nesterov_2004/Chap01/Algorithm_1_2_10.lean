/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_2_13
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_2_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_2_2
import ReasLib.Optimization.Algorithms.OracleIteration

universe u v

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Algorithm_1_2_10.lean
Algorithm 1.2.10 organizes the general iterative scheme around the accumulated informational set
`𝓘_k` of oracle samples from Definition 1.2.13. This set determines the current query point,
the stopping decision, and the output. The state before any call is `𝓘_{-1} = ∅`, so the
initial point is `query ∅ = x₀`. -/
#check (_root_.GeneralIterativeScheme : Type u → Type v → Type (max u v))

#check (_root_.GeneralIterativeScheme.mk :
  ∀ {Query : Type u} {Answer : Type v},
    (Query → Answer) → (Set (Query × Answer) → Query) →
    Set (Set (Query × Answer)) → (Set (Query × Answer) → Query) →
    GeneralIterativeScheme Query Answer)

#check (_root_.GeneralIterativeScheme.oracle :
  ∀ {Query : Type u} {Answer : Type v}, GeneralIterativeScheme Query Answer → Query → Answer)

#check (_root_.GeneralIterativeScheme.query :
  ∀ {Query : Type u} {Answer : Type v},
    GeneralIterativeScheme Query Answer → Set (Query × Answer) → Query)

#check (_root_.GeneralIterativeScheme.shouldStop :
  ∀ {Query : Type u} {Answer : Type v},
    GeneralIterativeScheme Query Answer → Set (Set (Query × Answer)))

#check (_root_.GeneralIterativeScheme.output :
  ∀ {Query : Type u} {Answer : Type v},
    GeneralIterativeScheme Query Answer → Set (Query × Answer) → Query)

#check (_root_.GeneralIterativeScheme.informationState :
  ∀ {Query : Type u} {Answer : Type v},
    GeneralIterativeScheme Query Answer → ℕ → Set (Query × Answer))

#check (_root_.GeneralIterativeScheme.instCoeFun :
  ∀ {Query : Type u} {Answer : Type v},
    CoeFun (GeneralIterativeScheme Query Answer) (fun _ ↦ ℕ → Set (Query × Answer)))

#check (_root_.GeneralIterativeScheme.currentPoint :
  ∀ {Query : Type u} {Answer : Type v}, GeneralIterativeScheme Query Answer → ℕ → Query)

#check (_root_.GeneralIterativeScheme.currentAnswer :
  ∀ {Query : Type u} {Answer : Type v}, GeneralIterativeScheme Query Answer → ℕ → Answer)

#check (_root_.GeneralIterativeScheme.currentSample :
  ∀ {Query : Type u} {Answer : Type v}, GeneralIterativeScheme Query Answer → ℕ → Query × Answer)

#check (_root_.GeneralIterativeScheme.informationState_zero :
  ∀ {Query : Type u} {Answer : Type v} (scheme : GeneralIterativeScheme Query Answer), scheme 0 = ∅)

#check (_root_.GeneralIterativeScheme.informationState_succ :
  ∀ {Query : Type u} {Answer : Type v} (scheme : GeneralIterativeScheme Query Answer) (k : ℕ),
    scheme (k + 1) = insert (scheme.currentSample k) (scheme k))

#check (_root_.GeneralIterativeScheme.HaltsAt :
  ∀ {Query : Type u} {Answer : Type v}, GeneralIterativeScheme Query Answer → ℕ → Prop)

#check (_root_.GeneralIterativeScheme.outputAt :
  ∀ {Query : Type u} {Answer : Type v}, GeneralIterativeScheme Query Answer → ℕ → Query)
