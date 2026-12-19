/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Appendix.ExpBounds

/-!
# Exponential enclosures for Problems 2.15 and 2.16
-/

noncomputable section

namespace SunYuan.TestFunctions

namespace Entropy

open Real

theorem q0 : exp (-3.69605500853) ∈ Set.Icc 0.024821253210205 0.02482125321021 := by
  refine ExpBounds.bracket _ _ _ 0.943885078137786278 0.943885078137786292 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [ExpBounds.taylor]

theorem q1 : exp (-2.40611001706) ∈ Set.Icc 0.090165354958923 0.090165354958928 := by
  refine ExpBounds.bracket _ _ _ 0.963102466886301178 0.963102466886301192 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [ExpBounds.taylor]

theorem q2 : exp (-0.73817016773) ∈ Set.Icc 0.477987753204493 0.477987753204498 := by
  refine ExpBounds.bracket _ _ _ 0.988532351663817988 0.988532351663818002 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [ExpBounds.taylor]

theorem q3 : exp (-7.054920691637) ∈ Set.Icc 0.000863151189475 0.00086315118948 := by
  refine ExpBounds.bracket _ _ _ 0.895625308626044718 0.895625308626044732 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [ExpBounds.taylor]

theorem q4 : exp (-1.216841383274) ∈ Set.Icc 0.29616416015407 0.296164160154075 := by
  refine ExpBounds.bracket _ _ _ 0.981166463141593048 0.981166463141593062 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [ExpBounds.taylor]

theorem q5 : exp (-7.767975700167) ∈ Set.Icc 0.000423068818707 0.000423068818712 := by
  refine ExpBounds.bracket _ _ _ 0.885702095437143748 0.885702095437143762 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [ExpBounds.taylor]

theorem q6 : exp (-4.090980842307) ∈ Set.Icc 0.016722823059489 0.016722823059494 := by
  refine ExpBounds.bracket _ _ _ 0.938078564837369968 0.938078564837369982 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [ExpBounds.taylor]

theorem q7 : exp (-4.51406015067) ∈ Set.Icc 0.010953895301625 0.01095389530163 := by
  refine ExpBounds.bracket _ _ _ 0.931897741390542938 0.931897741390542952 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [ExpBounds.taylor]

theorem q8 : exp (-3.78212030134) ∈ Set.Icc 0.022774351707374 0.022774351707379 := by
  refine ExpBounds.bracket _ _ _ 0.942616622694031888 0.942616622694031902 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [ExpBounds.taylor]

theorem q9 : exp (-2.8281151592) ∈ Set.Icc 0.059124188394922 0.059124188394927 := by
  refine ExpBounds.bracket _ _ _ 0.956772823843736348 0.956772823843736362 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [ExpBounds.taylor]

theorem u0 : exp (-3.201212) ∈ Set.Icc 0.040712830113748 0.040712830113753 := by
  refine ExpBounds.bracket _ _ _ 0.951211410764055628 0.951211410764055642 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [ExpBounds.taylor]

theorem u1 : exp (-1.91206) ∈ Set.Icc 0.1477756549804 0.147775654980405 := by
  refine ExpBounds.bracket _ _ _ 0.970565936916130998 0.970565936916131012 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [ExpBounds.taylor]

theorem u2 : exp (-0.2444413) ∈ Set.Icc 0.783141957449059 0.783141957449064 := by
  refine ExpBounds.bracket _ _ _ 0.996187889300553158 0.996187889300553172 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [ExpBounds.taylor]

theorem u3 : exp (-7.267738) ∈ Set.Icc 0.000697688381309 0.000697688381314 := by
  refine ExpBounds.bracket _ _ _ 0.892652058429320218 0.892652058429320232 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [ExpBounds.taylor]

theorem u4 : exp (-2.335582) ∈ Set.Icc 0.096754155218464 0.096754155218469 := by
  refine ExpBounds.bracket _ _ _ 0.964164391074438948 0.964164391074438962 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [ExpBounds.taylor]

theorem u5 : exp (-2.3) ∈ Set.Icc 0.100258843722801 0.100258843722806 := by
  refine ExpBounds.bracket _ _ _ 0.964700585385568048 0.964700585385568062 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [ExpBounds.taylor]

theorem u6 : exp 2.302585092993 ∈ Set.Icc 9.999999999989523 9.999999999989573 := by
  refine ExpBounds.bracket _ _ _ 1.036632928437681048 1.036632928437681062 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [ExpBounds.taylor]

theorem u7 : exp 2.302585092995 ∈ Set.Icc 10.000000000009523 10.000000000009573 := by
  refine ExpBounds.bracket _ _ _ 1.036632928437713448 1.036632928437713462 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [ExpBounds.taylor]

end Entropy

end SunYuan.TestFunctions
