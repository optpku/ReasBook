/-
Authors: 王彦焜
-/

module
public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
@[expose] public section
namespace ANTLocal.Ch16
theorem sqrtNegFive_not_UFD : ¬ UniqueFactorizationMonoid (Zsqrtd (-5)) := by sorry
end ANTLocal.Ch16
