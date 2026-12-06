/-
Authors: Yankun Wang
-/

module

import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Field.IsField

/-!
# Remark 13.6.1

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 395.




This is expository orientation rather than a mathematical assertion; the objects it names are
the canonical Mathlib notions checked below.
-/

/- Remark 13.6.1 -/
#check (Matrix : Type → Type → Type → Type)
#check (@Matrix.instRing)
#check (@Matrix.mulVec)
#check (@Matrix.transpose)
#check (Field : Type → Type)
#check (fun (R : Type) [Semiring R] ↦ IsField R)
