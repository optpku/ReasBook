/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

@[expose] public section

open scoped NumberTheorySymbols

namespace jacobiSym

def jacobiSymInt (a b : ℤ) : ℤ := J(a | b.natAbs)

end jacobiSym
