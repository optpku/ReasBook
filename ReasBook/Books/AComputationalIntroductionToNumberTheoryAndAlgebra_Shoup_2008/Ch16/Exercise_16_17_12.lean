/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Exercise 16.17.12: nonzero prime ideals in a PID are maximal

Source: in a PID, all nonzero prime ideals are maximal. This is exactly mathlib's
`IsPrime.to_maximal_ideal`; the labeled entry below recalls the canonical statement.
-/

public section

-- Exercise 16.17.12: in a PID, all non-zero prime ideals are maximal (see Exercise 7.38).
#check @IsPrime.to_maximal_ideal

end
