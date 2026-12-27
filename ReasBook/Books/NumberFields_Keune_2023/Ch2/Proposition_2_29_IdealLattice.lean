/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch2.Definition_2_23
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

noncomputable section

public section

open scoped nonZeroDivisors

universe u

namespace IsDedekindDomain

namespace HeightOneSpectrum

variable {R : Type u} [CommRing R] [IsDedekindDomain R]

def idealSum (I J : (Ideal R)⁰)
    (h : ((I : Ideal R) ⊔ (J : Ideal R)) ∈ nonZeroDivisors (Ideal R)) : (Ideal R)⁰ :=
  ⟨(I : Ideal R) ⊔ (J : Ideal R), h⟩

def idealInf (I J : (Ideal R)⁰)
    (h : ((I : Ideal R) ⊓ (J : Ideal R)) ∈ nonZeroDivisors (Ideal R)) : (Ideal R)⁰ :=
  ⟨(I : Ideal R) ⊓ (J : Ideal R), h⟩

omit [IsDedekindDomain R] in
/-- The carrier of the bundled ideal sum is the ambient ideal sum:
`((idealSum I J h : Ideal R)) = (I : Ideal R) ⊔ (J : Ideal R)`. -/
theorem idealSum_coe (I J : (Ideal R)⁰)
    (h : ((I : Ideal R) ⊔ (J : Ideal R)) ∈ nonZeroDivisors (Ideal R)) :
    ((idealSum I J h : Ideal R)) = (I : Ideal R) ⊔ (J : Ideal R) := by
  rfl

omit [IsDedekindDomain R] in
/-- The carrier of the bundled ideal intersection is the ambient ideal intersection:
`((idealInf I J h : Ideal R)) = (I : Ideal R) ⊓ (J : Ideal R)`. -/
theorem idealInf_coe (I J : (Ideal R)⁰)
    (h : ((I : Ideal R) ⊓ (J : Ideal R)) ∈ nonZeroDivisors (Ideal R)) :
    ((idealInf I J h : Ideal R)) = (I : Ideal R) ⊓ (J : Ideal R) := by
  rfl

end HeightOneSpectrum

end IsDedekindDomain

end
