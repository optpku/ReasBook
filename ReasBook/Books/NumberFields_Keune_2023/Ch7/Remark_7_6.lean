/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch6.Exercise_6_67_Localization
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Localization.Integral

@[expose] public section

namespace NumberFieldText.Ch7
open scoped nonZeroDivisors

def avoidMaximals {R : Type*} [CommRing R] (P : Set {p : Ideal R // p.IsMaximal}) :
    Submonoid R :=
  nonZeroDivisors R ⊓ ⨅ p : P, letI : p.1.1.IsPrime := p.1.2.isPrime; p.1.1.primeCompl

def aboveMaximals {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (P : Set {p : Ideal R // p.IsMaximal}) : Set {q : Ideal S // q.IsMaximal} :=
  {q | ∃ p : {p : Ideal R // p.IsMaximal}, p ∈ P ∧ q.1.LiesOver p.1}

noncomputable def localizedImage (R : Type*) {A L : Type*}
    [CommRing R] [CommRing A] [Field L] [Algebra R L] [Algebra A L]
    (M : Submonoid A) : Subalgebra R L :=
  Algebra.adjoin R ((algebraMap A L).range ∪ Set.range (fun m : M => (algebraMap A L m)⁻¹))

open IsDedekindDomain

def aboveHeightOne {R S : Type*} [CommRing R] [IsDedekindDomain R]
    [CommRing S] [IsDedekindDomain S] [Algebra R S]
    (P : Set (HeightOneSpectrum R)) : Set (HeightOneSpectrum S) :=
  {q | ∃ p ∈ P, q.asIdeal.LiesOver p.asIdeal}

end NumberFieldText.Ch7
