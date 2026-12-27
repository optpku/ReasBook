/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
public import Mathlib.RingTheory.Polynomial.Eisenstein.Distinguished

@[expose] public section

namespace Polynomial

universe u

variable {R : Type u} [CommRing R]

theorem isDistinguishedAt_iff (f : R[X]) (𝔭 : Ideal R) :
    f.IsDistinguishedAt 𝔭 ↔ f.Monic ∧ ∀ n, n < f.natDegree → f.coeff n ∈ 𝔭 := by
  constructor
  · exact fun h ↦ ⟨h.monic, fun _ hn ↦ h.mem hn⟩
  · rintro ⟨hm, hc⟩
    exact ⟨⟨fun {n} hn ↦ hc n hn⟩, hm⟩

@[mk_iff]
structure IsMonicEisensteinAt (f : R[X]) (𝔭 : Ideal R) : Prop extends f.IsDistinguishedAt 𝔭 where
  notMem : f.coeff 0 ∉ 𝔭 ^ 2

def IsMonicEisensteinAt.ofIsEisensteinAt {f : R[X]} {𝔭 : Ideal R} (h : f.IsEisensteinAt 𝔭)
    (hm : f.Monic) : f.IsMonicEisensteinAt 𝔭 where
  toIsDistinguishedAt := ⟨⟨h.mem⟩, hm⟩
  notMem := h.notMem

theorem IsMonicEisensteinAt.toIsEisensteinAt {f : R[X]} {𝔭 : Ideal R}
    (h : f.IsMonicEisensteinAt 𝔭) (h𝔭 : 𝔭 ≠ ⊤) : f.IsEisensteinAt 𝔭 :=
  ⟨h.monic.leadingCoeff_notMem h𝔭, h.mem, h.notMem⟩

end Polynomial
