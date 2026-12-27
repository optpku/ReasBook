/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Proposition_16_35
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section

noncomputable section

open scoped NumberTheorySymbols

namespace NumberField

def quadraticHilbertSymbolOddExponent (p : ℕ) (a : ℚˣ) : ℤ :=
  padicValRat p (a : ℚ)

def quadraticHilbertSymbolOddUnitPart (p : ℕ) (a : ℚˣ) : ℤ :=
  (a : ℚ).num / (p : ℤ) ^ (quadraticHilbertSymbolOddExponent p a).toNat

def quadraticHilbertSymbolEps (t : ℤ) : ℤ :=
  (-1 : ℤ) ^ (((t - 1) / 2) % 2).toNat

def quadraticHilbertSymbolOmega (t : ℤ) : ℤ :=
  (-1 : ℤ) ^ ((t ^ 2 - 1) / 8).toNat

def quadraticHilbertSymbolTwoExponent (b : ℚˣ) : ℤ :=
  padicValRat 2 (b : ℚ)

def quadraticHilbertSymbolTwoUnitPart (b : ℚˣ) : ℤ :=
  let s := quadraticHilbertSymbolTwoExponent b
  ((b : ℚ).num / (2 : ℤ) ^ s.toNat) * (((b : ℚ).den : ℤ) / (2 : ℤ) ^ (-s).toNat)

def signUnitOfInt (z : ℤ) : ℤˣ :=
  if z = -1 then -1 else 1

noncomputable def oddPrimeLocalSymbolRemainder (p : ℕ) [Fact (Nat.Prime p)] (u : ℤ) (r s : ℤ)
    (w : ℤ) : ℤˣ :=
  signUnitOfInt (legendreSym p u) ^ s * signUnitOfInt (legendreSym p w) ^ r

noncomputable def oddPrimeLocalSymbolSign (p : ℕ) [Fact (Nat.Prime p)] (r s : ℤ) : ℤˣ :=
  signUnitOfInt (legendreSym p (-1)) ^ (r * s)

noncomputable def quadraticHilbertSymbol (p : ℕ) [Fact (Nat.Prime p)] (a b : ℚˣ) : ℤˣ :=
  if p = 2 then
    let u := quadraticHilbertSymbolTwoUnitPart a
    let w := quadraticHilbertSymbolTwoUnitPart b
    (-1 : ℤˣ) ^ (((u - 1) / 2) * ((w - 1) / 2) +
      quadraticHilbertSymbolTwoExponent a * ((w ^ 2 - 1) / 8) +
      quadraticHilbertSymbolTwoExponent b * ((u ^ 2 - 1) / 8))
  else
    oddPrimeLocalSymbolSign p (quadraticHilbertSymbolOddExponent p a)
        (quadraticHilbertSymbolOddExponent p b) *
      oddPrimeLocalSymbolRemainder p (quadraticHilbertSymbolOddUnitPart p a)
        (quadraticHilbertSymbolOddExponent p a) (quadraticHilbertSymbolOddExponent p b)
        (quadraticHilbertSymbolOddUnitPart p b)

noncomputable def quadraticHilbertSymbolSupport (a b : ℚˣ) : Finset ℕ :=
  (insert 2
      (((a * b : ℚ).num.natAbs).primeFactors ∪ (a * b : ℚ).den.primeFactors)).filter
    Nat.Prime

structure QuadraticHilbertPrimePlace where

  val : ℕ

  prime : Nat.Prime val
  deriving DecidableEq

def QuadraticHilbertPrimePlace.ofPrime (p : ℕ) (hp : Nat.Prime p) : QuadraticHilbertPrimePlace :=
  ⟨p, hp⟩

def quadraticHilbertPrimePlaceTwo : QuadraticHilbertPrimePlace :=
  ⟨2, Nat.prime_two⟩

noncomputable def quadraticHilbertSymbolPrimePlaces (a b : ℚˣ) :
    Finset QuadraticHilbertPrimePlace :=
  (NumberField.quadraticHilbertSymbolSupport a b).attach.filter
      (fun p ↦ Nat.Prime p.val) |>.attach.map
    ⟨fun p ↦ ⟨p.val.val, (Finset.mem_filter.mp p.val.2).2⟩, by
      intro p q h
      simpa using h⟩

def quadraticHilbertSymbolAtPrime (a b : ℚˣ) (p : QuadraticHilbertPrimePlace) : ℚ :=
  @NumberField.quadraticHilbertSymbol p.val ⟨p.prime⟩ a b

theorem fact_prime_of_primePlace (p : QuadraticHilbertPrimePlace) : Fact (Nat.Prime p.val) :=
  ⟨p.prime⟩

def quadraticHilbertSymbolReal (a b : ℚˣ) : ℤˣ :=
  if HilbertSymbol.realQuadratic.toFun (Units.map (Rat.castHom ℝ).toMonoidHom a)
      (Units.map (Rat.castHom ℝ).toMonoidHom b) = -1 then -1 else 1

def quadraticHilbertSymbolNontrivialPlaceCount (a b : ℚˣ) : ℕ :=
  ((quadraticHilbertSymbolPrimePlaces a b).filter
        (fun p ↦ quadraticHilbertSymbolAtPrime a b p = -1)).card +
    (if quadraticHilbertSymbolReal a b = -1 then 1 else 0)

end NumberField
