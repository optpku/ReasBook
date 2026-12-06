/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Units
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Reusable data for Exercise 12.6.7: square roots modulo primes `p ≡ 5 (mod 8)`

Source (Shoup, §12, EXERCISE 12.8, labelled `Exercise 12.6.7` by the item metadata): given a
prime `p ≡ 5 (mod 8)` and a nonzero square `a ∈ Z_p^* = (ZMod p)ˣ`, compute a square root of `a` in
`Z_p^*` deterministically. Since `p ≡ 5 (mod 8)`, the shape of a root is elementary: with `p + 3`
divisible by `8`, the element `a ^ ((p + 3) / 8)` squares to `a` when `a` is a square and to `-a`
otherwise; in the latter case, multiplied by a square root `I` of `-1`, it squares to `a`. Thus a
root is `a ^ ((p + 3) / 8) * I ^ d`, where `d ∈ {0, 1}` records whether the preliminary power
squares to `-a`. Here `d` is computed concretely as the decision of `a ^ ((p - 1) / 4) = -1` in
`Z_p^*`.

The choice `I` of a square root of `-1` is noncanonical (there are two, `±I`), so it is an explicit
parameter. This module owns the concrete root datum `ZMod.sqrtModFiveEight` together with the
source's digit length `ZMod.sourceLength p = len(p) = ⌊log₂ p⌋ + 1` (for `0 < p`), the
`Nat.size`-based budget `ZMod.sqrtModFiveEightCostBound` behind the source's time clause
`O(len(p)^3)`, and the elementary-operation count `ZMod.sqrtModFiveEightPowCost` of the actual
computation, bounded by that budget. Only the `Prop`-valued specification lemmas are deferred;
every proof body is `:= sorry`.
-/

@[expose] public section

namespace ZMod

/-- The constructed square root of `a` modulo a prime `p ≡ 5 (mod 8)`, for a chosen square root `I`
of `-1` in `Z_p^* = (ZMod p)ˣ`: the source's `I` or `1` according to the preliminary power, i.e.
`a ^ ((p + 3) / 8) * I ^ 1` when `a ^ ((p - 1) / 4) = -1`, and `a ^ ((p + 3) / 8)` otherwise.
Concrete group data: a closed-form power with an explicit case test, no search and no choice. -/
def sqrtModFiveEight (p : ℕ) (I a : (ZMod p)ˣ) : (ZMod p)ˣ :=
  a ^ ((p + 3) / 8) * I ^ (if a ^ ((p - 1) / 4) = -1 then 1 else 0)

/-- Defining equation of the constructed root: `sqrtModFiveEight p I a` is the source's
`a ^ ((p + 3) / 8)` corrected by the explicit factor `I ^ d`, where `d` is `1` exactly when
`a ^ ((p - 1) / 4) = -1` in `Z_p^*`. -/
theorem sqrtModFiveEight_eq_pow (p : ℕ) (I a : (ZMod p)ˣ) :
    sqrtModFiveEight p I a
      = a ^ ((p + 3) / 8) * I ^ (if a ^ ((p - 1) / 4) = -1 then 1 else 0) :=
  rfl

/-- Correctness of the constructed root: for a prime `p ≡ 5 (mod 8)`, a chosen square root `I` of
`-1` in `Z_p^* = (ZMod p)ˣ` (`I * I = -1`), and any quadratic-residue `a ∈ Z_p^*` (i.e.
`IsSquare a`), the constructed element `sqrtModFiveEight p I a` is a square root of `a` in `Z_p^*`,
i.e. its square is `a`. -/
theorem sqrtModFiveEight_sq (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5)
    (I a : (ZMod p)ˣ) (hI : I * I = -1) (h_square : IsSquare a) :
    sqrtModFiveEight p I a ^ 2 = a :=
  sorry

/-- Residue characterization: for a unit `a ∈ Z_p^*`, having a square root in `Z_p^*` is the same
as the unit-level residue predicate `IsSquare a`. The extra hypothesis `hp8` records that the item
works with primes `p ≡ 5 (mod 8)`. -/
theorem isSquare_iff_exists_sqrtModFiveEight (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5)
    (a : (ZMod p)ˣ) :
    (∃ r : (ZMod p)ˣ, r ^ 2 = a) ↔ IsSquare a :=
  sorry

/-- Source-facing bridge: for a natural residue `x` coprime to `p`, represented in `Z_p^*` by
`ZMod.unitOfCoprime x hx`, the root `sqrtModFiveEightWithUnitOfCoprime` is the explicit computation
`sqrtModFiveEight p I (ZMod.unitOfCoprime x hx)`; its correctness is stated with the explicit
quadratic-residue hypothesis. -/
def sqrtModFiveEightWithUnitOfCoprime (p : ℕ) (I : (ZMod p)ˣ)
    (x : ℕ) (hx : Nat.Coprime x p) : (ZMod p)ˣ :=
  sqrtModFiveEight p I (ZMod.unitOfCoprime x hx)

/-- Defining equation of `sqrtModFiveEightWithUnitOfCoprime`. -/
theorem sqrtModFiveEightWithUnitOfCoprime_eq (p : ℕ) (I : (ZMod p)ˣ)
    (x : ℕ) (hx : Nat.Coprime x p) :
    sqrtModFiveEightWithUnitOfCoprime p I x hx
      = sqrtModFiveEight p I (ZMod.unitOfCoprime x hx) :=
  rfl

/-- Correctness of the source-facing bridge: for a prime `p ≡ 5 (mod 8)`, a square root `I` of `-1`
(`I * I = -1`), and a residue represented by `ZMod.unitOfCoprime x hx` that is a quadratic residue,
the computed root squares back to that unit. -/
theorem sqrtModFiveEightWithUnitOfCoprime_sq (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5)
    (I : (ZMod p)ˣ) (hI : I * I = -1) (x : ℕ) (hx : Nat.Coprime x p)
    (h_square : IsSquare (ZMod.unitOfCoprime x hx)) :
    sqrtModFiveEightWithUnitOfCoprime p I x hx ^ 2 = ZMod.unitOfCoprime x hx :=
  sorry

/-- Source-facing natural representative of the computed root: for a prime `p`, a chosen
square root `I` of `-1` in `Z_p^* = (ZMod p)ˣ`, and a natural residue `x` coprime to `p` (so that
`x` represents a class of `Z_p^*`), the least nonnegative representative
`((sqrtModFiveEight p I (ZMod.unitOfCoprime x hx) : ZMod p)).val` of the constructed root.
Concrete `ℕ` data obtained from the closed-form root by reducing modulo `p`; there is no search
and no choice. -/
def sqrtModFiveEightResidue (p : ℕ) (I : (ZMod p)ˣ) (x : ℕ) (hx : Nat.Coprime x p) : ℕ :=
  ((sqrtModFiveEight p I (ZMod.unitOfCoprime x hx) : ZMod p)).val

/-- Defining equation of `sqrtModFiveEightResidue`: the natural root representative is the
canonical residue of the constructed unit root. -/
theorem sqrtModFiveEightResidue_eq (p : ℕ) (I : (ZMod p)ˣ) (x : ℕ) (hx : Nat.Coprime x p) :
    sqrtModFiveEightResidue p I x hx
      = ((sqrtModFiveEight p I (ZMod.unitOfCoprime x hx) : ZMod p)).val :=
  rfl

/-- The natural root representative is a canonical residue modulo `p`: `0 ≤ r < p` for `0 < p`. -/
theorem sqrtModFiveEightResidue_lt (p : ℕ) (I : (ZMod p)ˣ) (x : ℕ) (hx : Nat.Coprime x p)
    (hp : 0 < p) : sqrtModFiveEightResidue p I x hx < p :=
  sorry

/-- Reinterpretation equation for the natural root representative: reducing it modulo `p` gives
exactly the computed unit root. -/
theorem sqrtModFiveEightResidue_cast (p : ℕ) (I : (ZMod p)ˣ) (x : ℕ) (hx : Nat.Coprime x p) :
    (sqrtModFiveEightResidue p I x hx : ZMod p)
      = (sqrtModFiveEight p I (ZMod.unitOfCoprime x hx) : ZMod p) :=
  sorry

/-- Correctness of the natural root representative in the source's residue language: for a prime
`p ≡ 5 (mod 8)`, a square root `I` of `-1` (`I * I = -1`), a natural residue `x` coprime to `p`
whose class is a quadratic residue (`IsSquare (x : ZMod p)`), the computed representative `r`
satisfies the congruence `r ^ 2 ≡ x [ZMOD p]`. -/
theorem sqrtModFiveEightResidue_sq (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5)
    (I : (ZMod p)ˣ) (hI : I * I = -1) (x : ℕ) (hx : Nat.Coprime x p)
    (h_square : IsSquare (x : ZMod p)) :
    sqrtModFiveEightResidue p I x hx ^ 2 ≡ x [ZMOD p] :=
  sorry

/-- The explicit elementary-operation budget behind the source's time clause `O(len(p)^3)`, with
`len` the repository's bit-length owner `Nat.size`: `Nat.size p ^ 3`. Concrete `ℕ` arithmetic. -/
def sqrtModFiveEightCostBound (p : ℕ) : ℕ :=
  Nat.size p ^ 3

/-- The source's digit length `len(p)` (Shoup, §3.3): `len(0) = 1` and `len(p) = ⌊log₂ p⌋ + 1`
for `p ≠ 0`, recorded with the repository's `Nat.size` owner (`sourceLength p = Nat.size p`).
Concrete `ℕ` arithmetic. -/
def sourceLength (p : ℕ) : ℕ :=
  Nat.size p

/-- The source digit-length formula (Shoup, §3.3): `sourceLength 0 = 1`, and for `p ≠ 0` it is
`⌊log₂ |p|⌋ + 1`, equivalently `Nat.log2 p + 1`, equivalently `Nat.size p`. -/
theorem sourceLength_eq_natSize (p : ℕ) : sourceLength p = Nat.size p :=
  rfl

/-- The source digit-length formula: `sourceLength p = ⌊log₂ p⌋ + 1` for `p ≠ 0`, where
`⌊log₂ p⌋ = Nat.log2 p`. Together with `sourceLength 0 = 1` this is Shoup's `len`. -/
theorem sourceLength_eq_log2_add_one (p : ℕ) (hp : 0 < p) :
    sourceLength p = Nat.log2 p + 1 :=
  sorry

/-- The source digit-length formula in inequality form: for `0 < p`, `Nat.log2 p + 1` is the
digit length, so in particular `Nat.log2 p + 1 ≤ sourceLength p`. -/
theorem sourceLength_ge_log2_add_one (p : ℕ) (hp : 0 < p) :
    Nat.log2 p + 1 ≤ sourceLength p :=
  sorry

/-- The exponent `(p + 3) / 8` of the preliminary power `a ^ ((p + 3) / 8)` in the constructed
root is a `len(p)`-bit number: `(p + 3) / 8 < 2 ^ Nat.size p`. This is the exponent-size fact that
licenses the source's repeated-squaring cost `O(len(p)^3)` for a modular exponentiation modulo the
`len(p)`-bit prime `p` (Shoup, §12.4.1 and §12.5.3). -/
theorem sqrtModFiveEightExp_spec (p : ℕ) (hp : 0 < p) :
    (p + 3) / 8 < 2 ^ Nat.size p :=
  sorry

/-- The exponent-size fact against the source budget: the exponent `(p + 3) / 8` of the preliminary
power in `sqrtModFiveEight` is a strict bound inside `2 ^ ZMod.sqrtModFiveEightCostBound p`, the
`len(p)^3` budget of `sqrtModFiveEightCostBound p = Nat.size p ^ 3`. -/
theorem sqrtModFiveEightExp_lt_costBound (p : ℕ) (hp : 0 < p) :
    (p + 3) / 8 < 2 ^ sqrtModFiveEightCostBound p :=
  sorry

/-- Number of modular squarings-and-multiplications used by repeated squaring (left-to-right,
processing the bits of the exponent) to compute `base ^ e` in a group: two group operations per bit
of `e` below its leading one, plus one final multiplication. This is the elementary-operation count
of the exponentiation `ZMod.sqrtModFiveEight` actually performs on its inputs. -/
def exponentOfPowOps (e : ℕ) : ℕ :=
  if e = 0 then 0 else 2 * (Nat.size e - 1) + 1

/-- The exponent-operation count of a nontrivial exponent is a positive number of operations. -/
theorem exponentOfPowOps_pos (e : ℕ) (he : 0 < e) : 0 < exponentOfPowOps e :=
  sorry

/-- Total elementary-operation count of the source's computation of
`ZMod.sqrtModFiveEight p I a`: the power `a ^ ((p + 3) / 8)` by repeated squaring, the
preliminary power `a ^ ((p - 1) / 4)` by repeated squaring, the comparison
`a ^ ((p - 1) / 4) = -1` (one operation), and the final correction: the branch on that comparison
contributes at most one additional group operation (`I ^ 1` or the identity), followed by the final
group multiplication, counted as one operation. Thus
`exponentOfPowOps ((p + 3) / 8) + exponentOfPowOps ((p - 1) / 4) + 3`. Concrete `ℕ` arithmetic
derived from the exponents and the branch of the root datum. -/
def sqrtModFiveEightPowCost (p : ℕ) : ℕ :=
  exponentOfPowOps ((p + 3) / 8) + exponentOfPowOps ((p - 1) / 4) + 3

/-- Defining equation of `exponentOfPowOps`. -/
theorem exponentOfPowOps_eq (e : ℕ) :
    exponentOfPowOps e = if e = 0 then 0 else 2 * (Nat.size e - 1) + 1 :=
  rfl

/-- Operation-count specification of the computation cost: for `0 < p`, the total number of
elementary operations used by repeated squaring for `ZMod.sqrtModFiveEight` is at most
`1 + 3 * Nat.size p + 2`, i.e. it is bounded by a constant multiple of `len(p)`. -/
theorem sqrtModFiveEightPowCost_le (p : ℕ) (hp : 0 < p) :
    sqrtModFiveEightPowCost p ≤ 1 + 3 * Nat.size p + 3 :=
  sorry

/-- The intermediate bit-length budget: `Nat.size p ^ 2 + 3 * Nat.size p + 1 ≤
  ZMod.sqrtModFiveEightCostBound p`, decomposing the source's `len(p)^3` budget through
`Nat.size p ^ 3 = Nat.size p ^ 2 * Nat.size p`. -/
theorem sqrtModFiveEightCostBound_sub (p : ℕ) (hp : 0 < p) :
    Nat.size p ^ 2 + 3 * Nat.size p + 1 ≤ sqrtModFiveEightCostBound p :=
  sorry

/-- The operation count of the computation is dominated by the source's budget:
`ZMod.sqrtModFiveEightPowCost p ≤ ZMod.sqrtModFiveEightCostBound p` for `0 < p`. This is the
cost statement tied to the concrete computation `ZMod.sqrtModFiveEight`, consuming the
`len(p)^3` budget through `sqrtModFiveEightCostBound_sub`. -/
theorem sqrtModFiveEightPowCost_le_costBound (p : ℕ) (hp : 0 < p) :
    sqrtModFiveEightPowCost p ≤ sqrtModFiveEightCostBound p :=
  sorry

/-- Defining equation of the cost datum: `sqrtModFiveEightCostBound p` is the source's
`len(p)^3`, recorded with the repository's `len` owner `Nat.size`. -/
theorem sqrtModFiveEightCostBound_eq (p : ℕ) :
    sqrtModFiveEightCostBound p = Nat.size p ^ 3 :=
  rfl

/-- For a prime `p ≡ 5 (mod 8)`, a square root of `-1` exists in `Z_p^* = (ZMod p)ˣ`. This
supplies the noncanonical parameter `I` needed by `sqrtModFiveEight`. -/
theorem exists_units_sq_eq_neg_one (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) :
    ∃ I : (ZMod p)ˣ, I * I = -1 :=
  sorry

end ZMod

end
