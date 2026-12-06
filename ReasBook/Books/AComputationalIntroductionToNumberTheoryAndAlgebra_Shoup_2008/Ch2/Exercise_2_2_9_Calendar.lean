/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod

/-!
# Yearly Gregorian calendars: weekdays and the leap-year datum

The source (Exercise 2.2.9, printed as "EXERCISE 2.11") observes that a *yearly Gregorian
calendar* is completely determined by two data: the weekday on which the year's first day
(January 1) falls, together with the fact of whether the year is a leap year or not. This
module owns the reusable primitive data behind that observation.

- `Weekday` is the cyclic owner of weekdays, `ZMod 7`, so that advancing one day is `+ 1`
  and the shift across a whole year is `+ 1` (common year) or `+ 2` (leap year).
- `Calendar` is the bundled datum `(weekday of Jan 1, is a leap year)`.
- `isLeapYear` is the concrete Gregorian leap rule (`÷ 4`, except centuries, unless `÷ 400`).
- `jan1Weekday` accumulates the year-by-year day advance as an explicit partial sum, and
  `calendarOfYear` is the resulting year ↦ calendar map.

The numbering of years is purely relative (year `0`, `1`, `2`, …), which is all that the
cyclic weekday count needs; the two source clauses -- that there are exactly `14` calendars
and that all of them occur -- are stated in the source-facing item.
-/

public section

namespace Ch2

/-- `Weekday` is the cyclic type of weekdays, modeled as `ZMod 7`. Advancing by one day is
addition of `1`; the weekday of January 1 advances by `1 + isLeapYear n` when passing from
year `n` to year `n + 1`. -/
abbrev Weekday : Type := ZMod 7

/-- A *yearly Gregorian calendar*: the pair consisting of the weekday of January 1 and the fact
of whether the year is a leap year. These are exactly the two features that determine the whole
year's calendar. -/
structure Calendar where
  /-- The weekday on which January 1 of the year falls. -/
  weekday : Weekday
  /-- Whether the year is a leap year. -/
  isLeap : Bool

/-- The bundled calendar exposed as its two defining features: the weekday of January 1 and the
leap-year flag. This is the bridge that makes the count `14 = 7 · 2` a product-of-finite-types
computation. -/
def Calendar.toProd : Calendar ≃ Weekday × Bool where
  toFun c := (c.weekday, c.isLeap)
  invFun p := ⟨p.1, p.2⟩
  left_inv c := by cases c; rfl
  right_inv p := by cases p; rfl

/-- The two finite types `Weekday` and `Bool` make `Calendar` a finite type, transported along
the equivalence `Calendar.toProd`. -/
instance instFintypeCalendar : Fintype Calendar :=
  Fintype.ofEquiv (Weekday × Bool) Calendar.toProd.symm

/-- `Calendar` inherits decidable equality from its product presentation via `Calendar.toProd`. -/
instance instDecidableEqCalendar : DecidableEq Calendar :=
  fun a b => decidable_of_iff (a.toProd = b.toProd) (Equiv.apply_eq_iff_eq Calendar.toProd)

/-- Membership in the product presentation respects `Calendar.toProd` componentwise. -/
@[simp]
theorem Calendar.toProd_apply (c : Calendar) : c.toProd = (c.weekday, c.isLeap) := by
  simp [Calendar.toProd]

/-- The inverse of the product presentation rebuilds a calendar from its two features. -/
@[simp]
theorem Calendar.toProd_symm_apply (p : Weekday × Bool) : Calendar.toProd.symm p = ⟨p.1, p.2⟩ := by
  simp [Calendar.toProd]

/-- Two calendars are equal exactly when their weekdays and leap flags agree. -/
theorem Calendar.toProd_injective : Function.Injective Calendar.toProd :=
  Calendar.toProd.injective

/-- The concrete Gregorian leap-year rule: `n` is a leap year when it is divisible by `4` but not
by `100`, or when it is divisible by `400`. This is the source's leap-year datum, computed as a
`Bool`. -/
def isLeapYear (n : ℕ) : Bool :=
  (n % 4 == 0 && n % 100 != 0) || (n % 400 == 0)

/-- Specification of the Gregorian leap rule: `isLeapYear n` is `true` exactly when either `4 ∣ n`
without `100 ∣ n`, or `400 ∣ n`. -/
theorem isLeapYear_iff (n : ℕ) :
    isLeapYear n = true ↔ (4 ∣ n ∧ ¬ 100 ∣ n) ∨ 400 ∣ n :=
  sorry

/-- The number of days in a year: `366` for a leap year and `365` otherwise. -/
def yearLength (n : ℕ) : ℕ :=
  if isLeapYear n then 366 else 365

/-- The weekday shift of January 1 when passing from year `n` to year `n + 1`: one day forward for
a common year, two days forward for a leap year. -/
def dayAdvance (n : ℕ) : Weekday :=
  ((if isLeapYear n then 2 else 1 : ℕ) : ZMod 7)

/-- The weekday of January 1 of year `n`, obtained by accumulating the yearly day advances from a
fixed reference year: `jan1Weekday n = ∑ i < n, dayAdvance i`. -/
def jan1Weekday (n : ℕ) : Weekday :=
  ((∑ i ∈ Finset.range n, (if isLeapYear i then 2 else 1)) : ZMod 7)

/-- The recursive step of `jan1Weekday`: advancing one year adds that year's day advance,
`jan1Weekday (n + 1) = jan1Weekday n + dayAdvance n`. -/
theorem jan1Weekday_succ (n : ℕ) : jan1Weekday (n + 1) = jan1Weekday n + dayAdvance n :=
  sorry

/-- The yearly Gregorian calendar of year `n`: the weekday of its January 1 together with its
leap-year datum. This is the concrete year ↦ calendar map whose image is the set of calendars
that actually occur. -/
def calendarOfYear (n : ℕ) : Calendar :=
  ⟨jan1Weekday n, isLeapYear n⟩

/-- The weekday component of `calendarOfYear n` is `jan1Weekday n`. -/
@[simp]
theorem calendarOfYear_weekday (n : ℕ) : (calendarOfYear n).weekday = jan1Weekday n := by
  simp [calendarOfYear]

/-- The leap-year component of `calendarOfYear n` is `isLeapYear n`. -/
@[simp]
theorem calendarOfYear_isLeap (n : ℕ) : (calendarOfYear n).isLeap = isLeapYear n := by
  simp [calendarOfYear]

/-- The year map factors through the product presentation: `Calendar.toProd ∘ calendarOfYear`
sends `n` to `(jan1Weekday n, isLeapYear n)`. -/
@[simp]
theorem calendarOfYear_toProd (n : ℕ) :
    (calendarOfYear n).toProd = (jan1Weekday n, isLeapYear n) := by
  simp [calendarOfYear, Calendar.toProd]

end Ch2
