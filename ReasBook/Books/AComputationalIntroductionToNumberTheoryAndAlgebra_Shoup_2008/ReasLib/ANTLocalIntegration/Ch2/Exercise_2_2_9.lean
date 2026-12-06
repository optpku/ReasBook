/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Exercise_2_2_9_Calendar
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Data.Int.ModEq

/-!
# Exercise 2.2.9: the fourteen yearly Gregorian calendars

The source (EXERCISE 2.11) asks to show that there are `14` distinct possible yearly Gregorian
calendars, and that all `14` of them actually occur. A yearly calendar is determined by the
weekday of its first day (`7` possibilities, the owner `Ch2.Weekday := ZMod 7`) together with the
fact of whether the year is a leap year (`2` possibilities, the owner `Ch2.isLeapYear`); their
bundled datum is `Ch2.Calendar`. The count `14 = 7 · 2` is therefore the product-of-finite-types
cardinality `Fintype.card Ch2.Calendar = 14`, and "all `14` occur" is surjectivity of the concrete
Gregorian year map `Ch2.calendarOfYear` over the repeating `400`-year cycle.

The two clauses are stated atomically below, labeled `Exercise 2.2.9 (1)` and `Exercise 2.2.9 (2)`.
-/

public section

namespace Ch2

/-- Exercise 2.2.9 (1): there are exactly `14` distinct possible yearly Gregorian calendars. A
calendar is the bundled datum `Calendar = (weekday of January 1, leap-year flag)`, so the count is
`#Weekday · #Bool = 7 · 2 = 14`; this is the value of `Fintype.card Calendar`. -/
theorem card_calendars : Fintype.card Calendar = 14 :=
  sorry

/-- Exercise 2.2.9 (2): all `14` calendars actually occur. Over the repeating `400`-year Gregorian
cycle, every possible calendar is realized by some year, i.e. the concrete year map
`n ↦ calendarOfYear n` restricted to `Fin 400` is surjective. -/
theorem all_calendars_occur : Function.Surjective (fun n : Fin 400 ↦ calendarOfYear (n : ℕ)) :=
  sorry

end Ch2

-- The count `14 = 7 · 2` is a product-of-finite-types computation on the calendar datum: the
-- product presentation `Calendar ≃ Weekday × Bool` reduces it to `#(ZMod 7) · #Bool`.
#check Fintype.card_congr
#check Fintype.card_prod
#check ZMod.card
#check Fintype.card_bool

-- A repeating Gregorian cycle is a periodic map; `Function.Periodic` is the canonical owner.
#check @Function.Periodic

-- The weekday arithmetic modelling the yearly day advance lives in the cyclic owner `ZMod 7`.
#check ZMod.natCast_eq_natCast_iff
#check ZMod.intCast_eq_intCast_iff

-- The reusable calendar primitives owned by `Ch2.Exercise_2_2_9_Calendar`.
#check Ch2.Weekday
#check Ch2.Calendar
#check Ch2.Calendar.toProd
#check Ch2.instFintypeCalendar
#check Ch2.instDecidableEqCalendar
#check Ch2.isLeapYear
#check Ch2.isLeapYear_iff
#check Ch2.yearLength
#check Ch2.dayAdvance
#check Ch2.jan1Weekday
#check Ch2.calendarOfYear

-- The main labeled entries.
#check Ch2.card_calendars
#check Ch2.all_calendars_occur

-- The count at the concrete calendar type, via the product presentation.
#check Ch2.Calendar.toProd

-- A concrete year's calendar: year `0` is a leap year beginning on weekday `0`.
#check Ch2.calendarOfYear 0
#check Ch2.isLeapYear 0
#check Ch2.isLeapYear 1900
#check Ch2.isLeapYear 2000
#check Ch2.isLeapYear 2024
