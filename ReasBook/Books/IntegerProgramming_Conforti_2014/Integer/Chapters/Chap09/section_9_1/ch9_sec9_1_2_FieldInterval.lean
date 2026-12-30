/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FieldCounter

namespace FlatnessBits.FieldInterval
open FieldCounter LevelSelect LevelMarks Polynomial

def generate (g : ℕ) (l u : ℚ) : Tape := do
  let (a,v) ← EndpointFloor.ceilRun l
  let (b,w) ← EndpointFloor.run u
  let (z,t) ← stream IntegerLevels.counter g a b
  return (z,v+w+t)

theorem equivalent (g : ℕ) (l u : ℚ) :
    generate g l u = markAll g (MeasuredLevels.run l u) := by
  obtain ⟨_,hp⟩ := EndpointFloor.ceil_certified
  obtain ⟨_,hq⟩ := EndpointFloor.certified
  obtain ⟨v,hv,_⟩ := hp l
  obtain ⟨w,hw,_⟩ := hq u
  simp only [generate,MeasuredLevels.run,hv,hw,Option.bind_eq_bind,Option.bind_some,
    fusion,IntegerLevels.run,Option.pure_def]
  cases LevelCounter.loop IntegerLevels.counter ⌈l⌉ ⌊u⌋ with
  | none => rfl
  | some r =>
    rcases r with ⟨js,t⟩
    simp only [markAll,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    cases emit g js <;> rfl

def screen (g : ℕ) (l u : ℚ) : Tape := do
  let ((x,t),v) ← generate g l u
  let (y,w) ← select x
  return ((y,t+w),v)

def after (g : ℕ) (r : Option (List ℤ × ℕ)) : Tape := do
  let (js,v) ← r
  let y ← LevelScreen.run g js
  return (y,v)

theorem screened (g : ℕ) (l u : ℚ) :
    screen g l u = after g (MeasuredLevels.run l u) := by
  rw [screen,equivalent]
  cases MeasuredLevels.run l u with
  | none => rfl
  | some r =>
    obtain ⟨js,v⟩ := r
    simp only [after,markAll,LevelScreen.run,Option.bind_eq_bind,Option.bind_some,
      Option.pure_def]
    cases emit g js with
    | none => rfl
    | some z =>
      obtain ⟨x,t⟩ := z
      simp only [Option.bind_some]
      cases select x <;> rfl

end FlatnessBits.FieldInterval
