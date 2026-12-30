/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_Cursor
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_TotalRun
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_MarkerHeader

/- The two operand loaders execute until their own halts. Neither the input
length nor the output width is needed to set an interpreter limit. -/
namespace FlatnessBits.DirectFields
open Binary Stream FieldReader ReducedInput FractionOps
open Conforti96.RationalOrthogonal

def Good (b : Block) (xs : Bits) :=
  ∃ (w : ℕ) (z : ℤ) (t : ℕ), run (program b) xs t = some (WordReader.input w z,t) ∧
    z.natAbs.size ≤ w

theorem halts {b : Block} {xs : Bits} (h : Good b xs) :
    TotalRun.Halts (program b) xs := by
  obtain ⟨_,_,_,he,_⟩ := h
  exact ⟨_,_,_,he⟩

theorem next {b : Block} {xs : Bits} (h : Good b xs) :
    TotalRun.Halts WordReader.code (TotalRun.run (program b) xs (halts h)).1 := by
  obtain ⟨w,z,t,he,hz⟩ := h
  rw [TotalRun.agrees _ he]
  exact ⟨_,_,_,WordReader.exact_execution w z hz⟩

def load (b : Block) (xs : Bits) (h : Good b xs) : Bits × ℕ :=
  let r := TotalRun.run (program b) xs (halts h)
  let v := TotalRun.run WordReader.code r.1 (next h)
  (v.1,r.2+v.2)

theorem measured {b : Block} {xs : Bits} {w t : ℕ} {z : ℤ}
    (he : run (program b) xs t = some (WordReader.input w z,t))
    (hz : z.natAbs.size ≤ w) (h : Good b xs) :
    load b xs h = (word w z,t+loadCost w z) := by
  have hw := WordReader.exact_execution w z hz
  have step : ∀ r : Bits × ℕ, r = (WordReader.input w z,t) →
      ∀ g : TotalRun.Halts WordReader.code r.1,
      let v := TotalRun.run WordReader.code r.1 g
      (v.1,r.2+v.2) = (word w z,t+loadCost w z) := by
    intro r hr
    subst r
    intro g
    simp only [TotalRun.agrees g hw,loadCost]
  exact step _ (TotalRun.agrees (halts h) he) (next h)

def Starts (xs : Bits) := ∃ (q : ℚ) (tail : Bits), xs = rational q ++ tail

theorem legal {xs : Bits} (h : Starts xs) : Good top xs ∧ Good bottom xs := by
  obtain ⟨q,tail,rfl⟩ := h
  exact ⟨⟨_,_,_,top_run q.num q.den tail,by simp only [width,Int.natAbs_natCast]; omega⟩,
    ⟨_,_,_,bottom_run q.num q.den tail,by simp only [width,Int.natAbs_natCast]; omega⟩⟩

def read (xs : Bits) (h : Starts xs) : Option (WordReduce.Fields × Bits × ℕ) := do
  let (x,t) := load top xs (legal h).1
  let (y,u) := load bottom xs (legal h).2
  let ([s],ys,r) ← ReadDigits.trace FieldReader.signCode 3 ⟨0,xs,[],[]⟩ | none
  let (zs,v) ← (Cursor.payload ys).map Prod.snd
  let (rest,w) ← (Cursor.payload zs).map Prod.snd
  return (⟨s,x,y⟩,rest,t+u+r+v+w)

theorem execution (q : ℚ) (tail : Bits) (h : Starts (rational q ++ tail)) :
    read (rational q ++ tail) h = some (FieldReader.data q,tail,FieldReader.cost q.num q.den) := by
  have l := measured (top_run q.num q.den tail) (by simp only [width,Int.natAbs_natCast]; omega)
  have r := measured (bottom_run q.num q.den tail) (by simp only [width,Int.natAbs_natCast]; omega)
  have hg : Nat.gcd q.num.natAbs q.den = 1 := q.reduced
  simp only [read,rational,l,r,Option.bind_eq_bind]
  simp only [FieldReader.data,WordReduce.raw,hg,Nat.div_one,integer,List.cons_append,List.append_assoc,
    signed_spec,MarkerHeader.field,Option.bind_some,FieldReader.cost,Option.pure_def,Option.map_some]

end FlatnessBits.DirectFields
