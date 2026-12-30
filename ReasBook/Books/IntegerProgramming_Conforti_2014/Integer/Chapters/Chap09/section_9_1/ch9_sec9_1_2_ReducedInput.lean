/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PolyReader
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordRatio

/-! Parse signed rational data through the word gcd and both divisions.
The fraction structure is assembled from their returned fields. -/
namespace FlatnessBits.ReducedInput
open Binary Polynomial FractionOps

def width (a : ℤ) (d : ℕ) := a.natAbs.size + d.size + 1

def loaded (w : ℕ) (a : ℤ) (h : a.natAbs.size ≤ w) :=
  (load w a).get (by rw [load_spec w a h]; rfl)

theorem loaded_spec (w : ℕ) (a : ℤ) (h : a.natAbs.size ≤ w) :
    loaded w a h = (word w a,loadCost w a) :=
  Option.get_of_eq_some _ (load_spec w a h)

theorem num_size (a : ℤ) (d : ℕ) : EncodingSize.integer a ≤ width a d := by
  rw [EncodingSize.integer_eq, width]
  omega

theorem den_size (a : ℤ) (d : ℕ) : EncodingSize.integer d ≤ width a d := by
  rw [EncodingSize.integer_eq,Int.natAbs_natCast,width]
  omega

def ratio (a : ℤ) (d : ℕ) : Option (ℚ × ℕ) := do
  let w := width a d
  let x := loaded w a (by unfold w width; omega)
  let y := loaded w d (by rw [Int.natAbs_natCast]; unfold w width; omega)
  let (q,t) ← WordRatio.run x.1 y.1 (by
    simp only [x,y,loaded_spec]
    exact ⟨w,a,d,rfl,rfl,num_size a d,den_size a d⟩)
  return (q,x.2+y.2+t)

def cost (a : ℤ) (d : ℕ) :=
  let w := width a d
  loadCost w a + loadCost w d + WordRatio.charge w a d

theorem ratio_spec (a : ℤ) (d : ℕ) :
    ratio a d = some (Rat.divInt a d,cost a d) := by
  simp only [ratio,loaded_spec,WordRatio.execution _ _ _ (num_size a d) (den_size a d),
    Option.bind_eq_bind,Option.bind_some]
  rfl

def fraction : ReadSystem.Parser ℚ := fun xs ↦ do
  let (a,ys,t) ← ReadDigits.int xs
  let (d,zs,u) ← ReadDigits.nat ys
  if d = 0 then return ← none
  let (q,v) ← ratio a d
  return (q,zs,t+u+v)

theorem execution (q : ℚ) (tail : Bits) :
    fraction (rational q ++ tail) =
      some (q,tail,3*q.num.natAbs.size+4+(3*q.den.size+2)+cost q.num q.den) := by
  simp [fraction,rational,List.append_assoc,ReadDigits.int_spec,ReadDigits.nat_spec,
    q.den_ne_zero,ratio_spec]

noncomputable def limit : Polynomial ℕ := 10*X+17+WordRatio.limit

theorem polynomial (q : ℚ) (tail : Bits) : ∃ t,
    fraction (rational q ++ tail) = some (q,tail,t) ∧ t ≤ limit.eval (rational q).length := by
  refine ⟨_,execution q tail,?_⟩
  simp only [limit,eval_add,eval_mul,eval_ofNat,eval_X,cost,loadCost, Int.natAbs_natCast]
  have he : width q.num q.den ≤ (rational q).length := by
    rw [width,rational_length,EncodingSize.rational_eq]; omega
  have h := (WordRatio.bound _ q.num _ (den_size q.num q.den)).trans
    (evalMono WordRatio.limit he)
  unfold width at *
  omega

def decode := PolyReader.decode fraction

theorem encoded : ∃ p : Polynomial ℕ, ∀ s : SystemReader.Input, ∃ t,
    decode s.encode = some (s,t) ∧ t ≤ p.eval s.encode.length :=
  PolyReader.encoded fraction limit polynomial

theorem sound (xs : Bits) (s : SystemReader.Input) (t : ℕ) (h : decode xs = some (s, t)) :
    xs = s.encode := PolyReader.sound fraction xs s t h

end FlatnessBits.ReducedInput
