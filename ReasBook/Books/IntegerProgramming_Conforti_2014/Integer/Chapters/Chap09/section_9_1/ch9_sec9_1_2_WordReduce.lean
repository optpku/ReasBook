/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordGcd
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReducedPair

/-! Canonical fraction fields from a signed numerator and a positive
denominator. Both exact divisions use the gcd returned by the word loop. -/
namespace FlatnessBits.WordReduce
open Binary Polynomial

structure Fields where
  negative : Bool
  top : Bits
  bottom : Bits

def run (x y : Bits) : Option (Fields × ℕ) := do
  let (s,u,t) ← WordMagnitude.run x
  let (g,r) ← WordGcd.run u y
  let (p,_,i) ← WordDivision.run u g
  let (q,_,j) ← WordDivision.run y g
  return (⟨s,p,q⟩,t+r+i+j)

def raw (w : ℕ) (a : ℤ) (d : ℕ) : Fields :=
  let g := Nat.gcd a.natAbs d
  ⟨decide (a < 0),word w (↑(a.natAbs/g) : ℤ),word w (↑(d/g) : ℤ)⟩

def cost (w : ℕ) (a : ℤ) (d : ℕ) :=
  WordMagnitude.cost w + WordGcd.cost w a.natAbs d +
    WordDivision.cost w + WordDivision.cost w

theorem execution (w : ℕ) (a : ℤ) (d : ℕ) (ha : EncodingSize.integer a ≤ w)
    (hd : d.size + 1 ≤ w) (hp : d ≠ 0) :
    run (word w a) (word w d) = some (raw w a d,cost w a d) := by
  have hn : a.natAbs.size+1 ≤ w := by rw [EncodingSize.integer_eq] at ha; omega
  have hg := Nat.gcd_pos_of_pos_right a.natAbs (Nat.pos_of_ne_zero hp)
  have hw : (Nat.gcd a.natAbs d).size+1 ≤ w := by
    have := Nat.size_le_size (Nat.le_of_dvd (Nat.pos_of_ne_zero hp) (Nat.gcd_dvd_right a.natAbs d))
    omega
  simp only [run,WordMagnitude.execution w a ha,Option.bind_eq_bind,Option.bind_some,
    WordGcd.execution _ _ _ hn hd,WordDivision.execution _ _ _ hn hw hg.ne',
    WordDivision.execution _ _ _ hd hw hg.ne']
  rfl

def Fields.num (f : Fields) := (decode f.top).toNat
def Fields.den (f : Fields) := (decode f.bottom).toNat

theorem quotient (w a b : ℕ) (ha : a.size + 1 ≤ w) :
    (decode (word w (↑(a/b) : ℤ))).toNat = a/b := by
  have hs := Nat.size_le_size (Nat.div_le_self a b)
  rw [decode_word _ _ (by simp only [EncodingSize.integer_eq,Int.natAbs_natCast]; omega)]
  exact Int.toNat_natCast _

theorem values (w : ℕ) (a : ℤ) (d : ℕ) (ha : EncodingSize.integer a ≤ w)
    (hd : d.size + 1 ≤ w) :
    (raw w a d).num = a.natAbs / Nat.gcd a.natAbs d ∧
    (raw w a d).den = d / Nat.gcd a.natAbs d := by
  rw [EncodingSize.integer_eq] at ha
  exact ⟨quotient _ _ _ (by omega), quotient _ _ _ hd⟩

def Valid (f : Fields) := f.den ≠ 0 ∧ f.num.Coprime f.den

theorem valid (w : ℕ) (a : ℤ) (d : ℕ) (ha : EncodingSize.integer a ≤ w)
    (hd : d.size + 1 ≤ w) (hp : d ≠ 0) : Valid (raw w a d) := by
  obtain ⟨hn,hq⟩ := values w a d ha hd
  rw [Valid,hn,hq]
  exact ⟨(ReducedPair.denominator_pos _ _ hp).ne',ReducedPair.coprime _ _ hp⟩

def pack (f : Fields) (h : Valid f) : ℚ :=
  ReducedPair.pack f.negative f.num f.den h.1 h.2

theorem pack_spec (w : ℕ) (a : ℤ) (d : ℕ) (ha : EncodingSize.integer a ≤ w)
    (hd : d.size + 1 ≤ w) (hp : d ≠ 0) (h : Valid (raw w a d)) :
    pack (raw w a d) h = Rat.divInt a d := by
  rw [pack, ← ReducedPair.make_eq]
  obtain ⟨hn,hq⟩ := values w a d ha hd
  rw [hn,hq]
  exact ReducedPair.correct a d hp

noncomputable def limit : Polynomial ℕ :=
  3*X+5 + WordGcd.limit + WordGcd.division + WordGcd.division

theorem bound (w : ℕ) (a : ℤ) (d : ℕ) (hd : d.size + 1 ≤ w) :
    cost w a d ≤ limit.eval w := by
  simp only [limit,eval_add,eval_mul,eval_X,eval_ofNat,WordGcd.division_eval,
    cost,WordMagnitude.cost,WordMagnitude.negCost]
  have := WordGcd.bound_word w a.natAbs d hd
  omega

end FlatnessBits.WordReduce
