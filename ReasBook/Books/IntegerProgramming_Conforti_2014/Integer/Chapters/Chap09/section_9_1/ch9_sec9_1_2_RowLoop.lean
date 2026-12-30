/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RowDomain
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordGcd
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RowScale

namespace FlatnessBits.RowLoop
open Binary Polynomial
variable {a : BitRoutine} {x y z : Bits} {w n m : ℕ}

def Path (a : BitRoutine) (w n : ℕ) (x y : Bits) :=
  ∀ ⦃u t⦄, Iterate.Trace a.code y u t → ∃ s, Iterate.Trace a.code x u s ∧
    s ≤ n * a.fuel w + t

theorem zero (a : BitRoutine) (w : ℕ) (x : Bits) : Path a w 0 x x := by
  intro u t h
  exact ⟨t,h,by simp⟩

theorem price (h : a.Emits x y) (hl : x.length ≤ w) :
    ∃ t, run a.code x (a.fuel x.length) = some (y,t) ∧ t ≤ a.fuel w := by
  obtain ⟨t,he,_,ht⟩ := BitRoutine.measured h
  obtain ⟨p,hp⟩ := a.polynomial
  refine ⟨t,he,ht.trans ?_⟩
  rw [← hp,← hp]
  exact evalMono p hl

theorem one (h : a.Emits x (true :: y)) (hl : x.length ≤ w) : Path a w 1 x y := by
  obtain ⟨k,he,hk⟩ := price h hl
  intro u t hu
  exact ⟨_,.next he hu,by rw [one_mul]; omega⟩

theorem join (p : Path a w n x y) (q : Path a w m y z) : Path a w (n+m) x z := by
  intro u t hu
  obtain ⟨k,hk,hb⟩ := q hu
  obtain ⟨l,hl,hs⟩ := p hk
  exact ⟨l,hl,by rw [add_mul]; omega⟩

def width (l : ℕ) := 4*l+8
def bound (a : BitRoutine) (l : ℕ) := (2*l+1) * a.fuel (width l)
theorem poly (a : BitRoutine) : ∃ q : Polynomial ℕ, ∀ l, q.eval l = bound a l := by
  obtain ⟨p,hp⟩ := a.polynomial
  exact ⟨(2*X+1)*p.comp (4*X+8),fun l => by
    simp only [bound,width,eval_mul,eval_add,eval_one,eval_X,eval_ofNat,eval_comp,hp]⟩

def machine (a : BitRoutine) := Iterate.routine a.code (bound a) (poly a)

theorem commit (p : Path a (width x.length) n x y) (hn : n ≤ 2*x.length)
    (hl : y.length ≤ width x.length) (h : a.Emits y (false :: z)) :
    (machine a).Emits x z := by
  obtain ⟨k,he,hk⟩ := price h hl
  obtain ⟨t,ht,hb⟩ := p (.last he)
  apply Iterate.emits a.code (poly a) ht
  rw [bound,add_mul,one_mul]
  exact hb.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hn) hk)

end FlatnessBits.RowLoop
