/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_OperandRead

/-! All four words from one copy of the original input. The fixed program
also pays for duplication, frame boundaries and all transfers. -/
namespace FlatnessBits.OperandBundle
open Binary OperandPad Stream Polynomial
open WordShear (width)

def pad (b : Block) : BitRoutine :=
  ⟨program b,fun l ↦ 6*l+6,6*X+6,fun l ↦ by simp⟩

def reader : BitRoutine :=
  ⟨WordReader.code,fun l ↦ 3*l+4,3*X+4,fun l ↦ by simp⟩

def field (b : Block) := (pad b).seq reader

theorem copied {b : Block} {xs ys : Bits} {t : ℕ}
    (h : OperandRead.load b xs = some (ys,t)) : (field b).Emits xs ys := by
  unfold OperandRead.load at h
  obtain ⟨⟨vs,u⟩,hu,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨zs,v⟩,hv,he⟩ := Option.bind_eq_some_iff.mp h
  change some (zs,u+v) = some (ys,t) at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
  rw [IndexedCode.exact_run] at hu hv
  exact BitRoutine.chain (a := pad b) (b := reader) (y := vs) ⟨u,hu⟩ ⟨v,hv⟩

def fork (a b : BitRoutine) :=
  BitRoutine.duplicate.seq ((BitRoutine.head true a).seq b.tail)

theorem paired {a b : BitRoutine} {xs ys zs : Bits} (ha : a.Emits xs ys) (hb : b.Emits xs zs) :
    (fork a b).Emits xs (frame ys ++ zs) := by
  have hh := BitRoutine.first true xs ha
  rw [show FrameMachine.output true ys = frame ys from rfl] at hh
  exact BitRoutine.chain (BitRoutine.dup xs) (BitRoutine.chain hh (BitRoutine.second ys hb))

def routine := fork (field minus) (fork (field third)
    (fork (field second) (field TriplePad.block)))

def words (w : ℕ) (x y a : ℤ) :=
  frame (word w (-1)) ++ (frame (word w a) ++ (frame (word w y) ++ word w x))

theorem produces (x y a : ℤ) :
    routine.Emits (input x y a) (words (width x y a) x y a) :=
  paired (copied (OperandRead.constant_read x y a)) (paired
    (copied (OperandRead.third_read x y a)) (paired (copied (OperandRead.second_read x y a))
      (copied (OperandRead.first x y a))))

def evaluate (xs : Bits) := IndexedCode.compute routine xs

theorem certified : ∃ p : Polynomial ℕ, ∀ x y a : ℤ, ∃ t,
    evaluate (input x y a) = some (words (width x y a) x y a,t) ∧
    (words (width x y a) x y a).length < t ∧ t ≤ p.eval (width x y a) := by
  obtain ⟨p,hp⟩ := routine.polynomial
  refine ⟨p.comp (2*X),?_⟩
  intro x y a
  obtain ⟨t,h,hl,ht⟩ := BitRoutine.measured (produces x y a)
  refine ⟨t,?_,hl,?_⟩
  · rw [evaluate,IndexedCode.compute,IndexedCode.exact_run]
    exact h
  · rw [eval_comp,eval_mul,eval_ofNat,eval_X,hp,← size]
    exact ht

end FlatnessBits.OperandBundle
