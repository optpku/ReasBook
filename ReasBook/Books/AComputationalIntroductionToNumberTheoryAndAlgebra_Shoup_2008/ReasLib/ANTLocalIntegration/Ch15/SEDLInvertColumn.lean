/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLRowWord
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEDLElim
open ANTLocal.IntRAM AKS.IntProgram AKS.IntProgram.Cyclic
open ANT.Ch4.TwoSquaresMachine.Assembly hiding reg jump
open ANT.Ch4.TwoSquaresMachine.Timing ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final)
open CRT.BitRAM

/-- Storage shared by the subsequent row-cell operations. The positive
prime q is already a binary word. The constant q-1 is formed by actual
subtraction of the one-word input and reused across all rows. -/
def minusOne : Block := stagedCombine ⟨184,216,217,185⟩ true

theorem minus_one_word (P : Program) (pc q a one dst w B : ℕ) [Fact q.Prime] (m:Memory)
    (loc:Occurs P pc minusOne) (ra:m 184=(a:ℤ)) (ro:m 216=(one:ℤ)) (rt:m 217=(dst:ℤ))
    (rw:m 185=(w:ℤ)) (aw:NaturalWord m a w q) (ow:NaturalWord m one w 1)
    (agens:259≤a ∧ 259≤one ∧ 259≤dst) (room:a+w≤B ∧ one+w≤B ∧ dst+w≤B)
    (sepA:compatibleWords a dst w) (sepO:compatibleWords one dst w) (safe:StoreBound B m) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+21,z⟩ (7+15*w) B ∧
      NaturalWord z dst w (-1:ZMod q).val ∧
      ∀ j,128 ≤ j → (j<dst ∨ dst+w ≤ j) → z j=m j := by
  have pos:0<q:=(Fact.out : q.Prime).pos
  obtain ⟨z,ran,out,keep⟩:=stagedCombine_run P pc a one dst w q 1 B ⟨184,216,217,185⟩ m true loc
    (by decide) (by decide) (by decide) (by decide) ra ro rt rw agens.1 agens.2.1 agens.2.2 sepA sepO
    aw ow (by simp only [if_true];omega) safe room.1 room.2.1 room.2.2
  have val:(-1:ZMod q).val=q-1:=by cases q with | zero=>omega | succ n=>exact ZMod.val_neg_one n
  exact ⟨z,ran,val ▸ out,keep⟩

/-- Use the cached minus-one value dst negate a pivot-column scalar in the
same fixed-width arithmetic as the Gaussian sweep, including the zero
case. Starting with a zero residue uses exactly one modular MAC. -/
theorem column_negative (P : Program) (pc q negAddr col out tmp mod w L stop B : ℕ) [Fact q.Prime]
    (a:ZMod q) (m:Memory) (loc:Occurs P pc coefficientUpdate)
    (lay:CoefficientLayout negAddr col out tmp mod w L stop B)
    (ctrl:CoefficientControls m negAddr col out tmp mod w)
    (cached:NaturalWord m negAddr w (-1:ZMod q).val) (value:NaturalWord m col (2*w) a.val)
    (clear:NaturalWord m out (2*w) 0) (modulus:NaturalWord m mod w q)
    (fit:2*q≤2^w) (heap:BinaryHeap stop m) (safe:StoreBound B m):
    ∃z, BoundedPath P ⟨pc,m⟩ ⟨pc+137,z⟩ (coefficientTicks w) B ∧ NaturalWord z out (2*w) (-a).val ∧
      BinaryHeap stop z ∧ ∀ j, Away j out tmp w → z j=m j := by
  have qp:0<q:=(Fact.out : q.Prime).pos
  obtain ⟨z,p,r,h,f⟩:=coefficient_update_run P pc negAddr col out tmp mod w L stop B m (-1:ZMod q).val
    a.val 0 q loc lay ctrl cached value clear modulus qp fit (ZMod.val_lt _) (ZMod.val_lt _) qp heap safe
  have neg : (0+(-1:ZMod q).val*a.val)%q=(-a).val:=by rw [Nat.zero_add,←ZMod.val_mul,neg_one_mul]
  exact ⟨z,p,neg ▸ r,h,fun j keep=>f j keep.1 keep.2.1 keep.2.2⟩
end ANTLocal.Ch15.SEDLElim
