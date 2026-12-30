/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FramePair

/-! An ordered product of two bit masks. Each outer bit selects a
pass over the right stack. The framed prefix on the left records exactly
the bits to move back before the next pass. -/
namespace FlatnessBits.BitProduct
open Binary Polynomial
open ProgramChain (Steps step stop join)

def product (x y : Bits) := x.flatMap fun b ↦ y.map fun c ↦ b && c

def code : Program :=
  [.pop false 21 4 1, .pop false 21 2 3, .push true false 0, .push true true 0,
   .pop false 21 5 6, .push false false 7, .push false false 8,
   .pop true 17 9 10, .pop true 17 11 12,
   .emit false 13, .emit false 14, .emit false 15, .emit true 16,
   .push false false 22, .push false true 22, .push false false 23, .push false true 23,
   .pop false 21 4 18, .pop false 21 19 20, .push true false 17, .push true true 17,
   .halt, .push false true 7, .push false true 8]

private theorem load (x y r : Bits) :
    Steps code ⟨0,frame y ++ x,r,[]⟩ ⟨4,x,y.reverse ++ r,[]⟩ (3 * y.length + 1) := by
  induction y generalizing r with
  | nil => exact step (i := .pop false 21 4 1) rfl rfl stop
  | cons b y ih =>
    rw [List.length_cons, show 3*(y.length+1)+1 = 3*y.length+1+3 by omega,
      List.reverse_cons, List.append_assoc, List.singleton_append]
    refine step (i := .pop false 21 4 1) rfl rfl ?_
    refine step (i := .pop false 21 2 3) rfl rfl ?_
    cases b
    · exact step (i := .push true false 0) rfl rfl (ih _)
    · exact step (i := .push true true 0) rfl rfl (ih _)

private def pc (b : Bool) := if b then 8 else 7

private theorem bit (b c : Bool) (x y acc : Bits) :
    Steps code ⟨pc b,x,c::y,acc⟩ ⟨pc b,true::c::x,y,(b && c)::acc⟩ 4 := by
  cases b <;> cases c
  · refine step (i := .pop true 17 9 10) rfl rfl ?_
    refine step (i := .emit false 13) rfl rfl ?_
    refine step (i := .push false false 22) rfl rfl ?_
    exact step (i := .push false true 7) rfl rfl stop
  · refine step (i := .pop true 17 9 10) rfl rfl ?_
    refine step (i := .emit false 14) rfl rfl ?_
    refine step (i := .push false true 22) rfl rfl ?_
    exact step (i := .push false true 7) rfl rfl stop
  · refine step (i := .pop true 17 11 12) rfl rfl ?_
    refine step (i := .emit false 15) rfl rfl ?_
    refine step (i := .push false false 23) rfl rfl ?_
    exact step (i := .push false true 8) rfl rfl stop
  · refine step (i := .pop true 17 11 12) rfl rfl ?_
    refine step (i := .emit true 16) rfl rfl ?_
    refine step (i := .push false true 23) rfl rfl ?_
    exact step (i := .push false true 8) rfl rfl stop

private theorem pass (b : Bool) (x y prev acc : Bits) :
    Steps code ⟨pc b,frame prev ++ x,y,acc⟩
      ⟨17,frame (y.reverse ++ prev) ++ x,[],(y.map fun c ↦ b && c).reverse ++ acc⟩
      (4 * y.length + 1) := by
  induction y generalizing prev acc with
  | nil =>
    cases b
    · exact step (i := .pop true 17 9 10) rfl rfl stop
    · exact step (i := .pop true 17 11 12) rfl rfl stop
  | cons c y ih =>
    simp only [List.length_cons, List.map_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    rw [show 4*(y.length+1)+1 = 4+(4*y.length+1) by omega]
    exact join (bit b c (frame prev ++ x) y acc) (ih (c::prev) ((b && c)::acc))

private theorem restore (x y r acc : Bits) :
    Steps code ⟨17,frame y ++ x,r,acc⟩ ⟨4,x,y.reverse ++ r,acc⟩ (3 * y.length + 1) := by
  induction y generalizing r with
  | nil => exact step (i := .pop false 21 4 18) rfl rfl stop
  | cons b y ih =>
    rw [List.length_cons, show 3*(y.length+1)+1 = 3*y.length+1+3 by omega,
      List.reverse_cons, List.append_assoc, List.singleton_append]
    refine step (i := .pop false 21 4 18) rfl rfl ?_
    refine step (i := .pop false 21 19 20) rfl rfl ?_
    cases b
    · exact step (i := .push true false 17) rfl rfl (ih _)
    · exact step (i := .push true true 17) rfl rfl (ih _)

private theorem row (b : Bool) (x y acc : Bits) :
    Steps code ⟨4,b::x,y,acc⟩
      ⟨4,x,y,(y.map fun c ↦ b && c).reverse ++ acc⟩ (7 * y.length + 4) := by
  have hp := pass b x y [] acc
  rw [List.append_nil] at hp
  have hr := restore x y.reverse [] ((y.map fun c ↦ b && c).reverse ++ acc)
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at hr
  have h := join hp hr
  rw [show 7*y.length+4 = (4*y.length+1+(3*y.length+1))+2 by omega]
  refine step (i := .pop false 21 5 6) rfl rfl ?_
  cases b
  · exact step (i := .push false false 7) rfl rfl h
  · exact step (i := .push false false 8) rfl rfl h

private theorem loop (x y acc : Bits) :
    execute code (2 + x.length * (7*y.length+4)) ⟨4,x,y,acc⟩ =
      some (acc.reverse ++ product x y,2 + x.length * (7*y.length+4)) := by
  induction x generalizing acc with
  | nil =>
    simp only [List.length_nil, zero_mul, add_zero, product, List.flatMap_nil, List.append_nil]
    rfl
  | cons b x ih =>
    have h := row b x y acc (ih _)
    simpa only [List.length_cons, Nat.succ_mul, ← Nat.add_assoc, List.reverse_append,
      List.reverse_reverse, List.append_assoc, product, List.flatMap_cons] using h

def cost (a b : ℕ) := 2 + a * (7*b+4) + (3*b+1)
def fuel (s : ℕ) := cost s s
noncomputable def solver : Solver := ⟨code,2 + X * (7*X+4) + (3*X+1)⟩

theorem fuel_eq (n : ℕ) : solver.bound.eval n = fuel n := by
  simp only [solver,eval_add,eval_mul,eval_X,eval_ofNat,eval_one,fuel,cost]

theorem execution (x y : Bits) :
    run code (frame y.reverse ++ x) (cost x.length y.length) =
      some (product x y,cost x.length y.length) := by
  have h := load x y.reverse []
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at h
  exact h (loop x y [])

theorem produces (x y : Bits) :
    solver.Produces (frame y.reverse ++ x) (product x y) := by
  refine ⟨_,run_mono (execution x y) ?_⟩
  rw [fuel_eq,List.length_append,SignedSum.frame_size,List.length_reverse]
  unfold fuel cost
  gcongr <;> omega

end FlatnessBits.BitProduct
