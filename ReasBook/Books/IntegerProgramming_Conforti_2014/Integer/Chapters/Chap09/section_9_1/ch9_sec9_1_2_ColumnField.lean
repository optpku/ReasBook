/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ColumnMachine

/-! Coefficient and row simulation for a fixed table of column choices. -/
namespace FlatnessBits.ColumnMachine
open Binary
open ProgramChain (Steps step stop join)

variable {d : ℕ} (f : ℕ → Bool) (rhs : Bool)

theorem skip {j : ℕ} (hj : j < d) (h : f j = false) (x tail r acc : Bits) :
    Steps (code d f rhs) ⟨addr j,frame x ++ tail,r,acc⟩
      ⟨addr (j+1),tail,r,acc⟩ (frame x).length := by
  have g := fetch d f rhs hj
  rw [h] at g
  have ha : addr (j+1) = addr j + 6 := by unfold addr; omega
  induction x with
  | nil =>
    rw [ha]
    exact step (g 0 (by decide)) rfl stop
  | cons b x ih =>
    rw [frame,List.length_cons,List.length_cons]
    refine step (g 0 (by decide)) rfl ?_
    cases b <;> exact step (g 2 (by decide)) rfl ih

theorem copy {j : ℕ} (hj : j < d) (h : f j = true) (x tail r acc : Bits) :
    Steps (code d f rhs) ⟨addr j,frame x ++ tail,r,acc⟩
      ⟨addr (j+1),tail,r,(frame x).reverse ++ acc⟩ (2*(frame x).length) := by
  have g := fetch d f rhs hj
  rw [h] at g
  induction x generalizing acc with
  | nil =>
    rw [show addr (j+1) = addr j + 6 by unfold addr; omega]
    refine step (g 0 (by decide)) rfl ?_
    exact step (g 5 (by decide)) rfl stop
  | cons b x ih =>
    rw [frame,List.length_cons,List.length_cons,
      show 2*((frame x).length+1+1) = 2*(frame x).length+4 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    refine step (g 0 (by decide)) rfl ?_
    refine step (g 1 (by decide)) rfl ?_
    cases b <;> refine step (g 2 (by decide)) rfl ?_
    · exact step (g 3 (by decide)) rfl (ih _)
    · exact step (g 4 (by decide)) rfl (ih _)

def select {α : Type} : ℕ → List α → List α
  | _, [] => []
  | j, x::xs => (if f j then [x] else []) ++ select (j+1) xs

variable {α : Type} (get : α → Bits)

def pack (xs : List α) := xs.flatMap (frame ∘ get)

theorem pack_append (xs ys : List α) :
    pack get (xs ++ ys) = pack get xs ++ pack get ys := List.flatMap_append

theorem field {j : ℕ} (hj : j < d) (x : α) (tail r acc : Bits) :
    let v := pack get (if f j then [x] else [])
    Steps (code d f rhs) ⟨addr j,frame (get x) ++ tail,r,acc⟩
      ⟨addr (j+1),tail,r,v.reverse ++ acc⟩ ((frame (get x)).length + v.length) := by
  cases h : f j
  · simpa only [Bool.false_eq_true,if_false,pack,List.flatMap_nil,List.length_nil,
      Nat.add_zero,List.reverse_nil,List.nil_append] using skip f rhs hj h (get x) tail r acc
  · simp only [if_true,pack,List.flatMap_cons,Function.comp_apply,List.flatMap_nil,
      List.append_nil,← two_mul]
    exact copy f rhs hj h _ _ _ _

theorem row (xs : List α) (j : ℕ) (hj : j + xs.length = d) (tail r acc : Bits) :
    let u := pack get xs
    let v := pack get (select f j xs)
    Steps (code d f rhs) ⟨addr j,u ++ tail,r,acc⟩
      ⟨addr d,tail,r,v.reverse ++ acc⟩ (u.length+v.length) := by
  induction xs generalizing j acc with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at hj
    subst j
    exact stop
  | cons x xs ih =>
    rw [List.length_cons] at hj
    have he := join (field f rhs get (j := j) (by omega : j < d) x
      (pack get xs ++ tail) r acc) (ih (j+1) (by omega) _)
    have hp : pack get (x::xs) = frame (get x) ++ pack get xs := rfl
    dsimp only
    rw [hp,select,pack_append,List.reverse_append,List.append_assoc,List.append_assoc,
      List.length_append,List.length_append]
    rw [show (frame (get x)).length + (pack get xs).length +
        ((pack get (if f j then [x] else [])).length + (pack get (select f (j+1) xs)).length) =
        (frame (get x)).length + (pack get (if f j then [x] else [])).length +
        ((pack get xs).length + (pack get (select f (j+1) xs)).length) by omega]
    exact he

theorem shorter (xs : List α) (j : ℕ) :
    (pack get (select f j xs)).length ≤ (pack get xs).length := by
  induction xs generalizing j with
  | nil => exact le_rfl
  | cons x xs ih =>
    have hp : pack get (x::xs) = frame (get x) ++ pack get xs := rfl
    rw [select,pack_append,hp,List.length_append,List.length_append]
    exact Nat.add_le_add (by cases f j <;> simp [pack]) (ih _)

end FlatnessBits.ColumnMachine
