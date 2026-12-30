/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BitRoutine

/-! Emit both inequalities defining a row graph. The first copy of the input
is negated between two constants. The second copy is left unchanged. -/
namespace FlatnessBits.GraphRows
open Binary Polynomial
open ProgramChain (Steps step stop join)

/-- At PC 8 an empty magnitude frame distinguishes zero from positive
numerators. PCs 12 and 18 copy the magnitude and denominator frames. -/
def code : Program :=
  [.emit false 1, .emit true 2, .emit true 3, .emit false 4,
   .emit true 5, .emit true 6, .emit false 7,
   .pop false 24 8 9, .pop false 32 10 11,
   .emit false 12, .emit false 13, .emit true 14,
   .pop false 32 13 14, .emit false 18, .emit true 15,
   .pop false 32 16 17, .emit false 12, .emit true 12,
   .pop false 32 19 20, .emit false 7, .emit true 21,
   .pop false 32 22 23, .emit false 18, .emit true 18,
   .emit true 25, .emit true 26, .emit true 27, .emit false 28,
   .emit true 29, .emit true 30, .emit false 31, .halt]

private theorem copyFrame (den : Bool) (xs tail acc : Bits) :
    Steps code ⟨if den then 18 else 12,frame xs ++ tail,[],acc⟩
      ⟨if den then 7 else 18,tail,[],(frame xs).reverse ++ acc⟩
      (2 * (frame xs).length) := by
  induction xs generalizing acc with
  | nil =>
    cases den
    · exact step (i := .pop false 32 13 14) rfl rfl (step (i := .emit false 18) rfl rfl stop)
    · exact step (i := .pop false 32 19 20) rfl rfl (step (i := .emit false 7) rfl rfl stop)
  | cons b xs ih =>
    simp only [frame,List.length_cons,List.cons_append,List.reverse_cons,List.append_assoc]
    rw [show 2 * ((frame xs).length + 1 + 1) = 2 * (frame xs).length + 1 + 1 + 1 + 1 by omega]
    cases den
    · refine step (i := .pop false 32 13 14) rfl rfl ?_
      refine step (i := .emit true 15) rfl rfl ?_
      cases b
      · refine step (i := .pop false 32 16 17) rfl rfl ?_
        exact step (i := .emit false 12) rfl rfl (ih (false::true::acc))
      · refine step (i := .pop false 32 16 17) rfl rfl ?_
        exact step (i := .emit true 12) rfl rfl (ih (true::true::acc))
    · refine step (i := .pop false 32 19 20) rfl rfl ?_
      refine step (i := .emit true 21) rfl rfl ?_
      cases b
      · refine step (i := .pop false 32 22 23) rfl rfl ?_
        exact step (i := .emit false 18) rfl rfl (ih (false::true::acc))
      · refine step (i := .pop false 32 22 23) rfl rfl ?_
        exact step (i := .emit true 18) rfl rfl (ih (true::true::acc))

private theorem numerator (z : ℤ) (tail acc : Bits) :
    Steps code ⟨7,integer z ++ tail,[],acc⟩ ⟨18,tail,[],(integer (-z)).reverse ++ acc⟩
      (2 * (integer z).length) := by
  simp only [integer,Int.natAbs_neg,FramePair.natural_frame,List.cons_append,List.length_cons,
    List.reverse_cons,List.append_assoc]
  rcases lt_trichotomy z 0 with h | h | h
  · rw [decide_eq_true h, decide_eq_false (show ¬ -z < 0 by omega)]
    rw [show 2 * ((frame z.natAbs.bits).length + 1) =
        2 * (frame z.natAbs.bits).length + 1 + 1 by omega]
    refine step (i := .pop false 24 8 9) rfl rfl ?_
    exact step (i := .emit false 12) rfl rfl (copyFrame false _ tail (false::acc))
  · subst z
    refine step (i := .pop false 24 8 9) rfl rfl ?_
    refine step (i := .pop false 32 10 11) rfl rfl ?_
    exact step (i := .emit false 13) rfl rfl (step (i := .emit false 18) rfl rfl stop)
  · rw [decide_eq_false (not_lt.mpr h.le),decide_eq_true (show -z < 0 by omega)]
    cases hb : z.natAbs.bits with
    | nil =>
      have ht := Nat.size_pos.mpr (show 0 < z.natAbs by omega)
      rw [← Nat.size_eq_bits_len,hb] at ht
      exact absurd ht (by decide)
    | cons b xs =>
      simp only [frame,List.cons_append,List.length_cons,List.reverse_cons,List.append_assoc]
      rw [show 2 * ((frame xs).length + 1 + 1 + 1) =
          2 * (frame xs).length + 1 + 1 + 1 + 1 + 1 + 1 by omega]
      refine step (i := .pop false 24 8 9) rfl rfl ?_
      refine step (i := .pop false 32 10 11) rfl rfl ?_
      refine step (i := .emit true 14) rfl rfl ?_
      refine step (i := .emit true 15) rfl rfl ?_
      cases b
      · refine step (i := .pop false 32 16 17) rfl rfl ?_
        exact step (i := .emit false 12) rfl rfl (copyFrame false xs tail (false::true::true::acc))
      · refine step (i := .pop false 32 16 17) rfl rfl ?_
        exact step (i := .emit true 12) rfl rfl (copyFrame false xs tail (true::true::true::acc))

private theorem entry (q : ℚ) (tail acc : Bits) :
    Steps code ⟨7,rational q ++ tail,[],acc⟩ ⟨7,tail,[],(rational (-q)).reverse ++ acc⟩
      (2 * (rational q).length) := by
  simp only [rational,Rat.num_neg_eq_neg_num,Rat.den_neg_eq_den,List.length_append,Nat.mul_add,
    List.reverse_append,List.append_assoc,FramePair.natural_frame]
  exact join (numerator q.num (frame q.den.bits ++ tail) acc)
    (copyFrame true q.den.bits tail ((integer (-q.num)).reverse ++ acc))

private theorem scan (xs : List ℚ) (acc : Bits) :
    Steps code ⟨7,xs.flatMap rational,[],acc⟩
      ⟨7,[],[],(xs.flatMap (fun q ↦ rational (-q))).reverse ++ acc⟩
      (2 * (xs.flatMap rational).length) := by
  induction xs generalizing acc with
  | nil => exact stop
  | cons q xs ih =>
    simp only [List.flatMap_cons,List.length_append,Nat.mul_add,List.reverse_append,List.append_assoc]
    exact join (entry q (xs.flatMap rational) acc) (ih ((rational (-q)).reverse ++ acc))

private theorem finish (acc : Bits) :
    execute code 9 ⟨7,[],[],acc⟩ = some (acc.reverse ++ rational (-1),9) := by
  change some (([false,true,true,false,true,true,true] ++ acc).reverse,9) =
    some (acc.reverse ++ rational (-1),9)
  rw [List.reverse_append]
  rfl

private theorem start (xs : Bits) :
    Steps code ⟨0,xs,[],[]⟩ ⟨7,xs,[],(rational 1).reverse⟩ 7 := by
  refine step (i := .emit false 1) rfl rfl ?_
  refine step (i := .emit true 2) rfl rfl ?_
  refine step (i := .emit true 3) rfl rfl ?_
  refine step (i := .emit false 4) rfl rfl ?_
  refine step (i := .emit true 5) rfl rfl ?_
  refine step (i := .emit true 6) rfl rfl ?_
  exact step (i := .emit false 7) rfl rfl stop

def work : BitRoutine := ⟨code,fun n ↦ 2*n+16,⟨2*X+16,fun n ↦ by simp⟩⟩

theorem execution (xs : List ℚ) :
    run code (xs.flatMap rational) (2 * (xs.flatMap rational).length + 16) =
      some (rational 1 ++ xs.flatMap (fun q ↦ rational (-q)) ++ rational (-1),
        2 * (xs.flatMap rational).length + 16) := by
  have h := join (start (xs.flatMap rational)) (scan xs (rational 1).reverse) (finish _)
  rw [List.reverse_append,List.reverse_reverse,List.reverse_reverse,
    show 9 + (7 + 2 * (xs.flatMap rational).length) = 2 * (xs.flatMap rational).length + 16
      by omega] at h
  exact h

/-- The same finite program works in every dimension, including zero. -/
def routine (_n : ℕ) : BitRoutine := BitRoutine.seq BitRoutine.duplicate (BitRoutine.head false work)

theorem emits {n : ℕ} (v : Fin n → ℚ) :
    (routine n).Emits (rationals v)
      (rationals (Fin.cons (1:ℚ) (fun j ↦ -v j)) ++ rationals (Fin.cons (-1:ℚ) v)) := by
  have hw : work.Emits (rationals v)
      (rational 1 ++ (List.ofFn v).flatMap (fun q ↦ rational (-q)) ++ rational (-1)) :=
    ⟨_, execution (List.ofFn v)⟩
  have h := BitRoutine.chain (BitRoutine.dup (rationals v)) (BitRoutine.first false (rationals v) hw)
  have he : List.ofFn (fun j ↦ -v j) = (List.ofFn v).map Neg.neg := by
    rw [List.map_ofFn]; rfl
  simp only [rationals,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,List.flatMap_cons,he,
    List.flatMap_map,List.append_assoc]
  simpa only [FrameMachine.output, Bool.false_eq_true, ↓reduceIte, rationals,List.append_assoc]
    using h


/-- Fuel bound for the entire composite, including duplication and framing. -/
theorem fuel (n l : ℕ) : (routine n).fuel l = 576*l^2 + 800*l + 344 := by
  simp only [routine, BitRoutine.seq, BitRoutine.duplicate, BitRoutine.head, work,
    ProgramChain.allowance]
  ring

end FlatnessBits.GraphRows
