/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_TableOutput
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PairPadding

/-! A finite, single-pass converter from canonical self-delimiting
rationals to individually framed, variable-width binary records. -/
namespace FlatnessBits.ReadRecord
open Binary
open PairPadding (tags)
open ProgramChain (Steps step stop join)

def code : Program :=
  [.pop false 28 1 2,
   .pop false 28 16 4, .pop false 28 16 7, .pop false 28 19 10,
   .emit true 5, .emit true 6, .emit true 13,
   .emit true 8, .emit true 9, .emit true 14,
   .emit true 11, .emit true 12, .emit true 15,
   .pop false 28 29 30, .pop false 28 31 32, .pop false 28 32 33,
   .emit true 17, .emit true 18, .emit true 34,
   .emit true 20, .emit true 21, .emit true 35,
   .pop false 28 23 24, .emit false 0, .emit true 25, .pop false 28 26 27,
   .emit false 22, .emit true 22, .halt,
   .emit false 1, .emit true 1, .emit false 2, .emit true 3, .emit false 3,
   .emit false 36, .emit true 36, .emit true 37, .emit false 22]

private inductive Mode where
  | pos | neg | flip

private def pc : Mode → ℕ
  | .pos => 1
  | .neg => 2
  | .flip => 3

private def value (m : Mode) (n : ℕ) : ℤ :=
  match m with
  | .pos => n
  | .neg => -(n : ℤ)
  | .flip => -(n : ℤ) - 1

private def next : Mode → Bool → Mode
  | .neg, true => .flip
  | m, _ => m

private theorem digit (m : Mode) (b : Bool) (n : ℕ) :
    value m (Nat.bit b n) / 2 = value (next m b) n ∧
    low (value m (Nat.bit b n)) = (match m with | .flip => !b | _ => b) := by
  cases m <;> cases b <;> simp [low,value,Nat.bit,next] <;> omega

private def tick (r : Option (Bits × ℕ)) : Option (Bits × ℕ) := do
  let a ← r
  return (a.1,a.2+1)

private theorem read_one (m : Mode) (b : Bool) (n : ℕ) (tail acc : Bits) :
    Steps code ⟨pc m,true::b::tail,[],acc⟩
      ⟨pc (next m b),tail,[],low (value m (Nat.bit b n))::true::true::true::acc⟩ 6 := by
  intro f c o h
  have he : execute code (f+6) ⟨pc m,true::b::tail,[],acc⟩ =
      tick (tick (tick (tick (tick (tick (execute code f
        ⟨pc (next m b),tail,[],low (value m (Nat.bit b n))::true::true::true::acc⟩)))))) := by
    rw [(digit m b n).2]
    cases m <;> cases b <;> rfl
  rw [he,h]
  rfl

private theorem digits (m : Mode) (n : ℕ) (tail acc : Bits) :
    Steps code ⟨pc m,natural n ++ tail,[],acc⟩
      ⟨22,tail,[],(tags (frame (word (n.size+1) (value m n)))).reverse ++ acc⟩
      (6*n.size+7) := by
  induction n using Nat.binaryRec' generalizing m acc with
  | zero =>
    intro f c o h
    have he : execute code (f+7) ⟨pc m,natural 0 ++ tail,[],acc⟩ =
        tick (tick (tick (tick (tick (tick (tick (execute code f
          ⟨22,tail,[],(tags (frame (word (0+1) (value m 0)))).reverse ++ acc⟩))))))) := by
      cases m <;> rfl
    simp only [Nat.size_zero,Nat.mul_zero,Nat.zero_add] at h ⊢
    rw [he,h]
    rfl
  | bit b n h ih =>
    have hs : (Nat.bit b n).size = n.size+1 := by
      rw [← Nat.size_eq_bits_len,Nat.bits_append_bit n b h,List.length_cons,Nat.size_eq_bits_len]
    have hn : natural (Nat.bit b n) = true::b::natural n := by
      simp [natural,Nat.bits_append_bit n b h]
    have ht (d : Bool) (w : Bits) : tags (frame (d::w)) = true::true::true::d::tags (frame w) := rfl
    rw [hs,hn,word,(digit m b n).1,ht,show 6*(n.size+1)+7 = 6+(6*n.size+7) by omega]
    simp only [List.cons_append,List.reverse_cons,List.append_assoc]
    exact join (read_one m b n _ _) (ih _ _)

theorem numerator (z : ℤ) (tail acc : Bits) :
    Steps code ⟨0,integer z ++ tail,[],acc⟩
      ⟨22,tail,[],(tags (frame (word (EncodingSize.integer z) z))).reverse ++ acc⟩
      (6*z.natAbs.size+8) := by
  let m : Mode := if z < 0 then .neg else .pos
  have hv : value m z.natAbs = z := by
    by_cases hz : z < 0
    · simp [m,hz,value,abs_of_neg hz]
    · simp [m,hz,value,abs_of_nonneg (le_of_not_gt hz)]
  have h := digits m z.natAbs tail acc
  rw [hv] at h
  rw [EncodingSize.integer_eq,integer,List.cons_append]
  have hp : pc m = if decide (z < 0) then 2 else 1 := by
    by_cases hz : z < 0 <;> simp [m,hz,pc]
  rw [hp] at h
  cases hb : decide (z < 0) <;> rw [hb] at h <;> exact step (i := .pop false 28 1 2) rfl rfl h

theorem denominator (xs tail acc : Bits) :
    Steps code ⟨22,frame xs ++ tail,[],acc⟩
      ⟨0,tail,[],(frame xs).reverse ++ acc⟩ (4*xs.length+2) := by
  induction xs generalizing acc with
  | nil =>
    refine step (i := .pop false 28 23 24) rfl rfl ?_
    exact step (i := .emit false 0) rfl rfl stop
  | cons b xs ih =>
    rw [List.length_cons,show 4*(xs.length+1)+2 = 4*xs.length+2+4 by omega,frame]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    have hs : Steps code ⟨22,(true::b::frame xs) ++ tail,[],acc⟩
        ⟨22,frame xs ++ tail,[],b::true::acc⟩ 4 := by
      intro f c o h
      have he : execute code (f+4) ⟨22,(true::b::frame xs) ++ tail,[],acc⟩ =
          tick (tick (tick (tick (execute code f ⟨22,frame xs ++ tail,[],b::true::acc⟩)))) := by
        cases b <;> rfl
      rw [he,h]
      rfl
    rw [Nat.add_comm (4*xs.length+2) 4]
    exact join hs (ih _)

end FlatnessBits.ReadRecord
