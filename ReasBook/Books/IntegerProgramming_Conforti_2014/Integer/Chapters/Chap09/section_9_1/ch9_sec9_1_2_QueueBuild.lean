/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueueFields

/-! Concatenate variable-length records by executing the two-stack
writer at each boundary. A nonempty encoding per entry lets the
encoded length bound the number of such calls. -/
namespace FlatnessBits.QueueBuild
open Polynomial QueueFields
variable {α : Type} {p q : Polynomial ℕ}

def Writes (w : Output) (xs : Bits) (p : Polynomial ℕ) : Prop :=
  ∃ t, w = (xs,t) ∧ t ≤ p.eval xs.length

noncomputable def pair (p q : Polynomial ℕ) := p + q + (2*X+3)

theorem combine {a b : Output} {x y : Bits} (ha : Writes a x p) (hb : Writes b y q) :
    Writes (cat a b) (x ++ y) (pair p q) := by
  obtain ⟨s,rfl,hs⟩ := ha
  obtain ⟨t,rfl,ht⟩ := hb
  refine ⟨_,cat_spec x y s t,?_⟩
  rw [pair,List.length_append,eval_add,eval_add,eval_add,eval_mul,eval_ofNat,eval_X,eval_ofNat]
  exact Nat.add_le_add (Nat.add_le_add (hs.trans (evalMono p (Nat.le_add_right _ _)))
    (ht.trans (evalMono q (Nat.le_add_left _ _)))) le_rfl

def collect (emit : α → Output) : List α → Output
  | [] => RoutineRun.attach [] []
  | a :: rest => cat (emit a) (collect emit rest)

noncomputable def limit (p : Polynomial ℕ) := X * (p + (2*X + 3)) + 2

theorem each (emit : α → Output) (enc : α → Bits) (h : ∀ a, Writes (emit a) (enc a) p)
    (xs : List α) :
    ∃ t, collect emit xs = (xs.flatMap enc,t) ∧
      t ≤ xs.length * (p.eval (xs.flatMap enc).length + (2*(xs.flatMap enc).length+3)) + 2 := by
  induction xs with
  | nil => exact ⟨2,by simp [collect,RoutineRun.attached],by simp⟩
  | cons a xs ih =>
    obtain ⟨t,ht,bt⟩ := h a
    obtain ⟨u,hu,bu⟩ := ih
    rw [collect,ht,hu,List.flatMap_cons]
    refine ⟨_,cat_spec _ _ _ _,?_⟩
    rw [List.length_append,List.length_cons,Nat.succ_mul xs.length]
    have h₁ := bt.trans (evalMono p (Nat.le_add_right _ (xs.flatMap enc).length))
    have h₂ := Nat.mul_le_mul_left xs.length (Nat.add_le_add
      (evalMono p (Nat.le_add_left (xs.flatMap enc).length (enc a).length))
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2
        (Nat.le_add_left (xs.flatMap enc).length (enc a).length)) 3))
    omega

theorem writes (emit : α → Output) (enc : α → Bits) (h : ∀ a, Writes (emit a) (enc a) p)
    (hne : ∀ a, enc a ≠ []) (xs : List α) :
    Writes (collect emit xs) (xs.flatMap enc) (limit p) := by
  have hn : xs.length ≤ (xs.flatMap enc).length := by
    induction xs with
    | nil => exact le_rfl
    | cons a xs ih =>
      have ha := List.length_pos_of_ne_nil (hne a)
      rw [List.length_cons,List.flatMap_cons,List.length_append]
      omega
  obtain ⟨t,ht,bt⟩ := each emit enc h xs
  refine ⟨t,ht,bt.trans ?_⟩
  simp only [limit,eval_add,eval_mul,eval_X,eval_ofNat]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) _

end FlatnessBits.QueueBuild
