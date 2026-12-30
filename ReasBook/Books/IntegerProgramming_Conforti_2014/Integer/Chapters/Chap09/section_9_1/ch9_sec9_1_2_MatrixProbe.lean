/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_OperandPad

/-! Copy a signed field to the output, marking each bit for a frame.
Save the consumed prefix on the other stack and restore it for the next read. -/
namespace FlatnessBits.MatrixProbe
open Stream SwapField

def tags (xs : Bits) := xs.flatMap (fun b ↦ [true,b])
theorem tags_append (x y : Bits) : tags (x ++ y) = tags x ++ tags y := List.flatMap_append

def mark : Block := fun k ↦
  [.pop false (k+7) (k+1) (k+4),.emit true (k+2),.emit false (k+3),.push true false (k+7),
   .emit true (k+5),.emit true (k+6),.push true true (k+7)]

def digits : Block := fun k ↦
  [.pop false (k+14) (k+1) (k+4),.emit true (k+2),.emit false (k+3),.push true false (k+14),
   .emit true (k+5),.emit true (k+6),.push true true (k+7),
   .pop false (k+14) (k+8) (k+11),.emit true (k+9),.emit false (k+10),.push true false k,
   .emit true (k+12),.emit true (k+13),.push true true k]

theorem bit (b : Bool) (r : Bits) : Pass mark [b] r (b::r) [true,b] 4 := by
  intro pre post tail acc out fuel cost p h
  cases b <;> simp [p,SwapField.state,mark,List.append_assoc,execute,advance] at h ⊢ <;>
    rw [h] <;> rfl

theorem nat (n : ℕ) (r : Bits) :
    Pass digits (natural n) r ((natural n).reverse ++ r)
      (tags (natural n)) (4*(natural n).length) := by
  induction n using Nat.binaryRec' generalizing r with
  | zero =>
    intro pre post tail acc out fuel cost p h
    simp [natural,tags,p,SwapField.state,digits,List.append_assoc,execute,advance] at h ⊢
    rw [h]; rfl
  | bit b n hb ih =>
    rw [show natural (Nat.bit b n) = true :: b :: natural n by
      simp [natural, Nat.bits_append_bit n b hb]]
    intro pre post tail acc out fuel cost p h
    have e := ih (b::true::r) pre post tail (acc ++ [true,true,true,b]) out fuel cost (by
      simpa [p,tags,List.reverse_cons,List.append_assoc] using h)
    have ar (k : ℕ) : k + 4*((natural n).length+1+1) = k + 4*(natural n).length + 8 := by omega
    rw [List.length_cons,List.length_cons,ar,ar]
    cases b <;> simp [p,SwapField.state,digits,List.append_assoc,execute,advance] at e ⊢
    all_goals rw [e]; rfl

def marked := mark ⊙ₛ digits

theorem copy (z : ℤ) (r : Bits) :
    Pass marked (integer z) r ((integer z).reverse ++ r)
      (tags (integer z)) (4*(integer z).length) := by
  simpa [marked,tags,integer,List.reverse_cons,Nat.mul_add,Nat.add_comm] using
    (bit (decide (z < 0)) r).seq (nat z.natAbs _)

def scan : ℕ → Block
  | 0 => marked
  | i+1 => save ⊙ₛ scan i

theorem scan_spec (xs : List ℤ) (z : ℤ) (r : Bits) :
    let w := xs.flatMap integer
    Pass (scan xs.length) (w ++ integer z) r ((w ++ integer z).reverse ++ r)
      (tags (integer z)) (2*w.length+4*(integer z).length) := by
  induction xs generalizing r with
  | nil => simpa [scan] using copy z r
  | cons a as ih =>
    have h := (OperandPad.save_more a r).seq (ih _)
    simp only [scan,List.flatMap_cons,List.append_assoc,List.length_append,
      List.reverse_append,List.nil_append,Nat.mul_add,Nat.add_assoc] at h ⊢
    exact h

def Keep (f : Block) (xs y : Bits) (t : ℕ) : Prop :=
  ∀ (pre post : Program) (acc out : Bits) (fuel cost : ℕ),
    let p := pre ++ f pre.length ++ post
    execute p fuel (SwapField.state (pre.length + (f pre.length).length) xs [] (acc ++ y)) =
        some (out,cost) →
      execute p (fuel+t) (SwapField.state pre.length xs [] acc) = some (out,cost+t)

theorem keep {f : Block} {x y : Bits} {t : ℕ}
    (h : Pass f x [] x.reverse y t) (tail : Bits) :
    Keep (f ⊙ₛ SwapField.restore) (x ++ tail) y (t+(2*x.length+1)) := by
  intro pre post acc out fuel cost p he
  have hs : ∀ k, (SwapField.restore k).length = 3 := fun _ ↦ rfl
  have e := restored (pre ++ f pre.length) post x.reverse tail (acc ++ y) out fuel cost
    (by simpa only [p,seqB,hs,List.append_assoc,List.length_append,List.reverse_reverse,
      Nat.add_assoc] using he)
  have hd := h pre (SwapField.restore (pre.length + (f pre.length).length) ++ post)
    tail acc out (fuel+(2*x.length+1)) (cost+(2*x.length+1))
    (by simpa only [List.length_reverse,List.length_append,List.append_assoc] using e)
  rw [Nat.add_comm t]
  simpa only [p,seqB,List.append_assoc,Nat.add_assoc] using hd

def field (n : ℕ) := scan n ⊙ₛ SwapField.restore

theorem field_spec (before : List ℤ) (z : ℤ) (tail : Bits) :
    let w := before.flatMap integer
    Keep (field before.length) ((w ++ integer z) ++ tail) (tags (integer z))
      (4*w.length + 6*(integer z).length + 1) := by
  have h := scan_spec before z []
  simp only [List.append_nil] at h
  have e := keep h tail
  rw [List.length_append] at e
  dsimp only
  rw [show 4*(before.flatMap integer).length + 6*(integer z).length + 1 =
    2*(before.flatMap integer).length+4*(integer z).length+
      (2*((before.flatMap integer).length+(integer z).length)+1) by omega]
  exact e

end FlatnessBits.MatrixProbe
namespace FlatnessBits.MatrixProbe
open Stream

def Bounded (f : Block) (xs y : Bits) (limit : ℕ) :=
  ∃ t, Keep f xs y t ∧ t ≤ limit

variable {f g : Block} {xs y z : Bits} {t u : ℕ}

theorem Keep.seq (hf : Keep f xs y t) (hg : Keep g xs z u) :
    Keep (f ⊙ₛ g) xs (y ++ z) (t+u) := by
  intro pre post acc out fuel cost p h
  have h₂ := hg (pre ++ f pre.length) post (acc ++ y) out fuel cost
  have h₁ := hf pre (g (pre.length + (f pre.length).length) ++ post) acc out
    (fuel + u) (cost + u)
  simp only [p,seqB,List.length_append,List.append_assoc,Nat.add_assoc] at *
  rw [Nat.add_comm t u]
  exact h₁ (h₂ h)

theorem Bounded.seq (hf : Bounded f xs y t) (hg : Bounded g xs z u) :
    Bounded (f ⊙ₛ g) xs (y ++ z) (t+u) := by
  obtain ⟨i,hi,ht⟩ := hf
  obtain ⟨j,hj,hu⟩ := hg
  exact ⟨_,hi.seq hj,Nat.add_le_add ht hu⟩

theorem Bounded.mono (h : Bounded f xs y t) (le : t ≤ u) :
    Bounded f xs y u := by
  obtain ⟨v,hv,hb⟩ := h
  exact ⟨v,hv,hb.trans le⟩

theorem Bounded.finish (h : Bounded f xs y t) :
    ∃ c, run (program f) xs (1+t) = some (y,c) ∧ c ≤ 1+t := by
  obtain ⟨c,hc,hb⟩ := h
  have r := hc [] [.halt] [] y 1 1 (by simp [SwapField.state,execute,advance])
  have hr : run (program f) xs (1+c) = some (y,1+c) := by
    simpa [run,program,SwapField.state] using r
  exact ⟨_,run_mono hr (by omega),by omega⟩

theorem stamp (b : Bool) (xs : Bits) : Bounded (emitBit b) xs [b] 1 := by
  refine ⟨1,?_,le_rfl⟩
  intro pre post acc out fuel cost p he
  simp [p,SwapField.state,emitBit,List.append_assoc,execute,advance] at he ⊢
  rw [he]; rfl

theorem found {i : ℕ} {z : ℤ} (h : ∃ (l : List ℤ) (tail : Bits),
    l.length = i ∧ xs = (l.flatMap integer ++ integer z) ++ tail) :
    Bounded (field i) xs (tags (integer z)) (6*xs.length+1) := by
  obtain ⟨l,tail,rfl,rfl⟩ := h
  refine ⟨_,field_spec l z tail,?_⟩
  simp only [List.length_append]
  omega

def blocks {α : Type} (g : α → Block) : List α → Block
  | [] => nilB
  | i::is => g i ⊙ₛ blocks g is

theorem grouped {α : Type} (g : α → Block) (v : α → Bits) (l : List α)
    (h : ∀ i, Bounded (g i) xs (v i) t) :
    Bounded (blocks g l) xs (l.flatMap v) (l.length*t) := by
  induction l with
  | nil =>
    refine ⟨0,?_,Nat.zero_le _⟩
    intro pre post acc out fuel cost p he
    simpa [p,blocks,nilB] using he
  | cons i is ih =>
    rw [blocks,List.flatMap_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact (h i).seq ih

theorem field_size (i pc : ℕ) : (field i pc).length = 9*i+24 := by
  have h (k j : ℕ) : (scan k j).length = 9*k+21 := by
    induction k generalizing j with
    | zero => rfl
    | succ k ih =>
      rw [scan,seqB,List.length_append,ih,show (SwapField.save j).length = 9 from rfl]
      omega
  rw [field,seqB,List.length_append,h]
  rfl

theorem block_size {α : Type} {g : α → Block} (l : List α) {n : ℕ}
    (h : ∀ i j, (g i j).length ≤ n) (j : ℕ) :
    (blocks g l j).length ≤ l.length*n := by
  induction l generalizing j with
  | nil => exact Nat.zero_le _
  | cons i is ih =>
    rw [blocks,seqB,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm (is.length*n) n]
    exact Nat.add_le_add (h i _) (ih _)

end FlatnessBits.MatrixProbe
