/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_AxisColumn

/-! Fold the framed records of SharpChoice. A tie preserves the earlier
record. Every replacement deletes a whole record, even on a tie. -/
namespace FlatnessBits.AxisMaximum
open Binary BitRoutine FieldOps FieldBranch GraphJoin RowLoop
open SharpChoice (choose taken)
attribute [local irreducible] TrialBits.le
variable {α : Type} (score : α → ℚ) (value : α → Bits)

def record (i : α) := frame (rational (score i)) ++ value i
def tape (xs : List α) := xs.flatMap (frame ∘ record score value)
def pick := choose (TrialBits.le ((drop.seq peek).seq peek) (peek.seq peek)) peek (drop.seq peek)
def shorten := RowDigit.combine pick (drop.seq drop)
def move := PortBatch.guard.seq (branch (tag false (peek.seq drop)) (tag true shorten))

def winner (x y : α) := if score x < score y then y else x

theorem chosen (x y : α) (tail : Bits) :
    pick.Emits (frame (record score value x) ++ (frame (record score value y) ++ tail))
      (record score value (winner score x y)) := by
  have hx := peeked (record score value x) (frame (record score value y) ++ tail)
  have hy := chain (dropped (record score value x) _) (peeked (record score value y) tail)
  have he := taken (TrialBits.compare (chain hy (peeked _ _)) (chain hx (peeked _ _))) hx hy
  by_cases h : score x < score y
  · rw [winner,if_pos h]
    rw [if_neg (by simpa using not_le_of_gt h)] at he
    exact he
  · rw [winner,if_neg h]
    rw [if_pos (by simpa using le_of_not_gt h)] at he
    exact he

theorem more (x y : α) (ys : List α) :
    move.Emits (tape score value (x :: y :: ys))
      (true :: tape score value (winner score x y :: ys)) := by
  have h := PortBatch.checked (record score value x)
    (frame (record score value y) ++ tape score value ys)
  have hn : (!(frame (record score value y) ++ tape score value ys).isEmpty) = true := by
    simp only [Bool.not_eq_eq_eq_not,Bool.not_true,List.isEmpty_eq_false_iff,ne_eq]
    intro e
    have ht := congrArg List.length e
    rw [List.length_append,SystemFrames.frame_length,List.length_nil] at ht
    omega
  rw [hn] at h
  exact chain h (selected _ _ true (tagged true (concat
    (chain (chosen score value x y _) (DescentPacket.framed _))
    (chain (dropped _ _) (dropped _ _)))))

theorem done (x : α) :
    move.Emits (tape score value [x]) (false :: value x) :=
  chain (PortBatch.checked (record score value x) [])
    (selected _ _ false (tagged false (chain (peeked _ _) (dropped _ _))))

theorem decrease (x y : α) (ys : List α) :
    (tape score value (winner score x y :: ys)).length <
      (tape score value (x :: y :: ys)).length := by
  unfold winner
  split <;> simp only [tape,List.flatMap_cons,Function.comp_apply,List.length_append,
    SystemFrames.frame_length] <;> omega

theorem reduce (x y : α) (ys : List α) :
    (x :: y :: ys).argmax score = (winner score x y :: ys).argmax score := by
  simp only [List.argmax,List.foldl_cons,List.argAux,winner]
  split <;> rfl

theorem path (x : α) (xs : List α) {l : ℕ}
    (hl : (tape score value (x :: xs)).length ≤ l) :
    ∃ i, (x :: xs).argmax score = some i ∧
      Path move l xs.length (tape score value (x :: xs)) (tape score value [i]) ∧
      (tape score value [i]).length ≤ l := by
  induction xs generalizing x with
  | nil => exact ⟨x,rfl,RowLoop.zero _ _ _,hl⟩
  | cons y ys ih =>
    obtain ⟨i,hi,hp,hf⟩ := ih _ ((decrease score value x y ys).le.trans hl)
    rw [reduce,List.length_cons,Nat.add_comm]
    exact ⟨i,hi,RowLoop.join (one (more score value x y ys) hl) hp,hf⟩

def routine := machine move

theorem maximum (x : α) (xs : List α) :
    ∃ i, (x :: xs).argmax score = some i ∧
    routine.Emits (tape score value (x :: xs)) (value i) := by
  have h : ∀ ys : List α, ys.length ≤ (tape score value ys).length := by
    intro ys
    induction ys with
    | nil => exact Nat.zero_le _
    | cons a ys ih =>
      simp only [tape,List.length_cons,List.flatMap_cons,Function.comp_apply,
        List.length_append,SystemFrames.frame_length] at ih ⊢
      omega
  have hl := h (x :: xs)
  rw [List.length_cons] at hl
  obtain ⟨i,hi,hp,hf⟩ := path score value x xs (l:=width (tape score value (x :: xs)).length)
    (by unfold width; omega)
  exact ⟨i,hi,commit hp (by omega) hf (done score value i)⟩

end FlatnessBits.AxisMaximum
