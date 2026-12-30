/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_AxisReadCost
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_TrialTransport

/-! Uniform rational summation. The expression indexing the proof tracks
the original summands, while the machine stores a single reduced value. -/
namespace FlatnessBits.AxisSum
open Binary BitRoutine GraphJoin FieldOps FieldBranch FractionExpr Polynomial
open MatrixCommit (copyBits copy_spec)
open TrialTransport (plus added)
open DescentPacket (framed)
attribute [local irreducible] TrialTransport.plus

def tape (xs : List ℚ) := xs.flatMap (frame ∘ rational)
def state (u : ℚ) (xs : List ℚ) := frame (rational u) ++ tape xs
def nextState := RowDigit.combine (plus peek (drop.seq peek)) (drop.seq drop)
def move := PortBatch.guard.seq (branch (tag false peek) (tag true nextState))

theorem more (u v : ℚ) (xs : List ℚ) :
    move.Emits (state u (v::xs)) (true :: state (u + v) xs) := by
  have h := PortBatch.checked (rational u) (tape (v::xs))
  have e : (!(tape (v::xs)).isEmpty) = true := by
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.isEmpty_eq_false_iff, ne_eq]
    intro h0
    have ht := congrArg List.length h0
    simp only [tape,List.flatMap_cons,Function.comp_apply,List.length_append,
      SystemFrames.frame_length,List.length_nil] at ht
    omega
  rw [e] at h
  refine chain h (selected _ _ true (tagged true ?_))
  exact concat (chain (added (peeked _ _) (chain (dropped _ _) (peeked _ _))) (framed _))
    (chain (dropped _ _) (dropped _ _))

theorem done (u : ℚ) : move.Emits (state u []) (false :: rational u) :=
  chain (PortBatch.checked _ []) (selected _ _ false (tagged false (peeked _ _)))

def width (l : ℕ) := 16 * l + 35

theorem fits (e : Expr) (xs : List ℚ) {l : ℕ}
    (h : weight e + 2 * (tape xs).length ≤ 2 * l + 4) :
    (state (val e) xs).length ≤ width l := by
  have := VertexLength.reduced_size e
  rw [state,List.length_append,SystemFrames.frame_length,rational_length,width]
  omega

theorem path (e : Expr) (xs : List ℚ) {l : ℕ}
    (h : weight e + 2 * (tape xs).length ≤ 2 * l + 4) :
    RowLoop.Path move (width l) xs.length (state (val e) xs) (state (val e + xs.sum) []) ∧
    (state (val e + xs.sum) []).length ≤ width l := by
  induction xs generalizing e with
  | nil => rw [List.sum_nil,add_zero]; exact ⟨RowLoop.zero _ _ _,fits _ _ h⟩
  | cons v xs ih =>
    have he : weight (.add e (.lit v)) + 2 * (tape xs).length ≤ 2 * l + 4 := by
      simp only [tape,List.flatMap_cons,Function.comp_apply,List.length_append,
        SystemFrames.frame_length,rational_length,weight] at h ⊢
      omega
    obtain ⟨p,q⟩ := ih _ he
    rw [List.length_cons,Nat.add_comm,List.sum_cons,← add_assoc]
    exact ⟨RowLoop.join (RowLoop.one (more _ _ _) (fits e _ h)) p,q⟩

def bound (l : ℕ) := (l + 1) * move.fuel (width l)

theorem poly : ∃ p : Polynomial ℕ, ∀ l, p.eval l = bound l := by
  obtain ⟨p,hp⟩ := move.polynomial
  exact ⟨(X + 1) * p.comp (16 * X + 35),fun l => by
    simp only [bound,width,eval_mul,eval_add,eval_one,eval_X,eval_ofNat,eval_comp,hp]⟩

def machine := Iterate.routine move.code bound poly

theorem finish (u : ℚ) (xs : List ℚ) :
    machine.Emits (state u xs) (rational (u + xs.sum)) := by
  let l := (state u xs).length
  have hw : weight (.lit u) + 2 * (tape xs).length ≤ 2 * l + 4 := by
    simp only [l,state,List.length_append,SystemFrames.frame_length,rational_length,weight]
    omega
  have hn : xs.length ≤ l := by
    have hc : xs.length ≤ (tape xs).length := by
      clear hw l
      induction xs with
      | nil => exact Nat.zero_le _
      | cons x xs ih =>
        simp only [tape,List.flatMap_cons,Function.comp_apply,List.length_append,
          SystemFrames.frame_length,List.length_cons] at *
        omega
    unfold l state
    rw [List.length_append]
    exact hc.trans (Nat.le_add_left _ _)
  obtain ⟨p,h⟩ := path _ _ hw
  obtain ⟨_,ht,hb⟩ := RowLoop.price (done _) h
  obtain ⟨_,ht',hb'⟩ := p (.last ht)
  apply Iterate.emits move.code poly ht'
  rw [bound,add_mul,one_mul]
  exact hb'.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hn) hb)

def routine := (RowDigit.combine (VertexQuotient.literal 0) copyBits).seq machine

theorem summed (xs : List ℚ) : routine.Emits (tape xs) (rational xs.sum) := by
  have h := finish 0 xs
  rw [zero_add] at h
  exact chain (concat (chain (VertexQuotient.constantQ _ _) (framed _)) (copy_spec _)) h

end FlatnessBits.AxisSum
