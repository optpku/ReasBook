/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ColumnFetch

/-! Bound the number of instructions as well as execution time.
All coefficients contributed by fixed arithmetic programs are constants. -/
namespace FlatnessBits.ColumnSize
open Stream MatrixProbe MatrixPackets FractionTape ColumnTape ColumnRun
open BasisTerms (Place)
open Polynomial

theorem index_lt {n : ℕ} (i j : Fin n) : BasisFields.index i j < n*n := by
  have h := Nat.mul_le_mul_right n i.isLt
  rw [Nat.succ_mul] at h
  unfold BasisFields.index
  omega

theorem small_pos {n : ℕ} (c : Cell n) : pos c < n*n := index_lt c.1 c.2

theorem rep {f : Block} {k : ℕ} (h : ∀ j, (f j).length = k) (i pc : ℕ) :
    (repeatB f i pc).length = i*k := by
  induction i generalizing pc with
  | zero => simp [repeatB,nilB]
  | succ i ih => rw [repeatB,seqB,List.length_append,h,ih,Nat.succ_mul,Nat.add_comm]

theorem skip_size (m i pc : ℕ) : (BasisFields.skip m i pc).length = m*9+i*15 := by
  rw [BasisFields.skip,seqB,List.length_append,
    rep (f := SwapField.save) (k := 9) (fun _ ↦ rfl),
    rep (f := BasisFields.passRat) (k := 15) (fun _ ↦ rfl)]

theorem num_size {n : ℕ} (i j : Fin n) (pc : ℕ) :
    (BasisFields.num i j pc).length ≤ 24*(n*n)+24 := by
  rw [BasisFields.num,seqB,List.length_append,seqB,List.length_append,skip_size,
    show ∀ x, (marked x).length = 21 from fun _ ↦ rfl,
    show ∀ x, (SwapField.restore x).length = 3 from fun _ ↦ rfl]
  have := index_lt i j
  omega

theorem den_size {n : ℕ} (i j : Fin n) (pc : ℕ) :
    (BasisFields.den i j pc).length ≤ 24*(n*n)+26 := by
  rw [BasisFields.den,seqB,List.length_append,seqB,List.length_append,seqB,List.length_append,
    skip_size,show ∀ x, (SwapField.save x).length = 9 from fun _ ↦ rfl,
    show ∀ x, (MatrixProbe.digits x).length = 14 from fun _ ↦ rfl,
    show ∀ x, (SwapField.restore x).length = 3 from fun _ ↦ rfl]
  have := index_lt i j
  omega

theorem unit_size {n : ℕ} (c : Place n) (pc : ℕ) :
    (BasisTerms.unit c pc).length ≤ 57*(n*n)+86 := by
  simp only [BasisTerms.unit,seqB,List.length_append,field_size,
    show ∀ x, (BasisTerms.text [true,true,true,false,true,false] x).length = 6 from fun _ ↦ rfl,
    show ∀ x, (BasisTerms.text [false,true,false,true,false] x).length = 5 from fun _ ↦ rfl,
    show ∀ x, (emitBit false x).length = 1 from fun _ ↦ rfl]
  have h := index_lt c.2 c.1.1
  have hn := num_size c.1.2 c.2
  have hd := den_size c.1.2 c.2
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.add_le_add (hn _) (Nat.add_le_add_left (Nat.add_le_add_right (hd _) _) _)) _) _) ?_
  omega

theorem pair_size (i j pc : ℕ) :
    (RawAdd.paired i j pc).length = 9*(i+j)+55 := by
  simp only [RawAdd.paired,seqB,List.length_append,field_size,
    show ∀ x, (BasisTerms.text [true,true,true,false,true,false] x).length = 6 from fun _ ↦ rfl,
    show ∀ x, (emitBit false x).length = 1 from fun _ ↦ rfl]
  omega

theorem single_size (i pc : ℕ) : (RawAdd.single i pc).length = 9*i+27 := by
  simp only [RawAdd.single,seqB,List.length_append,field_size,
    show ∀ x, (BasisTerms.text [true,false] x).length = 2 from fun _ ↦ rfl,
    show ∀ x, (emitBit false x).length = 1 from fun _ ↦ rfl]
  omega

theorem front_size {n k : ℕ} (hk : k < n) (c : Cell n) (pc : ℕ) :
    (firstBlock k c pc).length ≤ 54*(n*n*n)+108*(n*n)+201 := by
  have h := small_pos c
  have g := Nat.mul_le_mul_right n h
  rw [Nat.succ_mul] at g
  simp only [firstBlock,seqB,List.length_append,pair_size]
  omega

theorem back_size {n : ℕ} (c : Cell n) (pc : ℕ) :
    (lastBlock c pc).length ≤ 81*(n*n)+109 := by
  have := small_pos c
  simp only [lastBlock,seqB,List.length_append,pair_size,single_size]
  omega

end FlatnessBits.ColumnSize

namespace FlatnessBits.ColumnSize
open Stream MatrixProbe MatrixPackets FractionTape ColumnTape ColumnRun Polynomial

def link {R : Type} [Semiring R] (x y : R) := 1+13*x+y
def head {R : Type} [Semiring R] (x : R) := 10+3*x
def sweep {R : Type} [Semiring R] (a b c u v : R) :=
  link a (link b (link c (link (head u) (head v))))

theorem length_link (p q : Program) :
    (ProgramChain.chain p q).length = link p.length q.length := by
  rw [ProgramChain.chain,List.length_append,List.length_map,ProgramChain.size]
  rfl

theorem length_seq (a b : BitRoutine) :
    (a.seq b).code.length = link a.code.length b.code.length := length_link _ _

theorem length_head (a : BitRoutine) :
    (BitRoutine.head true a).code.length = head a.code.length :=
  FrameMachine.size _ _ _

theorem length_sweep (a b : BitRoutine) :
    (cycleCode a b).code.length =
    sweep BitRoutine.duplicate.code.length FieldOps.drop.tail.code.length
      (BitRoutine.head true removeFrame).code.length a.code.length b.code.length := by
  rw [cycleCode,length_seq,length_seq,length_seq,length_seq,length_head a,length_head b]
  rfl

theorem mono {x y a b : ℕ} (h : x ≤ a) (k : y ≤ b) : link x y ≤ link a b := by
  unfold link
  omega

theorem sweep_mono {x y a b : ℕ} (u v w : ℕ) (h : x ≤ a) (k : y ≤ b) :
    sweep u v w x y ≤ sweep u v w a b := by
  unfold sweep link head
  omega

def startSize {R : Type} [Semiring R] (n : R) := n*n*n*(57*(n*n)+86)+1
def firstSize {R : Type} [Semiring R] (n : R) := n*n*(54*(n*n*n)+108*(n*n)+201)+1
def lastSize {R : Type} [Semiring R] (n : R) := n*n*(81*(n*n)+109)+1

theorem start (n : ℕ) : (BasisTerms.gather n).code.length ≤ startSize n := by
  change (Stream.program _).length ≤ _
  rw [Stream.program,List.length_append]
  have h := block_size (BasisTerms.places n) unit_size 0
  rw [BasisTerms.count] at h
  exact Nat.add_le_add_right h 1

theorem left (n k : ℕ) (hk : k < n) : (loader (front n k)).code.length ≤ firstSize n := by
  change (Stream.program _).length ≤ _
  rw [Stream.program,List.length_append]
  have h := block_size (cells n) (front_size hk) 0
  rw [MatrixPackets.count] at h
  exact Nat.add_le_add_right h 1

theorem right (n : ℕ) : (loader (back n)).code.length ≤ lastSize n := by
  change (Stream.program _).length ≤ _
  rw [Stream.program,List.length_append]
  have h := block_size (cells n) back_size 0
  rw [MatrixPackets.count] at h
  exact Nat.add_le_add_right h 1

theorem write_length (w : Bits) (pc : ℕ) : (write w pc).length = w.length := by
  induction w generalizing pc with
  | nil => rfl
  | cons a l ih =>
    rw [write,seqB,List.length_append,ih,List.length_cons,Nat.add_comm]
    rfl

theorem seed_length (n : ℕ) : (AttachWord.routine (seed n)).code.length = 12*(n*n)+5 := by
  have h (l : List (Cell n)) :
      (l.flatMap (fun _ ↦ BasisProducts.raw (.lit 0))).length = 6*l.length := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]
      rfl
  change ((write (seed n) 0) ++ AttachWord.copy _).length = _
  rw [List.length_append,write_length,show ∀ j, (AttachWord.copy j).length = 4 from fun _ ↦ rfl,
    seed,SignedSum.frame_size,pack,Function.comp_def,h,MatrixPackets.count]
  omega

end FlatnessBits.ColumnSize

namespace FlatnessBits.ColumnSize
open ColumnRun Polynomial

def cycleBound (n : ℕ) :=
  sweep BitRoutine.duplicate.code.length FieldOps.drop.tail.code.length
    (BitRoutine.head true removeFrame).code.length
    (link (firstSize n) RawAdd.products.code.length)
    (link (lastSize n) RawAdd.finish.code.length)

theorem cycle_length (n i : ℕ) (hi : i < n) :
    (advanceColumn n i).code.length ≤ cycleBound n := by
  rw [advanceColumn,length_sweep,length_seq,length_seq]
  exact sweep_mono _ _ _ (mono (left n i hi) le_rfl) (mono (right n) le_rfl)

theorem series_length (n i : ℕ) (hi : i ≤ n) :
    (chain n i).length ≤ i*(1+13*cycleBound n) + finish.code.length := by
  induction i with
  | zero => simp only [chain,zero_mul,zero_add,le_refl]
  | succ i ih =>
    rw [chain,length_link,Nat.succ_mul,Nat.add_comm (i*_ ),Nat.add_assoc]
    exact mono (cycle_length n i hi) (ih (Nat.le_of_succ_le hi))

def bound (n : ℕ) :=
  link (link (startSize n) BasisProducts.process.code.length)
    (link (12*(n*n)+5) (n*(1+13*cycleBound n) + finish.code.length))

theorem finite (n : ℕ) : (ColumnRun.program n).length ≤ bound n := by
  rw [ColumnRun.program,length_link,length_link,BasisProducts.routine,length_seq,seed_length]
  exact mono (mono (start n) le_rfl) (mono le_rfl (series_length n n le_rfl))

theorem polynomial : ∃ p : Polynomial ℕ, ∀ n : ℕ, (ColumnRun.program n).length ≤ p.eval n := by
  let b : Polynomial ℕ := sweep (C BitRoutine.duplicate.code.length) (C FieldOps.drop.tail.code.length)
    (C (BitRoutine.head true removeFrame).code.length)
    (link (firstSize X) (C RawAdd.products.code.length))
    (link (lastSize X) (C RawAdd.finish.code.length))
  refine ⟨link (link (startSize X) (C BasisProducts.process.code.length))
    (link (12*(X*X)+5) (X*(1+13*b) + C finish.code.length)),?_⟩
  intro n
  apply (finite n).trans
  simp only [bound,cycleBound,b,sweep,head,link,startSize,firstSize,lastSize,
    eval_add,eval_mul,eval_C,eval_X,eval_ofNat,eval_one,le_refl]

end FlatnessBits.ColumnSize
