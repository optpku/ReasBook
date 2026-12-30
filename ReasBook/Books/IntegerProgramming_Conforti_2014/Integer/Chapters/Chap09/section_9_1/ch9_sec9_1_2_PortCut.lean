/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PortBatch

namespace FlatnessBits.PortCut
open Binary Polynomial ProgramChain
variable {k : ℕ}

/-- One marker per suffix bit. Cancel these markers against the reversed
input, leaving just the reversed prefix. -/
def pre : Program :=
  [.pop false 0 3 1,.pop false 0 2 2,.push true false 0,
   .pop true 5 4 4,.pop false 0 3 3]

def code := pre ++ FrameReverse.code.map (shift pre.length)

theorem marks (xs ys acc : Bits) :
    Steps code ⟨0,frame xs ++ ys,acc,[]⟩
      ⟨3,ys,List.replicate xs.length false ++ acc,[]⟩ (3*xs.length+1) := by
  induction xs generalizing acc with
  | nil => exact step rfl rfl stop
  | cons b xs ih =>
    have h := ih (false::acc)
    rw [List.length_cons, List.replicate_succ', List.append_assoc,List.singleton_append,
      show 3*(xs.length+1)+1=3*xs.length+1+3 by omega]
    cases b <;> exact step rfl rfl (step rfl rfl (step rfl rfl h))

theorem cancel (xs ys : Bits) :
    Steps code ⟨3,xs ++ ys,List.replicate xs.length false,[]⟩
      ⟨5,ys,[],[]⟩ (2*xs.length+1) := by
  induction xs with
  | nil => exact step rfl rfl stop
  | cons b xs ih =>
    rw [List.length_cons,List.replicate_succ,show 2*(xs.length+1)+1=2*xs.length+1+2 by omega]
    cases b <;> exact step rfl rfl (step rfl rfl ih)

theorem exact_run (xs ys : Bits) :
    run code (frame ys ++ (xs ++ ys).reverse) (4*xs.length+5*ys.length+5) =
      some (xs,4*xs.length+5*ys.length+5) := by
  have h := marks ys (ys.reverse ++ xs.reverse) []
  rw [List.append_nil] at h
  have g := cancel ys.reverse xs.reverse
  rw [List.length_reverse] at g
  have f := (relocated pre FrameReverse.code {left := xs.reverse} _).trans
    (FrameReverse.execution xs.reverse)
  rw [List.reverse_reverse,List.length_reverse] at f
  rw [List.reverse_append, show 4*xs.length+5*ys.length+5 =
    4*xs.length+3+(3*ys.length+1+(2*ys.length+1)) by omega]
  exact (join h g) f

def trim : BitRoutine :=
  ⟨code,fun n => 4*n+5,⟨4*X+5,by intro n; simp⟩⟩

theorem cropped (xs ys : Bits) : trim.Emits (frame ys ++ (xs ++ ys).reverse) xs := by
  refine ⟨_,run_mono (exact_run xs ys) ?_⟩
  simp only [trim,List.length_append,List.length_reverse,SystemFrames.frame_length]
  omega

def unary : BitRoutine :=
  ⟨[.pop false 4 1 0,.pop false 4 2 3,.emit false 1,.emit true 1,.halt],
    fun n => 2*n+2,⟨2*X+2,by intro n; simp⟩⟩

theorem copy (xs acc : Bits) :
    execute unary.code (2*xs.length+2) ⟨1,xs,[],acc⟩ =
      some (acc.reverse ++ xs,2*xs.length+2) := by
  induction xs generalizing acc with
  | nil => rw [List.append_nil]; rfl
  | cons b xs ih =>
    have h : Steps unary.code ⟨1,b::xs,[],acc⟩ ⟨1,xs,[],b::acc⟩ 2 := by
      cases b <;> exact step rfl rfl (step rfl rfl stop)
    rw [List.length_cons,show 2*(xs.length+1)+2=2*xs.length+2+2 by omega]
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using h (ih _)

theorem strip (j : ℕ) (xs : Bits) : unary.Emits (List.replicate j true ++ false :: xs) xs := by
  have h : Steps unary.code ⟨0,List.replicate j true ++ false :: xs,[],[]⟩ ⟨1,xs,[],[]⟩ (j+1) := by
    induction j with
    | zero => exact step rfl rfl stop
    | succ j ih =>
      rw [List.replicate_succ]
      exact step rfl rfl ih
  refine ⟨_,run_mono (h (copy xs [])) ?_⟩
  simp only [unary,List.length_append,List.length_replicate,List.length_cons]
  omega

def systemOnly (k : ℕ) :=
  BitRoutine.duplicate.seq ((BitRoutine.head true ((PortSuffix.reader k).seq unary)).seq
    (BitRoutine.reverse.tail.seq trim))

theorem prefixOnly (s : SystemReader.Input) (hn : s.n ≤ k) (xs : Bits) :
    (systemOnly k).Emits (s.encode ++ xs) s.encode := by
  obtain ⟨_,_,_,h⟩ := PortSuffix.execution s hn xs
  exact BitRoutine.chain (BitRoutine.dup _) (BitRoutine.chain
    (BitRoutine.first true _ (BitRoutine.chain ⟨_,h⟩ (strip _ _)))
    (BitRoutine.chain (BitRoutine.second _ (BitRoutine.rev _)) (cropped _ _)))

end FlatnessBits.PortCut
