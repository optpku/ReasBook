/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DescentSplice

namespace FlatnessBits.DescentPacket
open Binary Polynomial ProgramChain LiftPath DescentSplice

/-- Frame the current word, appending the absent-ellipsoid field for a leaf. -/
def wrapCode (leaf : Bool) : Program :=
  [.pop false 5 1 2, .emit true 3, .emit true 4, .emit false 0, .emit true 0,
   .emit false (if leaf then 6 else 11), .emit true 7, .emit false 8,
   .emit true 9, .emit false 10, .emit false 11, .halt]

def ending (b : Bool) : Bits := if b then frame (ResidualFrame.pack none) else []

theorem wrapTrace (b : Bool) (xs w : Bits) :
    let t := 3*xs.length+3+(if b then 5 else 0)
    execute (wrapCode b) t ⟨0,xs,[],w⟩ = some (w.reverse ++ (frame xs ++ ending b),t) := by
  intro t
  unfold t
  induction xs generalizing w with
  | nil =>
    cases b
    · change some ((false::w).reverse,3) = _
      rw [List.reverse_cons]; rfl
    · change some ((false::false::true::false::true::false::w).reverse,8) = _
      simp only [List.reverse_cons,List.append_assoc]
      rfl
  | cons a xs ih =>
    have hs : Steps (wrapCode b) ⟨0,a::xs,[],w⟩ ⟨0,xs,[],a::true::w⟩ 3 := by
      cases a <;> exact step rfl rfl (step rfl rfl (step rfl rfl stop))
    rw [List.length_cons, show 3*(xs.length+1)+3+(if b then 5 else 0) =
      3*xs.length+3+(if b then 5 else 0)+3 by omega]
    simpa only [List.reverse_cons,List.append_assoc,List.cons_append,frame] using hs (ih _)

def wrap (b : Bool) : BitRoutine :=
  ⟨wrapCode b, fun n => 3*n+8, ⟨3*X+8, by intro n; simp⟩⟩

theorem wrapped (b : Bool) (xs : Bits) :
    (wrap b).Emits xs (frame xs ++ ending b) := by
  refine ⟨_, run_mono (wrapTrace b xs []) ?_⟩
  simp only [wrap]
  split <;> omega

theorem framed (xs : Bits) : (wrap false).Emits xs (frame xs) := by
  simpa [ending] using wrapped false xs

/-- Drop the first delimiter, returning one framed cell. No packet is
returned when descent has proved the branch infeasible. -/
def code : Program :=
  [.pop false 8 5 1, .emit true 2, .pop false 9 3 4, .emit false 0, .emit true 0,
   .pop false 8 6 7, .emit false 5, .emit true 5, .halt]

theorem copy (xs w : Bits) : execute code (2*xs.length+2) ⟨5,xs,[],w⟩ =
    some (w.reverse ++ xs,2*xs.length+2) := by
  induction xs generalizing w with
  | nil => rw [List.append_nil]; rfl
  | cons b xs ih =>
    have h : Steps code ⟨5,b::xs,[],w⟩ ⟨5,xs,[],b::w⟩ 2 := by
      cases b <;> exact step rfl rfl (step rfl rfl stop)
    rw [List.length_cons,show 2*(xs.length+1)+2=2*xs.length+2+2 by omega]
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using h (ih _)

theorem together (s v w : Bits) : execute code (4*s.length+4*v.length+5)
    ⟨0,frame s ++ frame v,[],w⟩ =
      some (w.reverse ++ frame (s ++ v),4*s.length+4*v.length+5) := by
  induction s generalizing w with
  | nil =>
    have h : Steps code ⟨0,false::frame v,[],w⟩ ⟨5,frame v,[],w⟩ 1 := step rfl rfl stop
    have e := h (copy (frame v) w)
    rw [SystemFrames.frame_length,show 2*(2*v.length+1)+2+1=4*v.length+5 by omega] at e
    simpa [frame] using e
  | cons b s ih =>
    have h : Steps code ⟨0,frame (b::s) ++ frame v,[],w⟩
        ⟨0,frame s ++ frame v,[],b::true::w⟩ 4 := by
      cases b <;> exact step rfl rfl (step rfl rfl (step rfl rfl (step rfl rfl stop)))
    rw [List.length_cons,show 4*(s.length+1)+4*v.length+5 = 4*s.length+4*v.length+5+4 by omega]
    simpa only [List.reverse_cons,List.append_assoc,List.cons_append,frame] using h (ih _)

def finish : BitRoutine := ⟨code,fun n => 2*n+2, ⟨2*X+2,by intro n; simp⟩⟩

theorem packed {k : ℕ} (a : Answer k) :
    finish.Emits (packet a) (LayerCells.pack a.toList) := by
  cases a with
  | none => exact ⟨2,rfl⟩
  | some r =>
    rw [some_eq]
    change finish.Emits _ (frame (ResidualStorage.record r) ++ [])
    rw [List.append_nil,ResidualStorage.record,List.append_assoc]
    refine ⟨_,run_mono (together _ _ []) ?_⟩
    simp only [finish,List.length_append,SystemFrames.frame_length]
    omega

end FlatnessBits.DescentPacket
