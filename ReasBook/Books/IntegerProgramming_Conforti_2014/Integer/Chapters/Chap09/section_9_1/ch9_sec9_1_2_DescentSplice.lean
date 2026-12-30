/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PortCell

namespace FlatnessBits.DescentSplice
open Binary ProgramChain

/-- Transfer one retained substitution to the child packet. The empty
packet is preserved, even when the saved substitution is nonempty. -/
def code : Program :=
  [.pop false 19 4 1, .pop false 19 2 3, .push true false 0, .push true true 0,
   .pop false 18 5 6, .emit false 11, .emit true 7, .pop false 19 8 9,
   .emit false 10, .emit true 10, .pop false 19 5 6, .pop true 15 12 13,
   .push false false 14, .push false true 14, .push false true 11,
   .pop false 18 16 17, .emit false 15, .emit true 15, .halt]

theorem save (p t r : Bits) :
    Steps code ⟨0,frame p ++ t,r,[]⟩ ⟨4,t,p.reverse ++ r,[]⟩ (3*p.length+1) := by
  induction p generalizing r with
  | nil => exact step rfl rfl stop
  | cons b p ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 3*(p.length+1)+1 = 3*p.length+1+3 by omega]
    cases b <;> exact step rfl rfl (step rfl rfl (step rfl rfl (ih _)))

theorem field (s t r w : Bits) (i : ℕ) (hi : i = 4 ∨ i = 10) :
    Steps code ⟨i,frame s ++ t,r,w⟩ ⟨11,t,r,(frame s).reverse ++ w⟩ (4*s.length+2) := by
  induction s generalizing w i with
  | nil =>
    rcases hi with rfl | rfl <;> exact step rfl rfl (step rfl rfl stop)
  | cons b s ih =>
    rw [List.length_cons,show 4*(s.length+1)+2 = 4*s.length+2+4 by omega]
    simp only [frame, List.cons_append,List.reverse_cons,List.append_assoc]
    have e := ih (b::true::w) 10 (.inr rfl)
    rcases hi with rfl | rfl <;> cases b <;>
      exact step rfl rfl (step rfl rfl (step rfl rfl (step rfl rfl e)))

theorem restore (p v w : Bits) :
    Steps code ⟨11,frame v,p,w⟩ ⟨15,frame (p.reverse ++ v),[],w⟩ (3*p.length+1) := by
  induction p generalizing v with
  | nil => exact step rfl rfl stop
  | cons b p ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 3*(p.length+1)+1 = 3*p.length+1+3 by omega]
    have h := ih (b::v)
    cases b <;> exact step rfl rfl (step rfl rfl (step rfl rfl h))

theorem copy (xs w : Bits) :
    execute code (2*xs.length+2) ⟨15,xs,[],w⟩ = some (w.reverse ++ xs,2*xs.length+2) := by
  induction xs generalizing w with
  | nil => rw [List.append_nil]; rfl
  | cons b xs ih =>
    have h : Steps code ⟨15,b::xs,[],w⟩ ⟨15,xs,[],b::w⟩ 2 := by
      cases b <;> exact step rfl rfl (step rfl rfl stop)
    rw [List.length_cons,show 2*(xs.length+1)+2=2*xs.length+2+2 by omega]
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using h (ih _)

theorem empty (p : Bits) :
    run code (frame p) (3*p.length+3) = some ([],3*p.length+3) := by
  have h := save p [] []
  rw [List.append_nil] at h
  rw [show 3*p.length+3 = 2+(3*p.length+1) by omega]
  exact h (f := 2) (c := 2) rfl

theorem exact_run (p s v : Bits) :
    let t := 10*p.length+4*s.length+4*v.length+8
    run code (frame p ++ (frame s ++ frame v)) t = some (frame s ++ frame (p ++ v),t) := by
  intro t
  have h := save p (frame s ++ frame v) []
  have g := field s (frame v) p.reverse [] 4 (.inl rfl)
  have e := restore p.reverse v (frame s).reverse
  rw [List.append_nil] at h g
  rw [List.reverse_reverse,List.length_reverse] at e
  have z := (join (join h g) e) (copy (frame (p ++ v)) (frame s).reverse)
  rw [List.reverse_reverse,SystemFrames.frame_length,List.length_append (as := p)] at z
  unfold t
  convert z using 2 <;> congr 1 <;> omega

open Polynomial LiftPath PortProject
variable {n : ℕ}

def machine : BitRoutine :=
  ⟨code, fun n => 5*n+3, ⟨5*X+3,by intro n; simp⟩⟩

def saved (D : Matrix (Fin (n+1)) (Fin n) ℤ) (o : Fin (n+1) → ℤ) :=
  ResidualPath.rows D ++ vector o

def packet (a : Answer n) := packets a.toList

theorem some_eq (r : Residual n) :
    packet (some r) = frame r.s.encode ++
      frame (ResidualPath.encode r.path ++ ResidualFrame.pack r.ellipsoid) := by
  change frame _ ++ (frame _ ++ []) = _
  rw [List.append_nil]

theorem pushed (D : Matrix (Fin (n+1)) (Fin n) ℤ) (o : Fin (n+1) → ℤ) (a : Answer n) :
    machine.Emits (frame (saved D o) ++ packet a) (packet (LiftPath.push D o a)) := by
  cases a with
  | none =>
    change machine.Emits (frame (saved D o) ++ []) []
    rw [List.append_nil]
    refine ⟨_, run_mono (empty _) ?_⟩
    simp only [machine,SystemFrames.frame_length]
    omega
  | some r =>
    rw [show LiftPath.push D o (some r) = some (r.push D o) from rfl,some_eq,some_eq]
    let v := ResidualPath.encode r.path ++ ResidualFrame.pack r.ellipsoid
    have e : ResidualPath.encode (r.push D o).path ++ ResidualFrame.pack (r.push D o).ellipsoid =
        saved D o ++ v := by simp only [Residual.push,ResidualPath.encode,saved,v,List.append_assoc]
    rw [e]
    refine ⟨_,run_mono (exact_run (saved D o) r.s.encode v) ?_⟩
    simp only [machine,List.length_append,SystemFrames.frame_length,v]
    omega

end FlatnessBits.DescentSplice
