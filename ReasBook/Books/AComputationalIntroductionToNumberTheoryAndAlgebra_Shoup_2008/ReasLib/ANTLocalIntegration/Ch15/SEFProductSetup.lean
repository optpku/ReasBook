/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFRootAtom
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEFProduct
open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.ExtendedEuclid (occurs_seq)
open CRT.BinaryMerge

/-- This register shuffle reads only its initial sources. Some
destinations are above those sources, but the two sets are disjoint. -/
theorem copies_disjoint (B:ℕ) (origin m:Memory) (moves:List (ℕ×ℕ)) (safe:StoreBound B m)
    (read: ∀ p∈moves,m p.2=origin p.2) (sep: ∀ p∈moves, ∀ q∈moves,p.1≠q.2):
    ControlTrace B (copyWrites moves) m (snapshotMemory origin moves m):=by
  induction moves generalizing m with
  | nil=>exact .empty _
  | cons p ps ih=>
    have old:=read p (by simp)
    let v:=Function.update m p.1 (origin p.2)
    have ns:StoreBound B v:=boundedUpdate safe (old ▸ safe p.2)
    have tailTrace:=ih v ns (fun q h=>(Function.update_of_ne (Ne.symm (sep p (by simp) q (by simp [h]))) _ _).trans (read q (by simp [h])))
      (fun q h r hr=>sep q (by simp [h]) r (by simp [hr]))
    exact ControlTrace.next (congrArg some old) (y:=0) rfl (by simp [ControlWrite.copy,arithmetic]) (old ▸ safe p.2) tailTrace

def setupMoves : List (ℕ×ℕ):=[(216,3),(220,3),(221,215),(222,207),(223,240),(217,214),(224,198)]
def productSetup := seq (controlTape (copyWrites setupMoves)) (op (.arithmetic .sub (.direct 205) (.constant 1) (.direct 225)))

theorem setup_run (P:Program) (pc n w B N k mask root ex tab:ℕ) (m:Memory)
    (loc:Occurs P pc productSetup) (s:ArithmeticReady n w B m) (src:m 3=(mask:ℤ)) (buf:m 215=(root:ℤ))
    (exp:m 214=(ex:ℤ)) (table:m 198=(tab:ℤ)) (width:m 205=((k+1:ℕ):ℤ)) (count:m 207=(N:ℤ)):
    ∃ z,BoundedPath P ⟨pc,m⟩ ⟨pc+8,z⟩ 8 B  ∧  ArithmeticReady n w B z  ∧
      z 216=(mask:ℤ)  ∧  z 220=(mask:ℤ)  ∧  z 221=(root:ℤ)  ∧  z 222=(N:ℤ)  ∧  z 223=0  ∧
      z 217=(ex:ℤ)  ∧  z 224=(tab:ℤ)  ∧  z 225=(k:ℤ)  ∧   ∀ i,(i < 216  ∨ 225 < i) → z i=m i:=by
  obtain ⟨moves,sub⟩:=occurs_seq (a:=controlTape (copyWrites setupMoves)) loc rfl
  have ins:P.getD (pc+7) .halt=.arithmetic .sub (.direct 205) (.constant 1) (.direct 225):=sub ⟨0,by decide⟩
  have sep: ∀ p∈setupMoves, ∀ q∈setupMoves,p.1≠q.2:=by decide
  have trace:=copies_disjoint B m m setupMoves s.safe (fun _ _=>rfl) sep
  let u:=snapshotMemory m setupMoves m
  have path:BoundedPath P ⟨pc,m⟩ ⟨pc+7,u⟩ 7 B:=controlTape_run P pc B _ _ _ moves trace s.safe
  let z:=Function.update u 225 (k:ℤ)
  have widthU:u 205=((k+1:ℕ):ℤ):=by simpa [u,setupMoves,snapshotMemory] using width
  have bk:k ≤ B:=by have h:=s.safe 205;rw [width] at h;change k+1 ≤ B at h;omega
  have dec:BoundedPath P ⟨pc+7,u⟩ ⟨pc+8,z⟩ 1 B:=registerWrite_path ins (congrArg some widthU) (y:=1) rfl
    (by simp [arithmetic]) rfl (boundedPath_final path) bk
  have stable (i:ℕ) (outside:i < 216 ∨ 225 < i):z i=m i:=
    (Function.update_of_ne (by omega : i≠225) _ _).trans (trace.frame i (by simp [copyWrites,setupMoves,ControlWrite.copy];omega))
  exact ⟨z,boundedPath_trans path dec,s.controls_frame (boundedPath_final dec) (fun i l h=>stable i (.inl (by omega)))
    (fun i h=>stable i (.inr (by omega))),by simpa [z,u,snapshotMemory,setupMoves] using src,
    by simpa [z,u,snapshotMemory,setupMoves] using src,by simpa [z,u,snapshotMemory,setupMoves] using buf,
    by simpa [z,u,snapshotMemory,setupMoves] using count,by simpa [z,u,snapshotMemory,setupMoves] using s.ctrl.zero,
    by simpa [z,u,snapshotMemory,setupMoves] using exp,by simpa [z,u,snapshotMemory,setupMoves] using table,
    Function.update_self ..,stable⟩
end ANTLocal.Ch15.SEFProduct
