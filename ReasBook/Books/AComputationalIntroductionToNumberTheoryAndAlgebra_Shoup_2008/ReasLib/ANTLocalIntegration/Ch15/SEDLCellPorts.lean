/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.AKSCore
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEDLElim
open ANTLocal.IntRAM AKS.IntProgram
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (registerWrite_path boundedPath_final)

/-- Index the same column in the two rows. The previous cell's MAC
left its second multiplier in register 180, so the final two assignments
restore both inputs for the first product. -/
def cellPorts : Program :=
  [.arithmetic .mul (reg 235) (reg 186) (dst 201),
   .arithmetic .add (reg 232) (reg 201) (dst 229),
   .arithmetic .add (reg 233) (reg 201) (dst 219),
   assign (reg 229) 181,assign (reg 230) 180]

abbrev PortsFrame (j:ℕ):Prop := j≠201 ∧ j≠229 ∧ j≠219 ∧ j≠181 ∧ j≠180

structure CellPortsReady (z:Memory) (ap ax ay:ℕ) : Prop where
  p : z 180=(ap:ℤ)
  x : z 181=(ax:ℤ)
  again : z 229=(ax:ℤ)
  y : z 219=(ay:ℤ)

private theorem write_nat_add {P:Program} {pc d x y B:ℕ} {m:Memory} {a b:Operand}
    (ins:P.getD pc .halt=.arithmetic .add a b (dst d))
    (ax:ANTLocal.IntRAM.read m a=some (x:ℤ)) (by_:ANTLocal.IntRAM.read m b=some (y:ℤ))
    (safe:StoreBound B m) (cap:x+y≤B) :
    BoundedPath P ⟨pc,m⟩ ⟨pc+1,Function.update m d ((x+y:ℕ):ℤ)⟩ 1 B :=
  registerWrite_path ins ax by_ (by simp [arithmetic]) rfl safe (by simpa only [←Nat.cast_add,Int.natAbs_natCast] using cap)

theorem cell_ports_run {P:Program} {pc i stride row pivot ap B:ℕ} {m:Memory}
    (loc:Placed P pc cellPorts) (ii:m 235=(i:ℤ)) (ww:m 186=(stride:ℤ))
    (xr:m 232=(row:ℤ)) (yr:m 233=(pivot:ℤ)) (pp:m 230=(ap:ℤ))
    (room:row+i*stride≤B ∧ pivot+i*stride≤B) (safe:StoreBound B m) :
    ∃z,BoundedPath P ⟨pc,m⟩ ⟨pc+5,z⟩ 5 B ∧ CellPortsReady z ap (row+i*stride) (pivot+i*stride) ∧
      ∀j,PortsFrame j → z j=m j := by
  let a:=Function.update m 201 ((i*stride:ℕ):ℤ)
  let b:=Function.update a 229 ((row+i*stride:ℕ):ℤ)
  let c:=Function.update b 219 ((pivot+i*stride:ℕ):ℤ)
  let d:=Function.update c 181 ((row+i*stride:ℕ):ℤ)
  let z:=Function.update d 180 (ap:ℤ)
  have r1:BoundedPath P ⟨pc,m⟩ ⟨pc+1,a⟩ 1 B :=
    registerWrite_path (loc 0 (by decide)) (congrArg some ii) (congrArg some ww)
      (by simp [arithmetic]) rfl safe (by change i*stride≤B;omega)
  have r2:BoundedPath P ⟨pc+1,a⟩ ⟨pc+2,b⟩ 1 B:=
    write_nat_add (loc 1 (by decide)) (congrArg some (by simpa [a] using xr))
      (congrArg some (Function.update_self ..)) (boundedPath_final r1) room.1
  have r3:BoundedPath P ⟨pc+2,b⟩ ⟨pc+3,c⟩ 1 B:=
    write_nat_add (loc 2 (by decide)) (congrArg some (by simpa [a,b] using yr))
      (congrArg some (by simp [a,b])) (boundedPath_final r2) room.2
  have r4:BoundedPath P ⟨pc+3,c⟩ ⟨pc+4,d⟩ 1 B:=
    assign_path (loc 3 (by decide)) (congrArg some (by simp [b,c])) (boundedPath_final r3) (by change row+i*stride ≤ B;exact room.1)
  have r5:BoundedPath P ⟨pc+4,d⟩ ⟨pc+5,z⟩ 1 B:=
    assign_path (loc 4 (by decide)) (congrArg some (by simpa [a,b,c,d] using pp)) (boundedPath_final r4)
      (by have h:=safe 230;rw [pp] at h;exact h)
  refine ⟨z,boundedPath_trans r1 (boundedPath_trans r2 (boundedPath_trans r3 (boundedPath_trans r4 r5))),?_,?_⟩
  · constructor <;> simp [z,d,c,b]
  · rintro j ⟨ha,hb,hc,hd,hz⟩
    simp [z,d,c,b,a,Function.update_of_ne,ha,hb,hc,hd,hz]

end ANTLocal.Ch15.SEDLElim
