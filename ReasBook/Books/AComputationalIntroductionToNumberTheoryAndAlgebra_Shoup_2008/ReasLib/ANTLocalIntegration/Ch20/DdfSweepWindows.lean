/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.DdfIrreducibleLoop
@[expose] public section
namespace ANTLocal.Ch20.DdfFullSweepLower
open Polynomial ANTLocal.Computation FieldRAM FrobeniusMachine DdfMachine EdFComplexity

def SquareWindows {F : Type*} [Field F] (code : Program) (input : Input F)
    (d lo hi : ℕ) (xs : List F[X]) : Prop :=
  ∃ stamp : Fin xs.length → ℕ,
    (∀ k,Nonempty (SquareWindow code input (xs.get k) d (stamp k))) ∧
    (∀ k,lo≤stamp k) ∧ (∀ k,stamp k+d*(12+7*d)≤hi) ∧
    (∀ i j,i<j → stamp i+d*(12+7*d)≤stamp j)

theorem windows_append {F : Type*} [Field F] (code : Program) (input : Input F)
    (d lo mid hi : ℕ) (xs ys : List F[X])
    (left : SquareWindows code input d lo mid xs)
    (right : SquareWindows code input d mid hi ys) (ordered : lo≤mid) (endorder : mid≤hi) :
    SquareWindows code input d lo hi (xs++ys) := by
  obtain ⟨a,aw,al,au,asep⟩ := left
  obtain ⟨b,bw,bl,bu,bsep⟩ := right
  let stamp := fun k : Fin (xs++ys).length =>
    if h:k.val<xs.length then a ⟨k.val,h⟩ else b ⟨k.val-xs.length,by have := k.isLt;simp only [List.length_append] at this;omega⟩
  refine ⟨stamp,?_,?_,?_,?_⟩
  · intro k
    dsimp only [stamp]
    split_ifs with h
    · have eq : (xs++ys).get k=xs.get ⟨k.val,h⟩ := List.getElem_append_left h
      rw [eq]
      exact aw _
    · have bound : k.val-xs.length<ys.length := by have := k.isLt;simp only [List.length_append] at this;omega
      have eq : (xs++ys).get k=ys.get ⟨k.val-xs.length,bound⟩ := List.getElem_append_right (by omega)
      rw [eq]
      exact bw _
  · intro k
    dsimp only [stamp]
    split_ifs with h
    · exact al _
    · exact ordered.trans (bl _)
  · intro k
    dsimp only [stamp]
    split_ifs with h
    · exact (au _).trans endorder
    · exact bu _
  · intro i j ij
    dsimp only [stamp]
    split_ifs with il jl jl
    · exact asep _ _ ij
    · exact (au _).trans (bl _)
    · have : i.val<j.val := ij
      omega
    · apply bsep
      change i.val-xs.length<j.val-xs.length
      have : i.val<j.val := ij
      omega

/-- Every square in all completed source rounds has a disjoint actual
multiplication window inside the single machine execution. -/
theorem sweep_windows {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (D : DdfLoop F) (irr : Irreducible D.f) (n : ℕ) (hn : n≤D.f.natDegree) :
    let q:=Fintype.card F
    let d:=D.f.natDegree
    let input:=polynomialInput [q] [D.f]
    let start:=(if d=1 then 18 else 13)+1
    SquareWindows fullIrreducibleTape input d start (start+n*sweepRoundFuel d q)
      ((List.range n).flatMap (fun j => modularPowerSquareInputs D.f (ddfRun q D j).h q)) := by
  classical
  let q:=Fintype.card F
  let d:=D.f.natDegree
  let input:=polynomialInput [q] [D.f]
  let start:=(if d=1 then 18 else 13)+1
  induction n with
  | zero =>
    refine ⟨fun k => Fin.elim0 k,?_,?_,?_,?_⟩ <;> intro k <;> exact Fin.elim0 k
  | succ n ih =>
    have nd : n<d := by dsimp [d];omega
    have prev:=ih (by omega)
    let t:=start+n*sweepRoundFuel d q
    let m:=t+resetPowerFuel d q
    have frame:=(sweep_all_rounds D irr n (by omega)).1
    have pc : (run fullIrreducibleTape input t).pc=19 := by simpa only [if_pos (show n<D.f.natDegree from nd)] using frame.pc
    have rf (i : ℕ) (hi : i<31) : fullIrreducibleTape[19+i]?=(resetPowerCode 19)[i]? := by
      have f:=ddf_fetch fullIrreducibleTape (fullSweepStart++[Instr.natConst 90 0]) (resetPowerCode 19)
        (modularPowerCode 50++returnCode 197 19 209++[.natConst 0 2,.natAdd 1 65 63,.natAdd 2 65 63,.natAdd 3 65 62,.halt]) 0
        (fun k hk => by simp only [fullIrreducibleTape,List.append_assoc,Nat.zero_add]) i (by simpa only [resetPowerCode_length] using hi)
      exact f
    have bf (i : ℕ) (hi : i<147) : fullIrreducibleTape[50+i]?=(modularPowerCode 50)[i]? := by
      have f:=ddf_fetch fullIrreducibleTape (fullSweepStart++[Instr.natConst 90 0]++resetPowerCode 19) (modularPowerCode 50)
        (returnCode 197 19 209++[.natConst 0 2,.natAdd 1 65 63,.natAdd 2 65 63,.natAdd 3 65 62,.halt]) 0
        (fun k hk => by simp only [fullIrreducibleTape,List.append_assoc,Nat.zero_add]) i (by simpa only [modularPowerCode_length] using hi)
      exact f
    have ready:=resetPower_correct fullIrreducibleTape input t 19 d q D.f (ddfRun q D n).h
      D.degree_pos Fintype.card_pos rf pc frame.live frame.zero frame.one frame.card frame.degree frame.modulus (frame.base nd)
    obtain ⟨stamp,windows,ends,sep,lower⟩ := power_source_square_windows fullIrreducibleTape input m 50 d q
      D.f (ddfRun q D n).h bf D.degree_pos Fintype.card_pos D.monic rfl
      (irreducible_base_degree D irr n nd) ready.pc ready.live ready.regs ready.banks
    have right : SquareWindows fullIrreducibleTape input d t (start+(n+1)*sweepRoundFuel d q)
        (modularPowerSquareInputs D.f (ddfRun q D n).h q) := by
      refine ⟨stamp,windows,?_,?_,sep⟩
      · intro k
        exact (Nat.le_add_right t _).trans (lower k)
      · intro k
        have bound:=ends k
        have timeeq : start+(n+1)*sweepRoundFuel d q=t+sweepRoundFuel d q := by dsimp [t];ring
        rw [timeeq]
        dsimp only [m,sweepRoundFuel] at *
        omega
    have joined:=windows_append fullIrreducibleTape input d start t (start+(n+1)*sweepRoundFuel d q) _ _
      prev right (Nat.le_add_right ..) (Nat.add_le_add_left (Nat.mul_le_mul_right (sweepRoundFuel d q) (Nat.le_succ n)) start)
    simpa only [List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil] using joined
end ANTLocal.Ch20.DdfFullSweepLower
