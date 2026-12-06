/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.DdfDenseSquareTrace
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.Theorem_20_5_4_Spec
import Mathlib.Tactic

@[expose] public section
namespace ANTLocal.Ch20.DdfFullSweepLower
open ANTLocal.Computation.FieldRAM ANTLocal.Ch20.FrobeniusMachine Polynomial

/-- Field and natural register layout on entry to one actual dense square. -/
structure SquareWindow {F : Type*} [Field F] (code : Program) (input : Input F)
    (p : F[X]) (ell t : ℕ) where
  pc : ℕ
  left : ℕ
  right : ℕ
  result : ℕ
  scratch : ℕ
  loaded : ∀ k<18,code[pc+k]?=(schoolbookMulCode pc)[k]?
  entryPC : (run code input t).pc=pc
  live : (run code input t).status=.running
  regs : let m:=(run code input t).naturals
    m 8=ell ∧ m 0=ell ∧ m 4=0 ∧ m 9=left ∧ m 10=right ∧ m 11=result ∧ m 5=scratch
  leftBound : left+ell≤result
  rightBound : right+ell≤result
  scratchBound : result+ell+ell≤scratch
  leftCoeff : ∀ i:Fin ell,(run code input t).fields (left+i.val)=p.coeff i.val
  rightCoeff : ∀ i:Fin ell,(run code input t).fields (right+i.val)=p.coeff i.val

/-- Disjoint actual calls of the verified dense multiplication kernel supply
the original instruction witness for the entire binary-powering schedule. -/
theorem dense_square_windows {F : Type*} [Field F] (code : Program) (input : Input F)
    (ell fuel : ℕ) (squares : List F[X]) (start : Fin squares.length → ℕ)
    (window : ∀ k, SquareWindow code input (squares.get k) ell (start k))
    (ends : ∀ k, start k + ell*(12+7*ell)≤fuel)
    (separate : ∀ i j : Fin squares.length, i<j → start i + ell*(12+7*ell)≤start j) :
    DenseSquareInstructions code input ell fuel squares := by
  let offset := fun (ij:Fin ell×Fin ell) => ij.1.val*(12+7*ell)+10+7*ij.2.val
  have bound (ij:Fin ell×Fin ell) : offset ij < ell*(12+7*ell) := by
    have ord := Nat.mul_le_mul_right (12+7*ell) (show ij.1.val+1≤ell from ij.1.isLt)
    rw [Nat.add_mul,Nat.one_mul] at ord
    have := ij.2.isLt
    dsimp [offset]
    omega
  let stamp := fun k:Fin squares.length×Fin ell×Fin ell =>
    (⟨start k.1+offset k.2,by have := ends k.1; have := bound k.2;omega⟩ : Fin fuel)
  refine ⟨stamp,?_,?_⟩
  · rintro ⟨i,ij⟩ ⟨j,kl⟩ eq
    have eqv : start i + offset ij = start j + offset kl := congrArg Fin.val eq
    have same : i=j := by
      rcases lt_trichotomy i j with lt|eq|gt
      · have := separate i j lt
        have := bound ij
        omega
      · exact eq
      · have := separate j i gt
        have := bound kl
        omega
    subst j
    exact Prod.ext rfl (convolution_cell_index_injective ell (Nat.add_left_cancel eqv))
  · rintro ⟨k,i,j⟩
    let w:=window k
    obtain ⟨live,read,left,right⟩ := convolution_cell code input (start k) w.pc ell w.left w.right
      w.result w.scratch w.loaded w.entryPC w.live w.regs w.leftBound w.rightBound w.scratchBound i j
    have stampEq : (stamp (k,i,j)).val=start k+i.val*(12+7*ell)+10+7*j.val := by
      dsimp [stamp,offset]
      omega
    dsimp only
    rw [stampEq]
    exact ⟨live,5,1,2,read,left.trans (w.leftCoeff i),right.trans (w.rightCoeff j)⟩

end ANTLocal.Ch20.DdfFullSweepLower
