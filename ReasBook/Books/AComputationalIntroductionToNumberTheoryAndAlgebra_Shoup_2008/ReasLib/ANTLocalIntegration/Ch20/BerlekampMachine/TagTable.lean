/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.SfdRandomEntry
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.Tag
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine SfdTransfer Handoff

def Cells {F : Type*} [Field F] (s : State F) (A H : ℕ) : List (F[X]×ℕ) → Prop
  | [] => True
  | (a,k)::xs => s.naturals H=a.natDegree+1 ∧ s.naturals (H+4)=k ∧
      (∀ i<a.natDegree+1,s.fields (A+4*i)=a.coeff i) ∧ Cells s (A+4*(a.natDegree+1)) (H+8) xs

theorem cells_of_packed {F : Type*} [Field F] (s : State F) (A H : ℕ) (bs : List (F[X]×ℕ))
    (headers : ∀ i,i<2*bs.length → s.naturals (H+4*i)=(blockHeaders bs)[i]?.getD 0)
    (fields : ∀ i (hi : i<(blockData bs).length),s.fields (A+4*i)=(blockData bs)[i]) :
    Cells s A H bs := by
  induction bs generalizing A H with
  | nil => trivial
  | cons b xs ih =>
    rcases b with ⟨a,k⟩
    have len : (polynomialCoefficients a).length=a.natDegree+1 := by simp [polynomialCoefficients]
    have packed : blockData ((a,k)::xs)=polynomialCoefficients a++blockData xs := rfl
    have head : blockHeaders ((a,k)::xs)= (a.natDegree+1)::k::blockHeaders xs := rfl
    refine ⟨?_,?_,?_,?_⟩
    · simpa only [head,Nat.mul_zero,Nat.add_zero,List.getElem?_cons_zero,Option.getD_some] using headers 0 (by simp)
    · simpa only [head,Nat.mul_one,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using headers 1 (by simp;omega)
    · intro i hi
      have l : i<(polynomialCoefficients a).length := by omega
      have rd := fields i (by rw [packed,List.length_append];omega)
      change s.fields _=(polynomialCoefficients a++blockData xs)[i]'(by rw [List.length_append];omega) at rd
      rw [List.getElem_append_left l] at rd
      simpa only [polynomialCoefficients,List.getElem_ofFn] using rd
    · apply ih
      · intro i hi
        have rd := headers (i+2) (by simp only [List.length_cons,Nat.mul_add];omega)
        rwa [head,show H+4*(i+2)=H+8+4*i by omega,List.getElem?_cons_succ,List.getElem?_cons_succ] at rd
      · intro i hi
        have rd := fields ((a.natDegree+1)+i) (by rw [packed,List.length_append,len];omega)
        rw [show A+4*(a.natDegree+1+i)=A+4*(a.natDegree+1)+4*i by omega] at rd
        change s.fields _=(polynomialCoefficients a++blockData xs)[a.natDegree+1+i]'(by rw [List.length_append];omega) at rd
        rw [List.getElem_append_right (by omega : (polynomialCoefficients a).length≤a.natDegree+1+i)] at rd
        simpa only [len,Nat.add_sub_cancel_left] using rd

theorem cells_move {F : Type*} [Field F] (s z : State F) (A H : ℕ) (bs : List (F[X]×ℕ)) (table : Cells s A H bs)
    (addr : A%2=1) (high : 115<H) (nf : ∀ i, 115 < i → z.naturals i=s.naturals i)
    (ff : ∀ i,z.fields (2*i+1)=s.fields (2*i+1)) : Cells z A H bs := by
  induction bs generalizing A H with
  | nil => trivial
  | cons b xs ih =>
    rcases b with ⟨a,k⟩
    obtain ⟨w,tag,coeff,rest⟩ := table
    refine ⟨(nf _ high).trans w,(nf _ (by omega)).trans tag,?_,ih _ _ rest (by omega) (by omega)⟩
    intro i hi
    have q := ff (A/2+2*i)
    rwa [show 2*(A/2+2*i)+1=A+4*i by omega,coeff i hi] at q

theorem archived_cells {F : Type*} [Field F] [Fintype F] (f : F[X]) (bs : List (F[X]×ℕ))
    (s : State F) (pc C : ℕ) (source : OddArchive f bs s pc C) :
    Cells s (2*archiveField (f.natDegree+1)+1) (2*archiveNat (f.natDegree+1)+1) bs := by
  apply cells_of_packed
  · intro i hi
    rw [show 2*archiveNat (f.natDegree+1)+1+4*i=2*archiveNat (f.natDegree+1)+4*i+1 by omega]
    exact source.header _ hi
  · intro i hi
    rw [show 2*archiveField (f.natDegree+1)+1+4*i=2*archiveField (f.natDegree+1)+4*i+1 by omega]
    exact source.saved _ hi
end ANTLocal.Ch20.Berlekamp.Tag
end
