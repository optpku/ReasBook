/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.TagTable
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.Tag
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine SfdTransfer Handoff

def Rows {F : Type*} [Field F] (s : State F) (B X : ℕ) : List F[X] → Prop
  | [] => True
  | p::ps => s.naturals X=p.natDegree+1 ∧
      (∀ i < p.natDegree+1,s.fields (2*(B+i))=p.coeff i) ∧ Rows s (B+(p.natDegree+1)) (X+4) ps

def Tagged {F : Type*} [Field F] (s : State F) (X : ℕ) (bs : List (F[X]×ℕ)) : List F[X] → Prop
  | [] => True
  | p::ps => s.naturals X=p.natDegree+1 ∧ s.naturals (X+2)=multiplicityTag p bs ∧ Tagged s (X+4) bs ps

theorem cells_move_below {F : Type*} [Field F] (s z : State F) (A H : ℕ) (bs : List (F[X]×ℕ))
    (table : Cells s A H bs) (odd : A%2=1)
    (nat : ∀ i,H ≤ i → i < H+8*bs.length → z.naturals i=s.naturals i)
    (ff : ∀ i,z.fields (2*i+1)=s.fields (2*i+1)) : Cells z A H bs := by
  induction bs generalizing A H with
  | nil => trivial
  | cons head bs ih =>
    rcases head with ⟨a,k⟩
    obtain ⟨hw,hk,coeff,rest⟩ := table
    simp only [List.length_cons,Nat.mul_add,Nat.mul_one] at nat
    refine ⟨(nat _ (by omega) (by omega)).trans hw,(nat _ (by omega) (by omega)).trans hk,?_,
      ih _ _ rest (by omega) (fun i l h => nat i (by omega) (by omega))⟩
    intro i hi
    have eq := ff (A/2+2*i)
    rw [show 2*(A/2+2*i)+1=A+4*i by omega] at eq
    exact eq.trans (coeff i hi)

theorem rows_move {F : Type*} [Field F] (s z : State F) (B X : ℕ) (xs : List F[X]) (rows : Rows s B X xs)
    (nat : ∀ i,i < xs.length → z.naturals (X+4*i)=s.naturals (X+4*i))
    (field : ∀ i,i < RadicalProduct.widthSum xs → z.fields (2*(B+i))=s.fields (2*(B+i))) : Rows z B X xs := by
  induction xs generalizing B X with
  | nil => trivial
  | cons p ps ih =>
    obtain ⟨w,data,rest⟩ := rows
    have len : RadicalProduct.widthSum (p::ps)=p.natDegree+1+RadicalProduct.widthSum ps := rfl
    refine ⟨(by simpa only [Nat.mul_zero,Nat.add_zero] using (nat 0 (by simp)).trans w),?_,
      ih _ _ rest (fun i hi => ?_) (fun i hi => ?_)⟩
    · intro i hi;exact (field i (by omega)).trans (data i hi)
    · have r := nat (i+1) (by simpa only [List.length_cons,Nat.add_lt_add_iff_right] using hi)
      simpa only [show X+4*(i+1)=X+4+4*i by omega] using r
    · have r := field (p.natDegree+1+i) (by omega)
      simpa only [Nat.add_assoc] using r

theorem rows_of_packed {F : Type*} [Field F] (s : State F) (B X : ℕ) (xs : List F[X])
    (widths : ∀ i (hi : i < xs.length), s.naturals (X+4*i)=xs[i].natDegree+1)
    (fields : ∀ i (hi : i < (xs.map polynomialCoefficients).flatten.length),
      s.fields (2*(B+i))=(xs.map polynomialCoefficients).flatten[i]) : Rows s B X xs := by
  induction xs generalizing B X with
  | nil => trivial
  | cons p ps ih =>
    have len : (polynomialCoefficients p).length=p.natDegree+1 := by simp [polynomialCoefficients]
    simp only [List.map_cons,List.flatten_cons,List.length_append] at fields
    refine ⟨by exact widths 0 (by simp),?_,
      ih _ _ (fun i hi => ?_) (fun i hi => ?_)⟩
    · intro i hi
      have rd := fields i (by omega)
      rw [List.getElem_append_left (by omega)] at rd
      simpa only [polynomialCoefficients,List.getElem_ofFn] using rd
    · have r := widths (i+1) (by simpa only [List.length_cons,Nat.add_lt_add_iff_right] using hi)
      simpa only [show X+4*(i+1)=X+4+4*i by omega,List.getElem_cons_succ] using r
    · have r := fields (p.natDegree+1+i) (by omega)
      rw [List.getElem_append_right (by omega)] at r
      simp only [len,Nat.add_sub_cancel_left] at r
      simpa only [Nat.add_assoc] using r

theorem tagged_headers {F : Type*} [Field F] (s : State F) (X : ℕ) (bs : List (F[X]×ℕ)) (xs : List F[X])
    (table : Tagged s X bs xs) : ∀ i,i < 2*xs.length →
      s.naturals (X+2*i)=(blockHeaders (attachMultiplicities bs xs))[i]?.getD 0 := by
  induction xs generalizing X with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨head,tag,rest⟩ := table
    intro i hi
    have eq : blockHeaders (attachMultiplicities bs (p::ps)) =
        (p.natDegree+1)::multiplicityTag p bs::blockHeaders (attachMultiplicities bs ps) := rfl
    rw [eq]
    match i with
    | 0 => simpa using head
    | 1 => simpa using tag
    | j+2 =>
      have r := ih _ rest j (by simp only [List.length_cons,Nat.mul_add,Nat.mul_one] at hi;omega)
      simpa only [List.getElem?_cons_succ,show X+2*(j+2)=X+4+2*j by omega] using r
end ANTLocal.Ch20.Berlekamp.Tag
end
