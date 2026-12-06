/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLHeaderScan
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEDLInput
open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety

theorem encoded_cell (z:ℤ) (v:ℤ) (h:v∈serializeInteger z):v.natAbs ≤ (serializeInteger z).length:=by
  have size:(serializeInteger z).length=2+(binaryDigits z.natAbs).length:=by simp[serializeInteger];omega
  rw[size]
  simp only[serializeInteger,List.mem_cons]at h
  rcases h with rfl|rfl|digit
  · split <;>simp <;>omega
  · simp
  · obtain ⟨a,am,rfl⟩:=List.mem_map.mp digit
    by_cases zero:z.natAbs=0
    · simp[binaryDigits,zero]at am;simp[am]
    · have small:=Nat.digits_lt_base (by decide:1<2)
        (show a∈Nat.digits 2 z.natAbs by simpa[binaryDigits,zero]using am)
      change a ≤ 2+(binaryDigits z.natAbs).length
      omega

theorem payload_cell (xs:List ℤ):∀v∈xs.flatMap serializeInteger,v.natAbs ≤ (xs.flatMap serializeInteger).length:=by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    intro v hv
    simp only[List.flatMap_cons,List.mem_append]at hv
    simp only[List.flatMap_cons,List.length_append]
    rcases hv with h|h
    · exact (encoded_cell x v h).trans (Nat.le_add_right _ _)
    · exact (ih v h).trans (Nat.le_add_left _ _)

theorem payload_count (xs:List ℤ):xs.length ≤ (xs.flatMap serializeInteger).length:=by
  induction xs with
  | nil=>simp
  | cons x xs ih=>simp only[List.length_cons,List.flatMap_cons,List.length_append,serializeInteger,List.length_cons,List.length_map];omega

theorem input_memory_bound (xs:List ℤ):StoreBound (serialize xs).length (inputMemory xs):=by
  intro j
  by_cases inside:j<(serialize xs).length
  · change ((serialize xs).getD j 0).natAbs ≤ _
    rw[←List.getElem_eq_getD (h:=inside)]
    have member:=List.getElem_mem (l:=serialize xs) inside
    generalize (serialize xs)[j]=v at member ⊢
    simp only[serialize,List.mem_cons]at member
    rcases member with rfl|body
    · simpa[serialize]using (payload_count xs).trans (Nat.le_succ _)
    · exact (payload_cell xs v body).trans (by simp[serialize])
  · simp[inputMemory,List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt inside)]
end ANTLocal.Ch15.SEDLInput
end
