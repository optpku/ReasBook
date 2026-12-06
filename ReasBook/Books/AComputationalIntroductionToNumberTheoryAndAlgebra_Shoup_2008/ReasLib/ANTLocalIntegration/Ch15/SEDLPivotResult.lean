/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLPivotScan
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEDLElim.Scan

theorem find_spec (eligible:ℕ→Bool) (i t:ℕ) :
    i≤findRow eligible i t ∧ findRow eligible i t ≤ (i+t) ∧
    (findRow eligible i t < (i+t) → eligible (findRow eligible i t)=true) ∧
    ∀ j, i ≤ j → j < findRow eligible i t → eligible j=false := by
  induction t generalizing i with
  | zero => simp [findRow];omega
  | succ t ih =>
    cases head:eligible i with
    | true => simp [findRow,head];omega
    | false =>
      obtain ⟨lo,hi,current,before⟩:=ih (i+1)
      simp only [findRow,head,Bool.false_eq_true,if_false]
      refine ⟨by omega,by omega,fun h=>current (by omega),?_⟩
      intro j lower upper
      by_cases e:j=i
      · exact e ▸ head
      · exact before j (by omega) upper

/-- The natural-number cursor returned by the RAM scan is exactly the
finite minimum used in the augmented Gaussian matrix sweep. -/
theorem scan_agrees {K : Type*} [Field K] [DecidableEq K] {n d:ℕ}
    (s:Rows K n d) (c:Fin d) (value:ℕ→ℕ) (on:ℕ→Bool)
    (mark:∀i:Fin n, on i=decide (i∈s.free))
    (nonzero:∀i:Fin n,value i.val≠0 ↔ s.value i c≠0) :
    let j:=findRow (fun h=>on h && decide (value h≠0)) 0 n
    pivot s c=if h:j<n then some ⟨j,h⟩ else none := by
  let e:=fun h=>on h && decide (value h≠0)
  let j:=findRow e 0 n
  obtain ⟨_,bound,selected,first⟩:=find_spec e 0 n
  have ok (i:Fin n) : e i.val=true ↔ i∈candidates s c := by
    simp [e,mark,nonzero,candidates]
  change pivot s c=if h:j<n then some ⟨j,h⟩ else none
  by_cases hit:j<n
  · let a:Fin n:=⟨j,hit⟩
    have good:a∈candidates s c:=(ok a).mp (selected (by simpa using hit))
    have exists_:(candidates s c).Nonempty:=⟨a,good⟩
    have min_le:=Finset.min'_le _ a good
    have min_in:=Finset.min'_mem _ exists_
    have answer:a=(candidates s c).min' exists_ := by
      apply le_antisymm _ min_le
      by_contra! lt
      have dead:=first _ (Nat.zero_le _) lt
      have living:=(ok _).mpr min_in
      simp [living] at dead
    simp only [pivot,dif_pos exists_,dif_pos hit,Option.some.injEq]
    exact answer.symm
  · have empty:¬(candidates s c).Nonempty := by
      rintro ⟨a,ha⟩
      have smaller:a.val<j:=by have:=a.isLt;omega
      have dead:=first a.val (by omega) smaller
      have living:=(ok a).mpr ha
      simp [living] at dead
    simp only [pivot,dif_neg empty,dif_neg hit]

end ANTLocal.Ch15.SEDLElim.Scan
