/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLMatrixOutput
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLSourceRows
import Mathlib.Tactic

/-! From the accepted smooth-relation table to the physical tagged answer.
The readout uses the very coefficients in the exact failure-law theorem. -/
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEDLReadout
open ANTLocal.IntRAM AKS.IntProgram
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANTLocal.Ch15.SEDLElim
open ANTLocal.Ch15.SEDLUnits (exponentMatrix rowIndex rowCoeffs)
open ANTLocal.SmoothRelations
open scoped BigOperators

theorem accepted_output_located {P : Program} {pc p q y w B tab flags k : ℕ} [Fact p.Prime] [Fact q.Prime]
    (γ α : (ZMod p)ˣ) (order : orderOf γ=q) (divides : q∣p-1) (simple : ¬q^2∣p-1)
    (member : α∈Subgroup.zpowers γ) (small : y<p) (t : SEDLUnits.Rows y → Trial p q)
    (smooth : ∀ i,Smooth y (candidate γ α (t i)).val.val) (m : Memory)
    (loc : Placed P pc (readout pc))
    (L : TableLayout w ((primeBase y).card+1) ((primeBase y).card+2) tab flags B) (fit : 2*q≤2^w)
    (room : ∀ c : SEDLUnits.Cols y, tab+c.val*(2*w)+((primeBase y).card+1)*(((primeBase y).card+2)*(2*w))+w≤B)
    (st : MatrixState m w tab flags k (initial (exponentMatrix q y (fun i=>candidate γ α (t i))))
      (fun i=>(t i).1) (fun i=>(t i).2.1)) (safe : StoreBound B m) :
    let vals := fun i => candidate γ α (t i)
    let coeff := rowCoeffs q y vals
    let U := ∑ i, coeff i*(t i).1
    let V := ∑ i, coeff i*(t i).2.1
    let out : List ℤ := if V=0 then [0] else [1,((-U/V).val:ℤ)]
    ∃ z haltPC, BoundedPath P ⟨pc,m⟩ ⟨haltPC,z⟩ (2000*((primeBase y).card+1)^3*(w+1)^3) B ∧
      pc≤haltPC ∧ P.getD haltPC .halt=.halt ∧ outputMatches z out ∧ DLAttempt γ α q out ∧
      (out=[0] ↔ V=0) := by
  classical
  let vals := fun i => candidate γ α (t i)
  let A := exponentMatrix q y vals
  let s := sweep (initial A) (List.finRange (primeBase y).card)
  let chosen := rowIndex q y vals
  let coeff := rowCoeffs q y vals
  let U := ∑ i, coeff i*(t i).1
  let V := ∑ i, coeff i*(t i).2.1
  let out : List ℤ := if V=0 then [0] else [1,((-U/V).val:ℤ)]
  obtain ⟨i,hit,least,_,z,pc',path,above,halt,match_⟩ := readout_run_located (Nat.lt_succ_self _) A _ _ m loc L fit room st safe
  have hchosen : chosen∈s.free := Finset.min'_mem ..
  have eq : i=chosen := le_antisymm (least chosen hchosen) (Finset.min'_le _ _ hit)
  subst i
  change outputMatches z out at match_
  refine ⟨z,pc',boundedPath_mono path (readout_ticks_bound _ _),above,halt,match_,?_,?_⟩
  · change DLAttempt γ α q out
    by_cases h : V=0
    · exact Or.inl (if_pos h)
    · have ok := SEDLUnits.output_of_source_rows γ α order divides simple member small t smooth h
      rw [show out=[1,((-U/V).val:ℤ)] from if_neg h]
      exact Or.inr ok
  · change out=[0] ↔ V=0
    by_cases h : V=0 <;> simp [out,h]

theorem accepted_output {P : Program} {pc p q y w B tab flags k : ℕ} [Fact p.Prime] [Fact q.Prime]
    (γ α : (ZMod p)ˣ) (order : orderOf γ=q) (divides : q∣p-1) (simple : ¬q^2∣p-1)
    (member : α∈Subgroup.zpowers γ) (small : y<p) (t : SEDLUnits.Rows y → Trial p q)
    (smooth : ∀ i,Smooth y (candidate γ α (t i)).val.val) (m : Memory)
    (loc : Placed P pc (readout pc))
    (L : TableLayout w ((primeBase y).card+1) ((primeBase y).card+2) tab flags B) (fit : 2*q≤2^w)
    (room : ∀ c : SEDLUnits.Cols y, tab+c.val*(2*w)+((primeBase y).card+1)*(((primeBase y).card+2)*(2*w))+w≤B)
    (st : MatrixState m w tab flags k (initial (exponentMatrix q y (fun i=>candidate γ α (t i))))
      (fun i=>(t i).1) (fun i=>(t i).2.1)) (safe : StoreBound B m) :
    let vals := fun i => candidate γ α (t i)
    let coeff := rowCoeffs q y vals
    let U := ∑ i, coeff i*(t i).1
    let V := ∑ i, coeff i*(t i).2.1
    let out : List ℤ := if V=0 then [0] else [1,((-U/V).val:ℤ)]
    ∃ z haltPC, BoundedPath P ⟨pc,m⟩ ⟨haltPC,z⟩ (2000*((primeBase y).card+1)^3*(w+1)^3) B ∧
      P.getD haltPC .halt=.halt ∧ outputMatches z out ∧ DLAttempt γ α q out ∧
      (out=[0] ↔ V=0) := by
  obtain ⟨z,pc_,path,_above,halt,enc,valid,fail⟩ := accepted_output_located γ α order divides simple member small t smooth m loc L fit room st safe
  exact ⟨z,pc_,path,halt,enc,valid,fail⟩

end ANTLocal.Ch15.SEDLReadout
