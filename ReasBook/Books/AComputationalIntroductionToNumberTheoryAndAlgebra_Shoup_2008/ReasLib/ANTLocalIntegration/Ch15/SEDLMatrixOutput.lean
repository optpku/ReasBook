/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLQuotientProduct
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLWeightedResult
import Mathlib.Tactic

/-! Execute SEDL matrix elimination, choose the first nonpivot row, and halt
with the exact length-prefixed tagged answer. -/
@[expose] public section
namespace ANTLocal.Ch15.SEDLReadout
open ANTLocal.IntRAM AKS.IntProgram AKS.IntProgram.Cyclic
open ANT.Ch4.AdaptiveDivision.StoreSafety
open CRT.BitRAM hiding bank
open CRT.BinaryMerge
open ANT.Ch4.TwoSquaresMachine.Timing (Occurs)
open ANT.Ch4.InverseMachine (boundedPath_final)
open ANTLocal.Ch15.SEDLElim
open ANTLocal.Ch15.SEDLQuotient

def kernelCode (pc : ℕ) : Program := matrixCode pc ++ freeSearch (pc+499)
def powerTape (pc : ℕ) : Program := ANTLocal.RandomIntRAM.deterministicCode (fermatPower.emit pc)

def readout (pc : ℕ) : Program :=
  kernelCode pc ++ (denominatorGate (pc+504) (pc+518) (pc+523) ++
    (SEDLOutput.failureCode ++ (start (pc+523) ++ (powerTape (pc+690) ++ quotientCode (pc+1140)))))

private theorem powSize : SizedBlock fermatPower :=
  seq_sized (fun _ => rfl) (seq_sized (fun _ => rfl) (seq_sized (fun _ => rfl)
    (seq_sized (fun _ => rfl) (seq_sized (fun _ => rfl)
      (seq_sized (seq_sized (fun _ => rfl) exponent_core_sized) (fun _ => rfl))))))

private structure Sites (P : Program) (pc : ℕ) : Prop where
  kernel : Placed P pc (kernelCode pc)
  guard : Placed P (pc+504) (denominatorGate (pc+504) (pc+518) (pc+523))
  fail : Placed P (pc+518) SEDLOutput.failureCode
  prep : Placed P (pc+523) (start (pc+523))
  pow : Occurs P (pc+690) fermatPower
  final_ : Placed P (pc+1140) (quotientCode (pc+1140))

set_option maxRecDepth 10000 in
private theorem sites {P : Program} {pc : ℕ} (loc : Placed P pc (readout pc)) : Sites P pc := by
  have ka := placed_append (xs:=kernelCode pc) loc
  have kl : (kernelCode pc).length=504 := by
    simp only [kernelCode,matrixCode,List.length_append,columnCode_length]
    rfl
  have r1 := ka.2
  rw [kl] at r1
  have ga := placed_append (xs:=denominatorGate (pc+504) (pc+518) (pc+523)) r1
  have r2 := ga.2
  rw [show (denominatorGate (pc+504) (pc+518) (pc+523)).length=14 by rfl,Nat.add_assoc] at r2
  have fa := placed_append (xs:=SEDLOutput.failureCode) r2
  have r3 := fa.2
  rw [show SEDLOutput.failureCode.length=5 by rfl,Nat.add_assoc] at r3
  have sa := placed_append (xs:=start (pc+523)) r3
  have sl (j : ℕ) : (start j).length=167 := by
    have ml (k : ℕ) : (mulTape k).length=146 := by
      simp only [mulTape,List.length_append,ANTLocal.RandomIntRAM.deterministicCode,List.length_map]
      rfl
    simp only [start,negCall,List.length_append,ml]
    rfl
  have r4 := sa.2
  rw [sl,Nat.add_assoc] at r4
  have pa := placed_append (xs:=powerTape (pc+690)) r4
  have len : (powerTape (pc+690)).length=450 := powSize (pc+690)
  have last := pa.2
  rw [len,Nat.add_assoc] at last
  exact ⟨ka.1,ga.1,fa.1,sa.1,fun i => pa.1 i.val (by rw [len]; exact i.isLt),last⟩

def ticks (n d w : ℕ) : ℕ :=
  (6+d*(4+columnTicks n d w)+4*n)+(8+7*w)+(negTicks w+17)+inverseTicks w+(7+mulTicks w+(30+42*w))

set_option maxRecDepth 10000 in
theorem readout_run_located {P : Program} {pc q w B n d tab flags k : ℕ} [Fact q.Prime]
    (more : d<n) (A : Fin n → Fin d → ZMod q) (u v : Fin n → ZMod q) (m : Memory)
    (loc : Placed P pc (readout pc)) (L : TableLayout w n (d+2) tab flags B)
    (fit : 2*q≤2^w) (room : ∀ c : Fin d, tab+c.val*(2*w)+n*((d+2)*(2*w))+w≤B)
    (st : MatrixState m w tab flags k (initial A) u v) (safe : StoreBound B m) :
    let s := sweep (initial A) (List.finRange d)
    ∃ i ∈ s.free, (∀ j∈s.free, i ≤ j) ∧ s.witness i i≠0 ∧
      let U := column s u i
      let V := column s v i
      ∃ z haltPC, BoundedPath P ⟨pc,m⟩ ⟨haltPC,z⟩ (ticks n d w) B ∧ pc≤haltPC ∧ P.getD haltPC .halt=.halt ∧
        outputMatches z (if V=0 then [0] else [1,((-U/V).val:ℤ)]) := by
  let s := sweep (initial A) (List.finRange d)
  dsimp only
  have p := sites loc
  obtain ⟨a,i,rows,ast,idx,live,first,diag,_,_,_⟩ := relation_kernel_run more A u v m p.kernel L fit room st safe
  obtain ⟨b,guard,bst,up,vp⟩ := denominator_gate_run i a p.guard L fit ast idx (boundedPath_final rows)
  have cap := L.endFlags
  have va := entry_room L i.isLt (show d+1<d+2 by omega)
  have top := (entry_high L i (d+1)).trans (by omega : entry tab w (d+2) i (d+1)≤B)
  refine ⟨i,live,first,diag,?_⟩
  by_cases null : column s v i=0
  · rw [if_pos null] at guard ⊢
    obtain ⟨z,fin,out,halt⟩ := SEDLOutput.failure_run p.fail (by unfold stopAt at top; omega) (boundedPath_final guard)
    exact ⟨z,_,boundedPath_mono (boundedPath_trans rows (boundedPath_trans guard fin)) (by unfold ticks; omega),by omega,halt,out⟩
  · rw [if_neg null] at guard ⊢
    obtain ⟨c,prep,ready⟩ := start_run s u v i b p.prep L fit bst up vp (boundedPath_final guard)
    obtain ⟨x,power,inv⟩ := inverse_run (column s u i) (column s v i) null c p.pow L.width top fit
      (entry_high L i (d+1)) (by omega) ready (boundedPath_final prep)
    obtain ⟨z,fin,out,halt⟩ := quotient_output_run (column s u i) (column s v i) x p.final_ inv L.width top fit
      (boundedPath_final power)
    have all := boundedPath_trans rows (boundedPath_trans guard (boundedPath_trans prep (boundedPath_trans power fin)))
    exact ⟨z,_,boundedPath_mono all (by unfold ticks; omega),by omega,halt,out⟩

set_option maxRecDepth 10000 in
theorem readout_run {P : Program} {pc q w B n d tab flags k : ℕ} [Fact q.Prime]
    (more : d<n) (A : Fin n → Fin d → ZMod q) (u v : Fin n → ZMod q) (m : Memory)
    (loc : Placed P pc (readout pc)) (L : TableLayout w n (d+2) tab flags B)
    (fit : 2*q≤2^w) (room : ∀ c : Fin d, tab+c.val*(2*w)+n*((d+2)*(2*w))+w≤B)
    (st : MatrixState m w tab flags k (initial A) u v) (safe : StoreBound B m) :
    let s := sweep (initial A) (List.finRange d)
    ∃ i ∈ s.free, (∀ j∈s.free, i ≤ j) ∧ s.witness i i≠0 ∧
      let U := column s u i
      let V := column s v i
      ∃ z haltPC, BoundedPath P ⟨pc,m⟩ ⟨haltPC,z⟩ (ticks n d w) B ∧ P.getD haltPC .halt=.halt ∧
        outputMatches z (if V=0 then [0] else [1,((-U/V).val:ℤ)]) := by
  obtain ⟨i,live,first,diag,z,pc_,path,_above,halt,enc⟩ := readout_run_located more A u v m loc L fit room st safe
  exact ⟨i,live,first,diag,z,pc_,path,halt,enc⟩

/-- Three extra nested bit loops account for the final field inversion. -/
theorem readout_ticks_bound (d w : ℕ) : ticks (d+1) d w ≤ 2000*(d+1)^3*(w+1)^3 := by
  unfold ticks columnTicks elimRowTicks negTicks rowTicks mulTicks cellTicks wordTicks inverseTicks
    ANTLocal.Ch15.SEDLTrialMachine.powerCost exponentCoreTicks exponentRoundTicks productTicks
    vectorMoveTicks convolutionTicks addressedTicks coefficientTicks vectorCells
  ring_nf
  omega

open ANTLocal.SmoothRelations

/-- For actual accepted factorizations, a nonzero denominator leads to the
correct discrete logarithm. The zero event is exactly the computed [0] tag. -/
theorem readout_correct {P : Program} {pc p q w B n d tab flags k : ℕ} [Fact p.Prime] [Fact q.Prime]
    (more : d<n) (γ α : (ZMod p)ˣ) (ord : orderOf γ=q) (divides : q∣p-1)
    (simple : ¬q^2∣p-1) (member : α∈Subgroup.zpowers γ)
    (trials : Fin n → Trial p q) (primes : Fin d → (ZMod p)ˣ) (e : Fin n → Fin d → ℕ)
    (factors : ∀ i, candidate γ α (trials i)=∏ j,primes j^(e i j))
    (m : Memory) (loc : Placed P pc (readout pc)) (L : TableLayout w n (d+2) tab flags B)
    (fit : 2*q≤2^w) (room : ∀ c : Fin d, tab+c.val*(2*w)+n*((d+2)*(2*w))+w≤B)
    (st : MatrixState m w tab flags k (initial (fun i j => (e i j : ZMod q)))
      (fun i => (trials i).1) (fun i => (trials i).2.1)) (safe : StoreBound B m) :
    let s := sweep (initial (fun i j => (e i j : ZMod q))) (List.finRange d)
    ∃ i ∈ s.free, (∀ j∈s.free, i ≤ j) ∧ s.witness i i ≠ 0 ∧
      ∃ z haltPC out, BoundedPath P ⟨pc,m⟩ ⟨haltPC,z⟩ (ticks n d w) B ∧ P.getD haltPC .halt=.halt ∧
        outputMatches z out ∧ DLAttempt γ α q out ∧
        (out=[0] ↔ column s (fun i => (trials i).2.1) i=0) := by
  let s := sweep (initial (fun i j => (e i j : ZMod q))) (List.finRange d)
  dsimp only
  obtain ⟨i,live,first,diag,z,pc',ran,halt,output⟩ :=
    readout_run more _ _ _ m loc L fit room st safe
  obtain ⟨j,active,minimal,_,valid⟩ := SEDLUnits.kernel_log_output more γ α ord divides simple member trials primes e factors
  have eq : i=j := le_antisymm (first _ active) (minimal _ live)
  subst j
  let U := column s (fun t => (trials t).1) i
  let V := column s (fun t => (trials t).2.1) i
  change outputMatches z (if V=0 then [0] else [1,((-U/V).val:ℤ)]) at output
  change V≠0 → DLSuccess γ α q [1,((-U/V).val:ℤ)] at valid
  refine ⟨i,live,first,diag,z,pc',_,ran,halt,output,?_,?_⟩
  · by_cases h : V=0
    · exact Or.inl (if_pos h)
    · rw [if_neg h]
      exact Or.inr (valid h)
  · change (if V=0 then [0] else [1,((-U/V).val:ℤ)])=[0] ↔ V=0
    by_cases h : V=0 <;> simp [h]

end ANTLocal.Ch15.SEDLReadout
