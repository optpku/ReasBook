/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.BatchRead
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.FrobeniusBatch
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.FrobeniusBudget
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_5_1_DdfLoop
import Mathlib.Tactic

/-! Execute the Frobenius-table producer and feed its actual terminal state
into the DDF loop without halting or reloading a serialized output. -/
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial EdFComplexity ANTLocal.Computation ANTLocal.Ch20.EDFMachine

def canonicalDdfLayout (d : ℕ) (positive : 0 < d) : TableLayout :=
  ⟨d,Nat.sqrt d+2,positive,(sqrt_table_length d).1,(sqrt_table_length d).2.1⟩

def frobeniusDdfTail (e : ℕ) : FieldRAM.Program := batchReadCode e ++ preparedDdfCode (e+78)
def frobeniusDdfCode (e : ℕ) : Program := frobeniusBatchCode e ++ deterministic (frobeniusDdfTail (e+454))

private theorem raw_fetch {P : Program} {e : ℕ} {xs : FieldRAM.Program} (placed : Placed P e (deterministic xs)) :
    ∀ i < xs.length, (RandomFieldRAM.deterministicCode P)[e+i]?=xs[i]? := by
  intro i hi
  have got : P[e+i]?=some (det xs[i]) := by
    simpa [deterministic,List.getElem?_map,List.getElem?_eq_getElem hi] using placed i (by simpa [deterministic] using hi)
  simpa only [List.getElem?_eq_getElem hi] using det_fetch got

attribute [local irreducible] FieldRAM.run

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1000000 in
/-- From a ready modular-composition input port, this linked suffix computes
all baby/giant rows in memory, runs DDF, and halts with the canonical compact
output. Its cumulative extra cost is cubic and its entire workspace is
bounded at the source `d(sqrt(d)+1)` scale. -/
theorem frobenius_ddf_run {F : Type*} [Field F] [Fintype F] [DecidableEq F] (D : DdfLoop F)
    (P : Program) (I : FieldRAM.Input F) (t e src p temp : ℕ) (xq : F[X])
    (w : TableLayout) (weq : w=canonicalDdfLayout D.f.natDegree D.degree_pos)
    (small : xq.natDegree < D.f.natDegree) (image : AdjoinRoot.mk D.f xq=AdjoinRoot.root D.f ^ Fintype.card F)
    (loc : Placed P e (frobeniusDdfCode e)) (s : State F) (entry : FieldRAM.run (RandomFieldRAM.deterministicCode P) I t=s)
    (st : BabyAt s e src (Nat.sqrt D.f.natDegree+1) D.f xq 1)
    (args : ComposeArgs s src p temp (Nat.sqrt D.f.natDegree+1) (Nat.sqrt D.f.natDegree+1))
    (input : ∀ i < (Nat.sqrt D.f.natDegree+1)*(Nat.sqrt D.f.natDegree+1), s.fields (p+i)=((X : F[X])%ₘD.f).coeff i)
    (free : ∀ i, p+(Nat.sqrt D.f.natDegree+1)*(Nat.sqrt D.f.natDegree+1) ≤ i → s.fields i=0)
    (above : w.cap ≤ src) (cap : src ≤ w.cap+(9*D.f.natDegree+3))
    (packed : p=src+(Nat.sqrt D.f.natDegree+1)*D.f.natDegree)
    (scratch : temp=p+(w.m+1)*((Nat.sqrt D.f.natDegree+1)*(Nat.sqrt D.f.natDegree+1))) :
    ∃ ticks L, let z := FieldRAM.run (RandomFieldRAM.deterministicCode P) I (t+ticks)
               z.status=.done ∧ factorizationOutput (FieldRAM.readOutput z) L ∧ distinctDegreeDecomposition D.f L ∧
               z.fieldOps ≤ s.fieldOps+272*D.f.natDegree^3 ∧
               z.fieldSpace ≤ max s.fieldSpace (74*D.f.natDegree*(Nat.sqrt D.f.natDegree+1)) := by
  let d := D.f.natDegree
  let k := Nat.sqrt d
  let h := k+1
  let stride := h*h
  let raw := RandomFieldRAM.deterministicCode P
  have deq : w.degree=d := by rw [weq];rfl
  have mw : w.m=k+2 := by rw [weq];rfl
  have m : w.m=h+1 := mw
  have n : w.n=d+1 := by rw [TableLayout.n,deq]
  have sLimit : w.m ≤ 2*(Nat.sqrt w.degree+1) := by rw [mw,deq];dsimp [k];omega
  have more : d < stride := Nat.lt_succ_sqrt d
  have room : w.n ≤ h*h := by change d < h*h at more;omega
  have base : 9*d+3 ≤ w.cap := by
    have start := w.table_start
    unfold DdfMachine.factorFieldBase at start; omega
  have flen : (frobeniusBatchCode e).length=454 := by
    rw [frobeniusBatchCode,List.length_append,List.length_append];rfl
  obtain ⟨producer,reader⟩ := placed_append loc
  rw [flen] at reader
  obtain ⟨move,ddf⟩ := @table_placed_parts _ raw _ _ (e+454) (show ∀ j < (frobeniusDdfTail (e+454)).length,_ from raw_fetch reader)
  obtain ⟨vt,done,bRows,gRows,fee,space⟩ := frobenius_batch_run P I t e src p temp h k D.f xq D.monic D.degree_pos
    more.le small image producer s entry st args input free (base.trans above) packed (by simpa [mw] using scratch)
  let T := t+vt
  let stepPoly := composeIterates D.f xq w.m
  let G := fun j => composeIterates D.f stepPoly j
  let H := fun j => if j=0 then (X : F[X]) else composeIterates D.f xq j
  have gData i (hi : i < h) j (hj : j < h*h) :
      (FieldRAM.run raw I T).fields (src+h*w.degree+w.m*(h*h)+i*(h*h)+j)=(G (i+1)).coeff j := by
    rw [deq,←packed,mw];simpa only [G,stepPoly,mw] using gRows i hi j hj
  have bData i (hi : i < h) j (hj : j < h*h) :
      (FieldRAM.run raw I T).fields (src+h*w.degree+(i+1)*(h*h)+j)=(H (i+1)).coeff j := by
    rw [deq,←packed];simpa [H] using bRows i hi j hj
  obtain ⟨mt,pp,live,r60,r64,low,giants,babies,mo,ms⟩ := batch_read_run raw I T (e+454) h src w m room
    (by omega) D.f D.monic deq G H (by simp [H]) move done.pc done.go (done.ctrl.width.trans deq.symm) done.width
    done.source (fun j hj => done.modulus j (by omega)) gData bData
  have baby j := composeIterates_spec D.f xq D.monic 1 j (by simpa using image)
  have giant j := composeIterates_spec D.f stepPoly D.monic w.m j (by simpa [stepPoly] using (baby w.m).2)
  have degree : D.f.degree < (w.n : ℕ) := by rw [degree_eq_natDegree D.monic.ne_zero,Nat.cast_lt];omega
  let U := T+mt
  obtain ⟨rt,L,halt,encoded,correct,op2,ram2⟩ := prepared_ddf_run D raw I U ((e+454)+78) w deq sLimit G H
    (fun j _ _ => AdjoinRoot.mk_eq_mk.mp (by simpa [G,AdjoinRoot.mk_X] using (giant j).2))
    (fun i _ => by apply AdjoinRoot.mk_eq_mk.mp; by_cases eq : i=0
                   · simp [H,eq,AdjoinRoot.mk_X]
                   · simpa [H,eq,AdjoinRoot.mk_X] using (baby i).2)
    (fun j _ _ => (giant j).1.trans degree)
    (fun i _ => by by_cases eq : i=0
                   · rw [show H i=X by simp [H,eq],degree_X];exact Nat.cast_lt.mpr (show 1 < w.n by rw [n];exact Nat.succ_lt_succ D.degree_pos)
                   · simpa only [H,if_neg eq] using (baby i).1.trans degree)
    ddf pp live r60 r64 low giants babies
  have dt : t+(vt+mt+rt)=U+rt := by dsimp [U,T];omega
  refine ⟨vt+mt+rt,L,?_⟩;dsimp only;rw [dt]
  refine ⟨halt,encoded,correct,?_,?_⟩
  · have charges := (frobenius_batch_budget 2 d k D.degree_pos (by dsimp [k];omega)).1
    change (FieldRAM.run raw I T).fieldOps=s.fieldOps+2*(4*d*d*h)+(2*k+2)*(h*(4*d*d+2*d*h)) at fee
    change (FieldRAM.run raw I U).fieldOps=(FieldRAM.run raw I T).fieldOps at mo
    change (FieldRAM.run raw I (U+rt)).fieldOps ≤ (FieldRAM.run raw I U).fieldOps+72*d^3 at op2
    change (FieldRAM.run raw I (U+rt)).fieldOps ≤ s.fieldOps+272*d^3
    change 2*(4*d*d*h)+(2*k+2)*(h*(4*d*d+2*d*h))+(2*(k+1))*d ≤ (100*2)*d^3 at charges
    omega
  · have previous := (frobenius_batch_budget 2 d k D.degree_pos (by dsimp [k];omega)).2
    change 9*d+3+h*d+(2*(k+1)+1)*(h*h)+1 ≤ (18+8*2)*d*h at previous
    have baseCap := w.space_bound sLimit
    rw [deq] at baseCap
    change w.cap ≤ 40*d*h at baseCap
    have wrap : w.m+h=2*(k+1)+1 := by dsimp [h];omega
    change (FieldRAM.run raw I T).fieldSpace ≤ max s.fieldSpace (p+(k+2)*(h*h)+(k+1)*(h*h)+1) at space
    change (FieldRAM.run raw I U).fieldSpace ≤ max (FieldRAM.run raw I T).fieldSpace (src+h*w.degree+(w.m+h)*(h*h)) at ms
    change (FieldRAM.run raw I (U+rt)).fieldSpace ≤ max (FieldRAM.run raw I U).fieldSpace (40*d*h) at ram2
    change (FieldRAM.run raw I (U+rt)).fieldSpace ≤ max s.fieldSpace (74*d*h)
    rw [←mw,show k+1=h from rfl,Nat.add_assoc p (w.m*(h*h)) (h*(h*h)),←Nat.add_mul] at space
    rw [wrap] at space ms;rw [deq] at ms
    have q : 74*d*h=40*d*h+(18+8*2)*d*h := by ring
    change p=src+h*d at packed
    change src ≤ w.cap+(9*d+3) at cap
    rw [q];omega

end ANTLocal.Ch20.FastFactor
