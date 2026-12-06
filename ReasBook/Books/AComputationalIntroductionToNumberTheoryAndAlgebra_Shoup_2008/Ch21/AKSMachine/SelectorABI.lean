/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.AKSCore
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.Selector
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Remark_21_2_1_Admissibility

@[expose] public section
namespace AKS.IntProgram

open ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (deterministicCode)
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final)
open ANT.Ch4.TwoSquaresMachine.Timing (Occurs)
open CRT.BinaryInverse (fromNat stagedMove stagedMove_run)

def selectorClear := stagedMove true (fromNat 400) (fromNat 400) (fromNat 70)

/-- On the route to the congruence trials, restore binary heap cells and
initialize the shared trial index. The other two routes skip this code. -/
def selectorABICode (pc prime composite guard : ℕ) : Program :=
  AKS.SelectorRAM.selectorCode pc prime composite (pc+46) ++
    (deterministicCode (selectorClear.emit (pc+46)) ++
      [assign (imm 1) trialReg, jump guard])

theorem selectorABICode_length (pc prime composite guard : ℕ) :
    (selectorABICode pc prime composite guard).length=57 := rfl

theorem SavedInput.selectorDigits {n : ℕ} {m : Memory} (saved : SavedInput n m)
    (hn : n≠0) : AKS.SelectorRAM.Digits n (inputBase n.size) m := by
  refine ⟨saved.base,saved.length,saved.order,by unfold inputBase; omega,?_⟩
  intro i il
  rw [saved.word i il,binaryDigits,if_neg hn,Nat.getD_digits n i (b:=2) (by decide)]

structure SelectorABIResult (n : ℕ) (m : Memory) : Prop where
  saved : SavedInput n m
  selected : m selectedReg=(aksAdmissibleR n:ℤ)
  residue : m residueReg=((n%aksAdmissibleR n:ℕ):ℤ)
  ready : (aksAdmissibleR n ≠ n ∧ ¬1 < n.gcd (aksAdmissibleR n)) →
    HighBits m ∧ m trialReg=1

theorem selectorABI_run {P : Program} {pc prime composite guard n B : ℕ} {m : Memory}
    (placed : Placed P pc (selectorABICode pc prime composite guard)) (hn : 1 < n)
    (saved : SavedInput n m) (bits : HighBits m) (bounded : StoreBound B m)
    (space : AKS.SelectorRAM.selectorScratchBound n (inputBase n.size) ≤ B) :
    ∃ out, BoundedPath P ⟨pc,m⟩
      ⟨AKS.SelectorRAM.exitPC n (aksAdmissibleR n) prime composite guard,out⟩
      (AKS.SelectorRAM.selectorTicks n+426) B ∧ SelectorABIResult n out := by
  have site : Placed P pc (AKS.SelectorRAM.selectorCode pc prime composite (pc+46) ++
      (deterministicCode (selectorClear.emit (pc+46)) ++ [assign (imm 1) trialReg, jump guard])) := placed
  obtain ⟨head,tail⟩ := placed_append site
  obtain ⟨clear,finish⟩ := placed_append tail
  have locate : Occurs P (pc+46) selectorClear := by
    intro i
    exact clear i.val (by simpa only [show (deterministicCode (selectorClear.emit (pc+46))).length=
      selectorClear.length by rfl] using i.isLt)
  have store := saved.selectorDigits (by omega : n≠0)
  obtain ⟨mid,runSelect,selected,residue,kept⟩ :=
    AKS.SelectorRAM.selector_run head hn store bounded space
  have savedMid : SavedInput n mid := by
    apply saved.frame
    intro i hi
    apply kept
    unfold AKS.SelectorRAM.Preserved AKS.SelectorRAM.Selected AKS.SelectorRAM.Residue
      AKS.SelectorRAM.WorkLo AKS.SelectorRAM.WorkHi
    change (50 ≤ i ∧ i ≤ 53) ∨ (_ ≤ i ∧ i < _) at hi
    unfold inputBase at hi
    omega
  by_cases equal : aksAdmissibleR n=n
  · refine ⟨mid,boundedPath_mono (a:=AKS.SelectorRAM.selectorTicks n) ?_ (by omega),⟨savedMid,selected,residue,?_⟩⟩
    · simpa [AKS.SelectorRAM.exitPC,equal] using runSelect
    · intro h
      exact (h.1 equal).elim
  by_cases factor : 1 < n.gcd (aksAdmissibleR n)
  · refine ⟨mid,boundedPath_mono (a:=AKS.SelectorRAM.selectorTicks n) ?_ (by omega),⟨savedMid,selected,residue,?_⟩⟩
    · simpa [AKS.SelectorRAM.exitPC,equal,factor] using runSelect
    · intro h
      exact (h.2 factor).elim
  have selectRun : BoundedPath P ⟨pc,m⟩ ⟨pc+46,mid⟩ (AKS.SelectorRAM.selectorTicks n) B := by
    simpa [AKS.SelectorRAM.exitPC,equal,factor] using runSelect
  have room : 400+70 ≤ B := by
    unfold AKS.SelectorRAM.selectorScratchBound inputBase at space
    omega
  obtain ⟨clean,cleanRun,cleared⟩ := stagedMove_run P (pc+46) 400 400 70 B mid true
    (fromNat 400) (fromNat 400) (fromNat 70) locate
    (by simp [fromNat,ANTLocal.IntRAM.read]) (by simp [fromNat,ANTLocal.IntRAM.read])
    (by simp [fromNat,ANTLocal.IntRAM.read]) (Or.inr (by decide)) (Or.inr (by decide))
    room room (Or.inl le_rfl) (boundedPath_final selectRun)
  let out := Function.update clean trialReg 1
  have done0 := finish 0 (by simp)
  have done1 := finish 1 (by simp)
  simp only [List.getD_cons_zero,List.getD_cons_succ,Nat.add_zero] at done0 done1
  have s0 : BoundedPath P ⟨pc+55,clean⟩ ⟨pc+56,out⟩ 1 B :=
    assign_path done0 rfl (boundedPath_final cleanRun) (by change 1 ≤ B; omega)
  have s1 : BoundedPath P ⟨pc+56,out⟩ ⟨guard,out⟩ 1 B :=
    jump_path done1 (boundedPath_final s0)
  have finalRun : BoundedPath P ⟨pc,m⟩ ⟨guard,out⟩ (AKS.SelectorRAM.selectorTicks n+426) B :=
    boundedPath_trans selectRun (boundedPath_trans cleanRun (boundedPath_trans s0 s1))
  have same (i : ℕ) (outside : i < 400 ∨ 470 ≤ i) (low : i < 56 ∨ 259 ≤ i) : out i = mid i := by
    rw [show out i=clean i by exact Function.update_of_ne (by change i≠56; omega) _ _]
    apply cleared.frame i
    · change i≠121
      omega
    · change i≠122
      omega
    · change i≠123
      omega
    · exact outside
  have finalSaved : SavedInput n out := by
    apply savedMid.frame
    intro i hi
    apply same
    all_goals
      change (50 ≤ i ∧ i ≤ 53) ∨ (_ ≤ i ∧ i < _) at hi
      unfold inputBase at hi
      omega
  have finalBits : HighBits out := by
    intro i hi
    by_cases inside : 400 ≤ i ∧ i < 470
    · have cell := cleared.data (i-400) (by omega)
      rw [show 400+(i-400)=i by omega] at cell
      have zero := cell
      change clean i=0 at zero
      rw [show out i=clean i by exact Function.update_of_ne (by change i≠56; omega) _ _,zero]
      exact ⟨le_rfl,by decide⟩
    · rw [same i (by omega) (Or.inr hi)]
      have keeps : AKS.SelectorRAM.Preserved i := by
        change i≠54 ∧ i≠55 ∧ (i < 400 ∨ 469 < i)
        omega
      rw [kept i keeps]
      exact bits i hi
  refine ⟨out,by simpa [AKS.SelectorRAM.exitPC,equal,factor] using finalRun,
    ⟨finalSaved,(same _ (by decide) (by decide)).trans selected,
      (same _ (by decide) (by decide)).trans residue,
      fun _ => ⟨finalBits,Function.update_self _ _ _⟩⟩⟩

end AKS.IntProgram
end
