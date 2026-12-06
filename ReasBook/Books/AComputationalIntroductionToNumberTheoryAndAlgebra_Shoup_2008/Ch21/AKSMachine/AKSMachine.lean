/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.AKSCertificate
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.AKSTrial
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.AKSTrialControl
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.AKSEmit
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.PerfectPowers
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.SelectorABI
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Remark_21_2_1_Admissibility
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Theorem_21_3_4_AksProcedure

@[expose] public section
namespace AKS.IntProgram

open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final registerWrite_path)
open AKS.PowerRAM

abbrev powersPC := bootLength
abbrev selectPC := (167:ℕ)
abbrev guardPC := (224:ℕ)
abbrev performPC := (230:ℕ)
abbrev incrementPC := (694:ℕ)
abbrev primePC := (696:ℕ)
abbrev compositePC := (701:ℕ)

def advanceCode (entry : ℕ) : Program :=
  [.arithmetic .add (reg trialReg) (imm 1) (dst trialReg), jump entry]

/-- Shoup's AKS test as a finite integer RAM program. Large integers remain
in binary arrays throughout the power test and polynomial arithmetic. -/
def aksProgram : Program :=
  bootCode ++
  (powerStageCode powersPC compositePC selectPC ++
  (selectorABICode selectPC primePC compositePC guardPC ++
  (trialGuardCode primePC ++
  (trialTape performPC incrementPC compositePC ++
  (advanceCode guardPC ++ (emitVerdict true ++ emitVerdict false))))))

def machineStorage (L r : ℕ) : ℕ := 1000*(4096+r+L)^4

structure MemoryRooms (n : ℕ) : Prop where
  boot : workBase n.size+degreeBound n+2 ≤ machineStorage n.size (aksAdmissibleR n)
  powers : workBase n.size+5*(n.size*n.size) ≤ machineStorage n.size (aksAdmissibleR n)
  select : AKS.SelectorRAM.selectorScratchBound n (inputBase n.size) ≤
    machineStorage n.size (aksAdmissibleR n)
  congruence : trialStop n.size (aksAdmissibleR n) ≤ machineStorage n.size (aksAdmissibleR n)
  guard : (aksAdmissibleR n+1+2*n.size)^2 ≤ machineStorage n.size (aksAdmissibleR n)
  index : aksAdmissibleR n+1 ≤ machineStorage n.size (aksAdmissibleR n)

theorem memory_rooms (n : ℕ) : MemoryRooms n := by
  let L := n.size
  let r := aksAdmissibleR n
  let top := 4096+r+L
  have tmin : 1 ≤ top := by dsimp [top];omega
  have squares : top^2 ≤ top^4 := Nat.pow_le_pow_right tmin (by decide)
  have enough : 100*top^2≤1000*top^4 := by omega
  have data := (trialStop_le L r).trans enough
  have squareUp : (r+1+2*L)^2≤(2*top)^2 :=
    Nat.pow_le_pow_left (by dsimp [top];omega) _
  have indexUp : r+1 ≤ top^2 := by
    have u : top^1 ≤ top^2 := Nat.pow_le_pow_right tmin (by decide)
    rw [pow_one] at u
    exact (show r+1 ≤ top by dsimp [top];omega).trans u
  have squareEq : (2*top)^2=4*top^2 := by ring
  rw [squareEq] at squareUp
  refine ⟨?_,?_,?_,data,squareUp.trans (by change 4*top^2 ≤ 1000*top^4; omega),?_⟩
  · change workBase L+degreeBound n+2≤1000*top^4
    have base : workBase L+degreeBound n+2≤100*top^2 := by
      change workBase L+4*L^2+2≤100*top^2
      unfold workBase inputBase top
      nlinarith only [Nat.zero_le L,Nat.zero_le r,Nat.zero_le (r*r),Nat.zero_le (L*r),Nat.zero_le (L*L)]
    exact base.trans enough
  · change workBase L+5*(L*L)≤1000*top^4
    have base : workBase L+5*(L*L)≤100*top^2 := by
      unfold workBase inputBase top
      nlinarith only [Nat.zero_le L,Nat.zero_le r,Nat.zero_le (r*r),Nat.zero_le (L*r),Nat.zero_le (L*L)]
    exact base.trans enough
  · change inputBase L+L+4*r^2+degreeBound n+32≤1000*top^4
    have base : inputBase L+L+4*r^2+4*L^2+32≤100*top^2 := by
      unfold inputBase top
      nlinarith only [Nat.zero_le L,Nat.zero_le r,Nat.zero_le (r*r),Nat.zero_le (L*r),Nat.zero_le (L*L)]
    exact base.trans enough
  · change r+1≤1000*top^4
    omega

theorem instruction_budget (n : ℕ) (hn : 1<n) :
    (5*n.size+17) + powerStageTime n + (AKS.SelectorRAM.selectorTicks n+426) +
      (aksLoopBound n (aksAdmissibleR n)*(perTrialTicks n.size (aksAdmissibleR n)+8)+6) + 4 ≤
      20000*machineBudget n.size (aksAdmissibleR n) := by
  let L := n.size
  let r := aksAdmissibleR n
  have rPos : 1 ≤ r := (aksAdmissibleR_spec n hn).1.le
  have lPos : 1 ≤ L := Nat.size_pos.mpr (by omega)
  have hp : powerStageTime n≤200*(L+1)^6 := powerStageTime_poly n
  have hcast : 14*L+7*r+32*L^2+24 ≤ 70*(L+1)^2+70*(r+1) := by
    nlinarith only [Nat.zero_le (L*L),Nat.zero_le L,Nat.zero_le r]
  have hselect := Nat.mul_le_mul_left (r+1) hcast
  have hsel : AKS.SelectorRAM.selectorTicks n≤1+70*((r+1)*(L+1)^2)+70*(r+1)^2 := by
    calc
      _ = 1+(r+1)*(14*L+7*r+32*L^2+24) := by
        unfold AKS.SelectorRAM.selectorTicks AKS.SelectorRAM.trialTicks
        change 1+(r+1)*(14*L+7*r+8*(4*L^2)+24)=_
        ring
      _ ≤ 1+(r+1)*(70*(L+1)^2+70*(r+1)) := Nat.add_le_add_left hselect 1
      _ = _ := by ring
  have htrial := Nat.mul_le_mul_left (aksLoopBound n r) (perTrialTicks_bound L r lPos rPos)
  have hloop : aksLoopBound n r*(perTrialTicks L r+8) ≤
      10000*((2*L*r.sqrt+1)*(r+1)^2*(L+1)^3) := by
    calc
      _ ≤ aksLoopBound n r*(10000*(r+1)^2*(L+1)^3) := htrial
      _ = _ := by rw [aksLoopBound]; change (2*L*r.sqrt+1)*(10000*(r+1)^2*(L+1)^3)=_; ring
  have a : 1≤(L+1)^7 := Nat.succ_le_of_lt (by positivity)
  have b : L≤(L+1)^7 := by
    have hm : (L+1)^1≤(L+1)^7 := Nat.pow_le_pow_right (Nat.succ_pos L) (by decide)
    rw [pow_one] at hm
    exact (Nat.le_succ _).trans hm
  have c : (L+1)^6≤(L+1)^7 := Nat.pow_le_pow_right (Nat.succ_pos L) (by decide)
  have s1 := Nat.zero_le ((r+1)^2)
  have s2 := Nat.zero_le ((r+1)*(L+1)^2)
  have s3 := Nat.zero_le ((2*L*r.sqrt+1)*(r+1)^2*(L+1)^3)
  change 5*L+17+powerStageTime n+(AKS.SelectorRAM.selectorTicks n+426)+
    (aksLoopBound n r*(perTrialTicks L r+8)+6)+4≤20000*machineBudget L r
  unfold machineBudget
  omega

theorem TrialReady.frame {n j : ℕ} {m t : Memory}
    (h : TrialReady n j m)
    (same : ∀ i, (50 ≤ i ∧ i≤56) ∨ (259 ≤ i) → t i=m i) : TrialReady n j t := by
  have nHigh : 259 ≤ inputBase n.size := by unfold inputBase;omega
  refine ⟨h.saved.frame (fun i hi => same i (by
    change (50 ≤ i ∧ i≤53) ∨ (inputBase n.size ≤ i ∧ i < inputBase n.size+n.size) at hi
    omega)),?_,?_,?_,?_⟩
  · exact (same _ (.inl (by decide))).trans h.selected
  · exact (same _ (.inl (by decide))).trans h.residue
  · exact (same _ (.inl (by decide))).trans h.index
  · intro i lo hi
    rw [same _ (Or.inr lo)]
    exact h.heap i lo hi

theorem TrialReady.increment {n j : ℕ} {m : Memory} (h : TrialReady n j m) :
    TrialReady n (j+1) (Function.update m trialReg ((j+1:ℕ):ℤ)) := by
  have nHigh : 259 ≤ inputBase n.size := by unfold inputBase;omega
  refine ⟨h.saved.frame (fun i hi => Function.update_of_ne (by
    change (50 ≤ i ∧ i≤53) ∨ (inputBase n.size ≤ i ∧ i < inputBase n.size+n.size) at hi
    change i≠56
    omega) _ _),?_,?_,Function.update_self _ _ _,?_⟩
  · simpa [trialReg,selectedReg] using h.selected
  · simpa [trialReg,residueReg] using h.residue
  · intro i lo hi
    rw [Function.update_of_ne (by change i≠56;omega)]
    exact h.heap i lo hi

open scoped Classical in
theorem scan_machine_run (P : Program) (n : ℕ) (m : Memory) (hn : 1<n)
    (different : aksAdmissibleR n≠n) (cop : n.Coprime (aksAdmissibleR n))
    (begin : Placed P guardPC (trialGuardCode primePC))
    (trial : Placed P performPC (trialTape performPC incrementPC compositePC))
    (again : Placed P incrementPC (advanceCode guardPC))
    (ready : TrialReady n 1 m) (safe : StoreBound (machineStorage n.size (aksAdmissibleR n)) m) :
    ∃ t, BoundedPath P ⟨guardPC,m⟩
      ⟨if ∀ j∈Finset.Icc 1 (aksLoopBound n (aksAdmissibleR n)),
        aksCongruence n (aksAdmissibleR n) j then primePC else compositePC,t⟩
      (aksLoopBound n (aksAdmissibleR n)*(perTrialTicks n.size (aksAdmissibleR n)+8)+6)
      (machineStorage n.size (aksAdmissibleR n)) := by
  let r := aksAdmissibleR n
  let K := machineStorage n.size r
  have rooms := memory_rooms n
  have hL : 0<n.size := Nat.size_pos.mpr (by omega)
  have tc : aksLoopBound n r ≤ r := trial_bound_le_selected hn cop
  have tn : aksLoopBound n r < n := trial_bound_lt_input hn different cop
  apply trialScan_run P guardPC incrementPC primePC compositePC n r (perTrialTicks n.size r)
    K (TrialReady n) _ _ _ m ready safe
  · intro j jpos jb v h mv
    have cap : (j+2*n.size)^2 ≤ K :=
      (Nat.pow_le_pow_left (by omega : j+2*n.size ≤ r+1+2*n.size) _).trans rooms.guard
    obtain ⟨out,run,keep⟩ := trialGuard_run P guardPC primePC n r j K v begin hL jpos
      h.saved.length h.index h.selected cap mv
    exact ⟨out,run,h.frame (fun i hi => keep i (by omega) (by omega))⟩
  · intro j jpos jb v h mv
    obtain ⟨out,run,ready'⟩ := trialTape_run P performPC incrementPC compositePC n j K v
      trial hn cop (jb.trans tc) (jb.trans_lt tn) h rooms.congruence mv
    exact ⟨out,run,fun _ => ready'⟩
  · intro j jpos jb v h mv
    have atA := again 0 (by decide)
    have atB := again 1 (by decide)
    let out := Function.update v trialReg ((j+1:ℕ):ℤ)
    have pa : BoundedPath P ⟨incrementPC,v⟩ ⟨incrementPC+1,out⟩ 1 K :=
      registerWrite_path atA (congrArg some h.index) rfl (by simp [arithmetic]) rfl mv
        (by rw [Int.natAbs_natCast]; exact (Nat.succ_le_succ (jb.trans tc)).trans rooms.index)
    exact ⟨out,boundedPath_trans pa (jump_path atB (boundedPath_final pa)),h.increment⟩

theorem aksProgram_placed : Placed aksProgram 0 aksProgram := by
  intro i hi
  simp only [zero_add]

structure ProgramSites (P : Program) : Prop where
  boot : Placed P 0 bootCode
  power : Placed P powersPC (powerStageCode powersPC compositePC selectPC)
  select : Placed P selectPC (selectorABICode selectPC primePC compositePC guardPC)
  guard : Placed P guardPC (trialGuardCode primePC)
  trial : Placed P performPC (trialTape performPC incrementPC compositePC)
  advance : Placed P incrementPC (advanceCode guardPC)
  prime : Placed P primePC (emitVerdict true)
  composite : Placed P compositePC (emitVerdict false)

theorem aksProgram_sites : ProgramSites aksProgram := by
  have loc := aksProgram_placed
  unfold aksProgram at loc
  obtain ⟨boot,tail⟩ := placed_append loc
  rw [bootCode_length] at tail
  obtain ⟨power,tail⟩ := placed_append tail
  rw [powerStageCode_length] at tail
  obtain ⟨select,tail⟩ := placed_append tail
  rw [selectorABICode_length] at tail
  obtain ⟨guard,tail⟩ := placed_append tail
  rw [show (trialGuardCode primePC).length=6 from rfl] at tail
  obtain ⟨trial,tail⟩ := placed_append tail
  rw [trialTape_length] at tail
  obtain ⟨advance,tail⟩ := placed_append tail
  rw [show (advanceCode guardPC).length=2 from rfl] at tail
  obtain ⟨prime,composite⟩ := placed_append tail
  rw [show (emitVerdict true).length=5 from rfl] at composite
  exact ⟨boot,power,select,guard,trial,advance,prime,composite⟩

set_option maxHeartbeats 3500000 in
theorem aksProgram_verdict (n : ℕ) (hn : 1<n) :
    ∃ out, BoundedPath aksProgram ⟨0,inputMemory [(n:ℤ)]⟩
      ⟨if aks n then primePC else compositePC,out⟩
      ((5*n.size+17) + powerStageTime n + (AKS.SelectorRAM.selectorTicks n+426) +
        (aksLoopBound n (aksAdmissibleR n)*(perTrialTicks n.size (aksAdmissibleR n)+8)+6))
      (machineStorage n.size (aksAdmissibleR n)) := by
  classical
  let r := aksAdmissibleR n
  let K := machineStorage n.size r
  have rooms := memory_rooms n
  obtain ⟨boot,power,select,guard,trial,again,_,_⟩ := aksProgram_sites
  obtain ⟨m0,first,archive,bits⟩ := boot_run aksProgram n K hn boot rooms.boot
  obtain ⟨m1,powTrace,saved1,heap1⟩ :=
    power_stage_run aksProgram powersPC compositePC selectPC n K m0
      power archive hn rooms.powers (boundedPath_final first) bits
  by_cases pp : perfectPowerTest n = true
  · have reject : aks n=false := aks_on_power ((perfectPowerTest_spec n).mp pp)
    simp only [pp,if_true] at powTrace
    simp only [reject,Bool.false_eq_true,if_false]
    exact ⟨m1,boundedPath_mono (boundedPath_trans first powTrace) (by omega)⟩
  have nonpow : ¬ n.IsPerfectPower := fun p => pp ((perfectPowerTest_spec n).mpr p)
  have realPow : BoundedPath aksProgram ⟨powersPC,m0⟩ ⟨selectPC,m1⟩ (powerStageTime n) K := by
    simpa only [if_neg pp] using powTrace
  have beforeSelect := boundedPath_trans first realPow
  obtain ⟨m2,selectTrace,selectArgs⟩ := selectorABI_run select hn saved1 heap1
    (boundedPath_final realPow) rooms.select
  have verdict := aks_on_nonPower nonpow
  by_cases equal : aksAdmissibleR n=n
  · have ok : aks n=true := by rw [verdict,if_pos equal]
    have thisRun : BoundedPath aksProgram ⟨selectPC,m1⟩ ⟨primePC,m2⟩
        (AKS.SelectorRAM.selectorTicks n+426) K := by
      simpa only [AKS.SelectorRAM.exitPC,if_pos equal] using selectTrace
    rw [ok,if_pos rfl]
    exact ⟨m2,boundedPath_mono (boundedPath_trans beforeSelect thisRun) (by omega)⟩
  by_cases bad : 1<n.gcd (aksAdmissibleR n)
  · have no : aks n=false := by rw [verdict,if_neg equal,if_pos bad]
    have thisRun : BoundedPath aksProgram ⟨selectPC,m1⟩ ⟨compositePC,m2⟩
        (AKS.SelectorRAM.selectorTicks n+426) K := by
      simpa only [AKS.SelectorRAM.exitPC,if_neg equal,if_pos bad] using selectTrace
    simp only [no,Bool.false_eq_true,if_false]
    exact ⟨m2,boundedPath_mono (boundedPath_trans beforeSelect thisRun) (by omega)⟩
  have cop : n.Coprime r := by
    have gd := Nat.gcd_pos_of_pos_left r (by omega : 0<n)
    change n.gcd (aksAdmissibleR n)=1
    change 0<n.gcd (aksAdmissibleR n) at gd
    omega
  have realSelect : BoundedPath aksProgram ⟨selectPC,m1⟩ ⟨guardPC,m2⟩
      (AKS.SelectorRAM.selectorTicks n+426) K := by
    simpa only [AKS.SelectorRAM.exitPC,if_neg equal,if_neg bad] using selectTrace
  obtain ⟨rawBits,index⟩ := selectArgs.ready ⟨equal,bad⟩
  have trialReady : TrialReady n 1 m2 :=
    ⟨selectArgs.saved,selectArgs.selected,selectArgs.residue,by simpa using index,
      fun i hi _ => rawBits i hi⟩
  obtain ⟨out,scan⟩ := scan_machine_run aksProgram n m2 hn equal cop guard trial
    again trialReady (boundedPath_final realSelect)
  have resultEq : (if aks n then primePC else compositePC) =
      (if ∀ j∈Finset.Icc 1 (aksLoopBound n (aksAdmissibleR n)),
        aksCongruence n (aksAdmissibleR n) j then primePC else compositePC) := by
    rw [verdict,if_neg equal,if_neg bad]
    simp
  rw [resultEq]
  exact ⟨out,boundedPath_trans (boundedPath_trans beforeSelect realSelect) scan⟩

theorem aksProgram_certified (n : ℕ) (hn : 1<n) :
    ∃ out, BoundedPath aksProgram ⟨0,inputMemory [(n:ℤ)]⟩ out
      (20000*machineBudget n.size (aksAdmissibleR n))
      (machineStorage n.size (aksAdmissibleR n)) ∧
      aksProgram.getD out.pc .halt=.halt ∧
        outputMatches out.memory [if aks n then 1 else 0] := by
  let K := machineStorage n.size (aksAdmissibleR n)
  have hk : 1 ≤ K := by
    have room := (memory_rooms n).index
    omega
  have pos' := aksProgram_sites.prime
  have neg' := aksProgram_sites.composite
  obtain ⟨m,trace⟩ := aksProgram_verdict n hn
  cases e : aks n
  · obtain ⟨out,h,halt,output⟩ := emitVerdict_run aksProgram compositePC K false m neg'
      hk (boundedPath_final trace)
    have before := trace
    simp only [e,Bool.false_eq_true,if_false] at before
    exact ⟨_,boundedPath_mono (boundedPath_trans before h) (instruction_budget n hn),halt,
      by simpa only [e] using output⟩
  · obtain ⟨out,h,halt,output⟩ := emitVerdict_run aksProgram primePC K true m pos'
      hk (boundedPath_final trace)
    have before := trace
    simp only [e,if_true] at before
    exact ⟨_,boundedPath_mono (boundedPath_trans before h) (instruction_budget n hn),halt,
      by simpa only [e] using output⟩

theorem aksProgram_time :
    ∃ C K D : ℕ, 0<C ∧ ∀ n : ℕ, 1<n →
      ComputesWithin aksProgram [(n:ℤ)] [if aks n then 1 else 0]
        ((C:ℝ)*(n.size:ℝ)^(33/2:ℝ)) K D :=
  computesWithin_of_machineCertificate aksProgram 20000 1000 4096 4 aksProgram_certified

end AKS.IntProgram
