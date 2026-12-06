/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.AKSCore
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Theorem_21_3_4_AksProcedure

@[expose] public section
namespace AKS.IntProgram
open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final registerWrite_path)

abbrev trialDivisor := (57 : ℕ)
abbrev trialSquare := (58 : ℕ)

def trialGuardCode (prime : ℕ) : Program :=
  [.arithmetic .mul (reg inputLengthReg) (imm 2) (dst trialDivisor),
    .arithmetic .add (reg trialReg) (reg trialDivisor) (dst trialSquare),
    .arithmetic .sub (reg trialSquare) (imm 2) (dst trialSquare),
    .arithmetic .div (reg trialSquare) (reg trialDivisor) (dst trialSquare),
    .arithmetic .mul (reg trialSquare) (reg trialSquare) (dst trialSquare),
    .branch .gt (reg trialSquare) (reg selectedReg) prime]

theorem trialGuard_arithmetic (n r j : ℕ) (hL : 0 < n.size) (hj : 1 ≤ j) :
    ((j+2*n.size-2)/(2*n.size))*((j+2*n.size-2)/(2*n.size)) ≤ r ↔ j ≤ aksLoopBound n r := by
  rw [← Nat.le_sqrt,Nat.div_le_iff_le_mul (by omega),aksLoopBound,mul_comm (r.sqrt)]
  omega

/-- The inequality for the step-5 index is checked directly with a division
and a square; materializing the integer square root is unnecessary. -/
theorem trialGuard_run (P : Program) (entry prime n r j B : ℕ) (m : Memory)
    (loc : Placed P entry (trialGuardCode prime)) (hL : 0 < n.size)
    (hj : 1 ≤ j) (lin : m inputLengthReg=(n.size:ℤ))
    (idx : m trialReg=(j:ℤ)) (selected : m selectedReg=(r:ℤ))
    (fits : (j+2*n.size)^2 ≤ B) (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨entry,m⟩
      ⟨if j ≤ aksLoopBound n r then entry+6 else prime,out⟩ 6 B ∧
      ∀ i, i≠57 → i≠58 → out i=m i := by
  let L := n.size
  let u := 2*L
  let v := j+u-2
  let q := v/u
  have pl : 0 < u := by dsimp [u,L];omega
  have hv : 2 ≤ j+u := by dsimp [u,L];omega
  have qb : q ≤ j+u := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  have vv : v ≤ j+u := Nat.sub_le _ _
  have positive : 1 ≤ j+u := by omega
  have cap : j+u ≤ B := by
    have hpow : (j+u) ^ 1 ≤ (j+u)^2 := Nat.pow_le_pow_right (by omega) (by decide)
    rw [pow_one] at hpow
    exact hpow.trans fits
  have sq : q*q ≤ B := by rw [← pow_two]; exact (Nat.pow_le_pow_left qb 2).trans fits
  let a := Function.update m trialDivisor (u:ℤ)
  let b := Function.update a trialSquare ((j+u:ℕ):ℤ)
  let c := Function.update b trialSquare (v:ℤ)
  let d := Function.update c trialSquare (q:ℤ)
  let out := Function.update d trialSquare ((q*q:ℕ):ℤ)
  have pa : BoundedPath P ⟨entry,m⟩ ⟨entry+1,a⟩ 1 B := by
    apply registerWrite_path (loc 0 (by simp [trialGuardCode])) (x:=(L:ℤ)) (y:=2)
    · exact congrArg some lin
    · rfl
    · simp [arithmetic,u];ring
    · rfl
    · exact safe
    · rw [Int.natAbs_natCast];omega
  have pb : BoundedPath P ⟨entry+1,a⟩ ⟨entry+2,b⟩ 1 B := by
    apply registerWrite_path (loc 1 (by simp [trialGuardCode])) (x:=(j:ℤ)) (y:=(u:ℤ))
    · simp [ANTLocal.IntRAM.read,a,trialReg,trialDivisor,idx]
    · simp [ANTLocal.IntRAM.read,a]
    · simp [arithmetic]
    · rfl
    · exact boundedPath_final pa
    · rw [Int.natAbs_natCast]; exact cap
  have pc : BoundedPath P ⟨entry+2,b⟩ ⟨entry+3,c⟩ 1 B := by
    apply registerWrite_path (loc 2 (by simp [trialGuardCode])) (x:=((j+u:ℕ):ℤ)) (y:=2)
    · simp [ANTLocal.IntRAM.read,b]
    · rfl
    · simp [arithmetic,v,Int.natCast_sub hv]
    · rfl
    · exact boundedPath_final pb
    · rw [Int.natAbs_natCast]; omega
  have pd : BoundedPath P ⟨entry+3,c⟩ ⟨entry+4,d⟩ 1 B := by
    apply registerWrite_path (loc 3 (by simp [trialGuardCode])) (x:=(v:ℤ)) (y:=(u:ℤ))
    · simp [ANTLocal.IntRAM.read,c]
    · simp [ANTLocal.IntRAM.read,c,b,a,trialSquare,trialDivisor]
    · have hne : (u:ℤ)≠0 := by exact_mod_cast (Nat.ne_of_gt pl)
      simp [arithmetic,ne_of_gt pl,Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg _),q]
    · rfl
    · exact boundedPath_final pc
    · rw [Int.natAbs_natCast];omega
  have pe : BoundedPath P ⟨entry+4,d⟩ ⟨entry+5,out⟩ 1 B := by
    apply registerWrite_path (loc 4 (by simp [trialGuardCode])) (x:=(q:ℤ)) (y:=(q:ℤ))
    · simp [ANTLocal.IntRAM.read,d]
    · simp [ANTLocal.IntRAM.read,d]
    · simp [arithmetic]
    · rfl
    · exact boundedPath_final pd
    · rw [Int.natAbs_natCast];exact sq
  have frame (i : ℕ) (one : i≠57) (two : i≠58) : out i=m i := by
    simp [out,d,c,b,a,trialDivisor,trialSquare,Function.update_of_ne one,Function.update_of_ne two]
  have f := branch_path (loc 5 (by simp [trialGuardCode]))
    (show ANTLocal.IntRAM.read out (reg trialSquare)=some ((q*q:ℕ):ℤ) by simp [ANTLocal.IntRAM.read,out])
    (show ANTLocal.IntRAM.read out (reg selectedReg)=some (r:ℤ) from
      congrArg some ((frame _ (by decide) (by decide)).trans selected))
    (boundedPath_final pe)
  have boolEq : comparison .gt ((q*q:ℕ):ℤ) (r:ℤ) = true ↔ ¬ (j ≤ aksLoopBound n r) := by
    have c := trialGuard_arithmetic n r j hL hj
    change q*q ≤ r ↔ _ at c
    rw [← c]
    simp only [comparison,decide_eq_true_eq,not_le]
    exact_mod_cast (Iff.rfl : r < q*q ↔ r < q*q)
  have pf : BoundedPath P ⟨entry+5,out⟩
      ⟨if j ≤ aksLoopBound n r then entry+6 else prime,out⟩ 1 B := by
    simpa only [boolEq,ite_not,Nat.add_assoc] using f
  exact ⟨out,boundedPath_trans pa (boundedPath_trans pb (boundedPath_trans pc
    (boundedPath_trans pd (boundedPath_trans pe pf)))),frame⟩

open scoped Classical in
/-- Scan the finite test interval using the actual congruence program supplied
by the caller. The invariant includes the archived binary input and test ABI. -/
theorem trialScan_run (P : Program) (entry next prime composite n r unitCost B : ℕ)
    (Inv : ℕ → Memory → Prop)
    (guard : ∀ j, 1 ≤ j → j ≤ aksLoopBound n r+1 → ∀ m, Inv j m → StoreBound B m →
      ∃ t, BoundedPath P ⟨entry,m⟩
        ⟨if j ≤ aksLoopBound n r then entry+6 else prime,t⟩ 6 B ∧ Inv j t)
    (test : ∀ j, 1 ≤ j → j ≤ aksLoopBound n r → ∀ m, Inv j m → StoreBound B m →
      ∃ t, BoundedPath P ⟨entry+6,m⟩
        ⟨if aksCongruence n r j then next else composite,t⟩ unitCost B ∧
        (aksCongruence n r j → Inv j t))
    (advance : ∀ j, 1 ≤ j → j ≤ aksLoopBound n r → ∀ m, Inv j m → StoreBound B m →
      ∃ t, BoundedPath P ⟨next,m⟩ ⟨entry,t⟩ 2 B ∧ Inv (j+1) t)
    (m : Memory) (h : Inv 1 m) (safe : StoreBound B m) :
    ∃ t, BoundedPath P ⟨entry,m⟩
      ⟨if ∀ j ∈ Finset.Icc 1 (aksLoopBound n r), aksCongruence n r j then prime else composite,t⟩
      (aksLoopBound n r*(unitCost+8)+6) B := by
  classical
  let T := aksLoopBound n r
  have scan (fuel j : ℕ) (hj : 1 ≤ j) (hf : j+fuel=T+1) (m : Memory)
      (ready : Inv j m) (bound : StoreBound B m) :
      ∃ t, BoundedPath P ⟨entry,m⟩
        ⟨if ∀ k ∈ Finset.Icc j T, aksCongruence n r k then prime else composite,t⟩
        (fuel*(unitCost+8)+6) B := by
    induction fuel generalizing j m with
    | zero =>
      have done : ¬ j ≤ aksLoopBound n r := by change ¬ j ≤ T; omega
      have vacuous : ∀ k ∈ Finset.Icc j T, aksCongruence n r k := by
        intro k hk
        obtain ⟨_,_⟩ := Finset.mem_Icc.mp hk
        omega
      obtain ⟨t,exit,_⟩ := guard j hj (by omega) m ready bound
      refine ⟨t,?_⟩
      simpa only [if_neg done,if_pos vacuous,zero_mul,zero_add] using exit
    | succ fuel rec =>
      have active : j ≤ aksLoopBound n r := by change j ≤ T; omega
      obtain ⟨t,enter,state⟩ := guard j hj (by omega) m ready bound
      have enter' : BoundedPath P ⟨entry,m⟩ ⟨entry+6,t⟩ 6 B := by
        simpa only [if_pos active] using enter
      obtain ⟨u,ran,ok⟩ := test j hj active t state (boundedPath_final enter')
      by_cases holds : aksCongruence n r j
      · have work : BoundedPath P ⟨entry+6,t⟩ ⟨next,u⟩ unitCost B := by
          simpa only [if_pos holds] using ran
        obtain ⟨v,adv,hv⟩ := advance j hj active u (ok holds) (boundedPath_final work)
        obtain ⟨out,tail⟩ := rec (j+1) (by omega) (by omega) v hv (boundedPath_final adv)
        have iff : (∀ k ∈ Finset.Icc (j+1) T, aksCongruence n r k) ↔
            (∀ k ∈ Finset.Icc j T, aksCongruence n r k) := by
          constructor
          · intro H k hk
            obtain ⟨one,two⟩ := Finset.mem_Icc.mp hk
            by_cases eq : k=j
            · simpa [eq] using holds
            · exact H k (Finset.mem_Icc.mpr ⟨by omega,two⟩)
          · intro H k hk
            obtain ⟨one,two⟩ := Finset.mem_Icc.mp hk
            exact H k (Finset.mem_Icc.mpr ⟨by omega,two⟩)
        simp only [iff] at tail
        refine ⟨out,boundedPath_mono (boundedPath_trans enter'
            (boundedPath_trans work (boundedPath_trans adv tail))) ?_⟩
        simp [Nat.succ_mul]
        omega
      · have bad : ¬ (∀ k ∈ Finset.Icc j T, aksCongruence n r k) :=
          fun h => holds (h j (Finset.mem_Icc.mpr ⟨le_rfl,active⟩))
        have work : BoundedPath P ⟨entry+6,t⟩ ⟨composite,u⟩ unitCost B := by
          simpa only [if_neg holds] using ran
        rw [if_neg bad]
        refine ⟨u,boundedPath_mono (boundedPath_trans enter' work) ?_⟩
        simp [Nat.succ_mul]
        omega
  have out := scan T 1 (by omega) (by omega) m h safe
  by_cases all : ∀ k ∈ Finset.Icc 1 (aksLoopBound n r), aksCongruence n r k
  · simpa only [T,if_pos all] using out
  · simpa only [T,if_neg all] using out

end AKS.IntProgram
