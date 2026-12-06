/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFWorkBounds
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFExtraction
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFCollectorCost
import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEFMachine
open AntStatements.Ch15 SEFProduct SEFCollection
open AKS.IntProgram.Cyclic (coefficientTicks)
theorem attempt_ticks (w y:ℕ):
    phaseCost true w y+(rowCount y-1)*phaseCost false w y ≤ 5000*(w+1)^2*(y+1)^2:=by
  let k:=primeCount y
  have kc:k ≤ y+1:=prime_count_bound _
  have sub (a:ℕ):a+2-1=a+1:=by omega
  have length:(primeList y).length=k:=rfl
  dsimp only [phaseCost,wholeCost,retryClock,candidateTicks,productTicks,coefficientTicks,guardedCost,baseCost,writeCost,rowWidth,columns,rowCount]
  simp only [Bool.true_eq,↓reduceIte,Bool.false_eq_true,primeCount,length,sub]
  obtain ⟨z,cal⟩:=Nat.exists_eq_add_of_le kc
  rw [cal]
  have positive:0<k+z:=by omega
  revert positive
  generalize k=K
  intro positive
  cases K with
  | zero=>revert positive;cases z <;>intro positive
          case zero=>omega
          case succ z=>ring_nf;omega
  | succ k=>ring_nf;omega

theorem factor_bound (w N:ℕ) (xs:List PrimeColumn) (h:∀p∈xs,weighted p.2 ≤ N*w):
    factorTicks w N xs ≤ 1+xs.length*(5+primeCost w N (N*w)):=by
  induction xs with
  | nil=>simp [factorTicks]
  | cons p xs ih=>
    obtain ⟨a,rows⟩:=p
    have cap:=h (a,rows) (List.mem_cons_self ..)
    change weighted rows ≤ N*w at cap
    have mono:primeCost w N (weighted rows/2) ≤ primeCost w N (N*w):=by dsimp [primeCost];gcongr;omega
    have tail:=ih (fun p mem=>h p (.tail _ mem))
    simp only [factorTicks,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem endpoint_ticks {n y:ℕ} [NeZero n] (valid:SourceSEFValid n y) (w:ℕ) (fit:n ≤ 2^w)
    (d:(ZMod n)ˣ) (r:bookRows y→(ZMod n)ˣ):
    exitTicks w d r+10000*(w+1)^2+1 ≤ 100000*(w+1)^3*(y+1)^3:=by
  have all (p:PrimeColumn) (h:p∈primeData d r):weighted p.2 ≤ rowCount y*w:=by
    obtain ⟨j,rfl⟩:=List.mem_ofFn.mp h
    exact sums_bound valid fit d r j
  have f:=factor_bound w (rowCount y) (primeData d r) all
  rw [card_primes] at f
  have sc : selectedCount (rootsData d r) ≤ rowCount y := by
    rw [rootsData,tag_card,rowCount_eq];simpa using Finset.card_le_univ (rowSet d r)
  have half:selectedCount (rootsData d r)/2 ≤ rowCount y:=by omega
  let k:=primeCount y
  have kc:k ≤ y+1:=prime_count_bound _
  obtain ⟨z,cal⟩:=Nat.exists_eq_add_of_le kc
  dsimp only [exitTicks,leftTicks,rootAtomCost,gaussTicks,rowWidth,columns,rowCount] at *
  apply le_trans (b:=6+((10+7*(k+2)+(10+6*((k+1)+(k+2)))*(k+2))*(k+1)+4*(k+2)+4)+
    (8+(3*(4+6*(2*w))+(7*(2*w)+4)+((k+2)*(4+6*w+accumCost w+7)+1)+1+((k+2)*(accumCost w+3)+1))+(7*(2*w)+4)+
    (1+k*(5+primeCost w (k+2) ((k+2)*w))))+10000*(w+1)^2+1)
  · gcongr
  · dsimp only [primeCost,accumCost,productTicks,coefficientTicks]
    rw [cal]
    have positive:0<k+z:=by omega
    revert positive
    generalize k=K
    intro positive
    cases K with
    | zero=>revert positive;cases z <;>intro positive
            case zero=>omega
            case succ z=>ring_nf;omega
    | succ k=>ring_nf;omega
end ANTLocal.Ch15.SEFMachine
