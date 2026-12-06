/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.AKSBoot
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.AKSRuntime

@[expose] public section
namespace AKS.IntProgram
open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety

theorem computesWithin_of_machineCertificate (program : Program) (T U V d : ℕ)
    (certified : ∀ n : ℕ, 1 < n →
      ∃ t, BoundedPath program ⟨0,inputMemory [(n:ℤ)]⟩ t
        (T*machineBudget n.size (aksAdmissibleR n))
        (U*(V+aksAdmissibleR n+n.size)^d) ∧
        program.getD t.pc .halt=.halt ∧ outputMatches t.memory [if aks n then 1 else 0]) :
    ∃ C K D : ℕ, 0 < C ∧ ∀ n : ℕ, 1 < n →
      ComputesWithin program [(n:ℤ)] [if aks n then 1 else 0]
        ((C:ℝ)*(n.size:ℝ)^(33/2:ℝ)) K D := by
  obtain ⟨S,hS,clock⟩ := machineBudget_bound
  obtain ⟨K,D,magnitude⟩ := storage_budget_polynomial U V d
  let C := ⌈(T:ℝ)*S+1⌉₊+1
  have castC : (T:ℝ)*S+1 ≤ (C:ℝ) := by
    have x := Nat.le_ceil ((T:ℝ)*S+1)
    have y : (↑⌈(T:ℝ)*S+1⌉₊:ℝ) ≤ C := by exact_mod_cast (Nat.le_succ _)
    exact x.trans y
  refine ⟨C,K,D,by dsimp [C];omega,?_⟩
  intro n hn
  obtain ⟨out,⟨fuel,count,run,safe⟩,halt,output⟩ := certified n hn
  have sizePos : 1 ≤ n.size := Nat.size_pos.mpr (by omega)
  have nontriv : (1:ℝ) ≤ (n.size:ℝ)^(33/2:ℝ) :=
    Real.one_le_rpow (by exact_mod_cast sizePos) (by norm_num)
  have castCount : ((fuel+1:ℕ):ℝ) ≤ (T:ℝ)*(machineBudget n.size (aksAdmissibleR n):ℝ)+1 :=
    by exact_mod_cast (Nat.add_le_add_right count 1)
  refine ⟨fuel+1,?_ ,⟨fuel,out,rfl,run,halt,output,?_⟩⟩
  · calc
      _ ≤ (T:ℝ) * (machineBudget n.size (aksAdmissibleR n):ℝ)+1 := castCount
      _ ≤ (T:ℝ)*(S*(n.size:ℝ)^(33/2:ℝ))+(n.size:ℝ)^(33/2:ℝ) :=
        add_le_add ((mul_le_mul_of_nonneg_left (clock n hn)) (Nat.cast_nonneg _)) nontriv
      _ = ((T:ℝ)*S+1)*(n.size:ℝ)^(33/2:ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right castC (by positivity)
  · intro time within state reached cell
    have bound := safe time within state reached cell
    calc
      _ ≤ U*(V+aksAdmissibleR n+n.size)^d := bound
      _ ≤ K*(n.size+1)^D := magnitude n hn
      _ ≤ _ := by
        rw [input_length (show n≠0 by omega)]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

end AKS.IntProgram
