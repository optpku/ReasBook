/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.AKSCore
import Mathlib.Tactic

/-! Scalar trial division is appropriate for the factor base: only
integers up to the smoothness parameter are put in individual registers.
The candidate n itself is handled in separate binary words. -/
@[expose] public section
namespace ANTLocal.Ch15.SmoothPrimeTest
open ANTLocal.IntRAM
open AKS.IntProgram
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
abbrev current := 22
abbrev divisor := 23
abbrev quotient := 24
abbrev multiple := 25
abbrev cursor := 26
abbrev cutoff := 27
abbrev table := 28

attribute [local instance] Classical.propDecidable

def examine (pc yes no : ℕ) : Program := [
  .branch .ge (reg divisor) (reg current) yes,
  .arithmetic .div (reg current) (reg divisor) (dst quotient),
  .arithmetic .mul (reg quotient) (reg divisor) (dst multiple),
  .branch .eq (reg multiple) (reg current) no,
  .arithmetic .add (reg divisor) (imm 1) (dst divisor),
  jump pc]

def noDivisor (a j : ℕ) : Prop := ∀ u, j≤u → u<a → ¬u∣a
private theorem frame {m : Memory} {i r : ℕ} {v : ℤ} (ne : i≠r) :
    Function.update m r v i=m i := Function.update_of_ne ne _ _

theorem examine_run (P : Program) (pc yes no a j B : ℕ) (m : Memory)
    (loc : Placed P pc (examine pc yes no)) (lo : 2≤j) (hi : j≤a)
    (x : m current=(a:ℤ)) (d : m divisor=(j:ℤ)) (safe : StoreBound B m) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨if noDivisor a j then yes else no,z⟩ (1+6*(a-j)) B ∧
      ∀ i, i≠divisor → i≠quotient → i≠multiple → z i=m i := by
  classical
  have h0 : P.getD pc .halt=.branch .ge (reg divisor) (reg current) yes := loc 0 (by change 0<6;decide)
  have h1 : P.getD (pc+1) .halt=.arithmetic .div (reg current) (reg divisor) (dst quotient) := loc 1 (by change 1<6;decide)
  have h2 : P.getD (pc+2) .halt=.arithmetic .mul (reg quotient) (reg divisor) (dst multiple) := loc 2 (by change 2<6;decide)
  have h3 : P.getD (pc+3) .halt=.branch .eq (reg multiple) (reg current) no := loc 3 (by change 3<6;decide)
  have h4 : P.getD (pc+4) .halt=.arithmetic .add (reg divisor) (imm 1) (dst divisor) := loc 4 (by change 4<6;decide)
  have h5 : P.getD (pc+5) .halt=jump pc := loc 5 (by change 5<6;decide)
  have hB : a≤B := by simpa [x] using safe current
  by_cases endAt : a≤j
  · have done : noDivisor a j := fun u lowu hiu => by omega
    refine ⟨m,?_,fun i _ _ _=>rfl⟩
    simpa [comparison,done,endAt,Nat.sub_eq_zero_of_le endAt] using branch_path h0 (congrArg some d) (congrArg some x) safe
  have go : BoundedPath P ⟨pc,m⟩ ⟨pc+1,m⟩ 1 B := by
    simpa [comparison,endAt] using branch_path h0 (congrArg some d) (congrArg some x) safe
  let q := Function.update m quotient ((a/j:ℕ):ℤ)
  let p := Function.update q multiple ((a/j*j:ℕ):ℤ)
  have qd : q divisor=(j:ℤ) := (frame (by decide : divisor ≠ quotient)).trans d
  have pcurr : p current=(a:ℤ) := (frame (by decide : current ≠ multiple)).trans ((frame (by decide : current ≠ quotient)).trans x)
  have pd : p divisor=(j:ℤ) := (frame (by decide : divisor ≠ multiple)).trans qd
  have qv : q quotient=((a/j:ℕ):ℤ) := Function.update_self ..
  have pv : p multiple=((a/j*j:ℕ):ℤ) := Function.update_self ..
  have pos : 0 < (j:ℤ) := by omega
  have div : BoundedPath P ⟨pc+1,m⟩ ⟨pc+2,q⟩ 1 B := registerWrite_path h1 (congrArg some x) (congrArg some d)
    (by simp only [arithmetic,if_neg pos.ne',Int.fdiv_eq_ediv_of_nonneg _ pos.le,Int.natCast_ediv]) rfl safe
    (by change a/j≤B;exact (Nat.div_le_self ..).trans hB)
  have mul : BoundedPath P ⟨pc+2,q⟩ ⟨pc+3,p⟩ 1 B := registerWrite_path h2 (congrArg some qv) (congrArg some qd)
    (by simp [arithmetic]) rfl (boundedPath_final div) (by change a/j*j≤B;exact (Nat.div_mul_le_self ..).trans hB)
  have hit := branch_path h3 (congrArg some pv) (congrArg some pcurr) (boundedPath_final mul)
  have common := boundedPath_trans go (boundedPath_trans div mul)
  by_cases found : j ∣ a
  · have eq := Nat.div_mul_cancel found
    have stop : ¬noDivisor a j := fun h => (h j le_rfl (by omega)) found
    rw [if_neg stop]
    refine ⟨p,boundedPath_mono (boundedPath_trans common (by simpa [comparison,eq] using hit)) (by omega),?_⟩
    intro i _ nq np
    exact (frame np).trans (frame nq)
  have different : a/j*j≠a := fun h => found (h ▸ Nat.dvd_mul_left j (a/j))
  have miss : BoundedPath P ⟨pc+3,p⟩ ⟨pc+4,p⟩ 1 B := by simpa only [comparison,decide_eq_true_eq,Int.natCast_inj,if_neg different] using hit
  let z := Function.update p divisor ((j+1:ℕ):ℤ)
  have adv : BoundedPath P ⟨pc+4,p⟩ ⟨pc+5,z⟩ 1 B := registerWrite_path h4 (congrArg some pd) (y:=1) rfl
    (by simp [arithmetic]) rfl (boundedPath_final miss) (by change j+1≤B;omega)
  have back := jump_path h5 (boundedPath_final adv)
  have prelude : BoundedPath P ⟨pc,m⟩ ⟨pc,z⟩ 6 B := boundedPath_trans common (boundedPath_trans miss (boundedPath_trans adv back))
  obtain ⟨u,loop,keep⟩ := examine_run P pc yes no a (j+1) B z loc (by omega) (by omega)
    ((frame (by decide : current ≠ divisor)).trans pcurr) (Function.update_self ..) (boundedPath_final back)
  have equiv : noDivisor a j ↔ noDivisor a (j+1) := by
    constructor
    · intro h t ht lt;exact h t (by omega) lt
    · intro h t ht lt
      rcases Nat.eq_or_lt_of_le ht with rfl|smaller
      · exact found
      · exact h t (by omega) lt
  rw [propext equiv]
  refine ⟨u,boundedPath_mono (boundedPath_trans prelude loop) (by omega),?_⟩
  intro i nd nq np
  exact (keep i nd nq np).trans ((frame nd).trans ((frame np).trans (frame nq)))
termination_by a-j
decreasing_by omega

theorem prime_iff (a : ℕ) (lo : 2≤a) : noDivisor a 2 ↔ a.Prime := by
  rw [Nat.prime_def_lt'];exact ⟨fun h=>⟨lo,h⟩,fun h=>h.2⟩
end ANTLocal.Ch15.SmoothPrimeTest
