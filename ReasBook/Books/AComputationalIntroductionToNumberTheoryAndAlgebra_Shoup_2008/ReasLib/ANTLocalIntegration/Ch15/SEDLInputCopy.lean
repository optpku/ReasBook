/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFSetupDynamic
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEDLInput
open ANTLocal.IntRAM AKS.IntProgram
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.InputRelocation (instructions)

private theorem updated {m:Memory} {B i:ℕ} {v:ℤ} (h:StoreBound B m) (hv:v.natAbs ≤ B):
    StoreBound B (Function.update m i v):=by
  intro j;by_cases same:j=i
  · subst j;simpa using hv
  · rw[Function.update_of_ne same];exact h j
structure Invariant (orig : Memory) (delta last i : ℕ) (mem : Memory) : Prop where
  source : mem 1 = (i : ℤ)
  dest : mem 0 = (i+delta : ℕ)
  remaining : ∀ j, 2  ≤  j  →  j  ≤  i  →  mem j = orig j
  copied : ∀ j, i < j  →  j  ≤  last  →  mem (j+delta) = orig j

private theorem append_run {P : Program} {s t u : State} {m n : ℕ}
    (h : run P s m = some t) (k : run P t n = some u) : run P s (m+n) = some u := by
  have comp (j : ℕ) : run P s (m+j) = run P t j := by
    induction j with
    | zero => exact h
    | succ j ih => simp [run, ih]
  rw [comp, k]

private theorem cycle {P : Program} {pc : ℕ} {orig m : Memory} {delta last i B : ℕ}
    (fetch : ∀ j : Fin 5, P.getD (pc+j.val) .halt = (instructions pc).getD j.val .halt)
    (hi : 2  ≤  i) (positive:0<delta) (room:i+delta ≤ B) (safe:StoreBound B m) (inv : Invariant orig delta last i m) :
    ∃ m', BoundedPath P ⟨pc,m⟩ ⟨pc,m'⟩ 5 B ∧ Invariant orig delta last (i-1) m' ∧
      (∀j,j≠0 → j≠1 → j≠i+delta → m' j=m j) := by
  let m1 := Function.update m (i+delta) (orig i)
  let m2 := Function.update m1 0 (i-1+delta : ℕ)
  let m3 := Function.update m2 1 (i-1 : ℕ)
  have runner {n : ℕ} {s t u : State} (a : run P s n = some t)
      (b : step P t = some u) : run P s (n+1) = some u := by simp [run,a,b]
  have t0 : run P ⟨pc,m⟩ 0 = some ⟨pc,m⟩ := rfl
  have t1 : run P ⟨pc,m⟩ 1 = some ⟨pc+1,m⟩ := by
    apply runner t0
    unfold step
    rw [show P.getD pc .halt = .branch .lt (reg 1) (imm 2) (pc+5) from fetch 0]
    simp [IntRAM.read, comparison, inv.source]
    omega
  have t2 : run P ⟨pc,m⟩ 2 = some ⟨pc+2,m1⟩ := by
    apply runner t1
    unfold step
    rw [show P.getD (pc+1) .halt = .arithmetic .add (ind 1) (imm 0) (.indirect 0) from fetch 1]
    have hp : 0  ≤  (i : ℤ) + delta := by omega
    have hn : ((i : ℤ) + delta).toNat = i+delta := by omega
    simp [IntRAM.read, arithmetic, address, inv.dest, inv.source, m1, inv.remaining i hi le_rfl,
      hp, hn, Nat.add_assoc]
  have t3 : run P ⟨pc,m⟩ 3 = some ⟨pc+3,m2⟩ := by
    apply runner t2
    unfold step
    rw [show P.getD (pc+2) .halt = .arithmetic .add (reg 0) (imm (-1)) (.direct 0) from fetch 2]
    have hm : m1 0 = (i+delta : ℕ) := by
      simp (disch := omega) [m1, Function.update_apply, inv.dest]
    have he : ((i+delta : ℕ) : ℤ) + -1 = ((i-1+delta : ℕ) : ℤ) := by omega
    simp only [IntRAM.read, arithmetic, address, hm]
    change some (⟨pc+3, Function.update m1 0 (((i+delta : ℕ) : ℤ) + -1)⟩ : State) = some ⟨pc+3,m2⟩
    rw [he]
  have t4 : run P ⟨pc,m⟩ 4 = some ⟨pc+4,m3⟩ := by
    apply runner t3
    unfold step
    rw [show P.getD (pc+3) .halt = .arithmetic .add (reg 1) (imm (-1)) (.direct 1) from fetch 3]
    have hm : m2 1 = (i : ℤ) := by
      simp (disch := omega) [m2, m1, Function.update_apply, inv.source]
    have he : (i : ℤ) + -1 = ((i-1 : ℕ) : ℤ) := by omega
    simp only [IntRAM.read, arithmetic, address, hm]
    change some (⟨pc+4, Function.update m2 1 ((i : ℤ) + -1)⟩ : State) = some ⟨pc+4,m3⟩
    rw [he]
  have t5 : run P ⟨pc,m⟩ 5 = some ⟨pc,m3⟩ := by
    apply runner t4
    unfold step
    rw [show P.getD (pc+4) .halt = .branch .eq (imm 0) (imm 0) pc from fetch 4]
    simp [IntRAM.read, comparison]
  have s1:StoreBound B m1:=updated safe (by rw[←inv.remaining i hi le_rfl];exact safe i)
  have s2:StoreBound B m2:=updated s1 (by simpa only[Int.natAbs_natCast]using(show i-1+delta ≤ B by omega))
  have s3:StoreBound B m3:=updated s2 (by simpa only[Int.natAbs_natCast]using(show i-1 ≤ B by omega))
  have path:BoundedPath P ⟨pc,m⟩ ⟨pc,m3⟩ 5 B:=by
    refine ⟨5,le_rfl,t5,?_⟩
    intro j hj u hu
    interval_cases j
    · cases hu;exact safe
    · rw[t1]at hu;cases hu;exact safe
    · rw[t2]at hu;cases hu;exact s1
    · rw[t3]at hu;cases hu;exact s2
    · rw[t4]at hu;cases hu;exact s3
    · rw[t5]at hu;cases hu;exact s3
  refine ⟨m3,path,?_,?_⟩
  · refine ⟨by simp [m3], by simp [m3,m2], ?_, ?_⟩
    · intro j hj hji
      simpa (disch := omega) [m3, m2, m1, Function.update_apply, show j ≠ 1 by omega,
        show j ≠ 0 by omega, show j ≠ i+delta by omega] using inv.remaining j hj (by omega)
    · intro j hj hjLast
      by_cases he : j = i
      · subst j
        simp (disch := omega) [m3, m2, m1, Function.update_apply]
      · simpa (disch := omega) [m3, m2, m1, Function.update_apply, show j+delta ≠ 1 by omega,
          show j+delta ≠ 0 by omega, show j+delta ≠ i+delta by omega] using
          inv.copied j (by omega) hjLast

  · intro j h0 h1 hj
    simp only[m3,m2,m1,Function.update_of_ne h0,Function.update_of_ne h1,Function.update_of_ne hj]

theorem relocate_loop {P:Program} {pc delta last B:ℕ} {orig:Memory}
    (fetch:∀j:Fin 5,P.getD (pc+j.val) .halt=(instructions pc).getD j.val .halt)
    (positive:0<delta) :
    ∀i,1 ≤ i → i ≤ last → i+delta ≤ B → ∀m,StoreBound B m → Invariant orig delta last i m →
    ∃z,BoundedPath P ⟨pc,m⟩ ⟨pc+5,z⟩ (5*(i-1)+1) B ∧
      z 0=((delta+1:ℕ):ℤ) ∧ z 1=1 ∧
      (∀j,2 ≤ j → j ≤ last → z (j+delta)=orig j) ∧
      (∀j,j≠0 → j≠1 → (j<delta+2∨delta+i<j) → z j=m j):=by
  intro i;induction i using Nat.strong_induction_on with
  | h i ih=>
    intro ip il room m safe inv
    by_cases stop:i=1
    · subst i
      have br:=branch_path (fetch ⟨0,by decide⟩) (congrArg some inv.source) (y:=2) rfl safe
      have path:BoundedPath P ⟨pc,m⟩ ⟨pc+5,m⟩ 1 B:=by simpa[comparison]using br
      exact ⟨m,by simpa using path,by simpa[Nat.add_comm]using inv.dest,by simpa using inv.source,
        fun j hj hl=>inv.copied j (by omega) hl,fun _ _ _ _=>rfl⟩
    · obtain ⟨u,path,next,frame⟩:=cycle fetch (by omega) positive room safe inv
      obtain ⟨z,tail,z0,z1,copy,keep⟩:=ih (i-1) (by omega) (by omega) (by omega) (by omega) u (boundedPath_final path) next
      refine ⟨z,boundedPath_mono (boundedPath_trans path tail) (by omega),z0,z1,copy,?_⟩
      intro j j0 j1 away
      exact (keep j j0 j1 (by omega)).trans (frame j j0 j1 (by omega))
end ANTLocal.Ch15.SEDLInput
end
