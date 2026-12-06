/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPProjectionFilter
import Mathlib.Tactic
@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine
namespace ANTLocal.Ch18.MPReal
def reverseHead : List NatCommand :=
  [.sub 98 209 195,.add 97 177 98] ++ arrayHeader 97 167 209 1 2

def reverseCode : Program :=
  controlCode reverseHead ++ deterministic (MPArray.code .copy true false 153 176)

/-- Reverse the finite residual, keeping it on odd addresses across the
isolated scalar reconstruction. Empty residual windows are allowed. -/
theorem reverse_filter {F : Type*} [Field F] (P : Program) (s : State F) (ell M : ℕ) (z : ℕ → F) (K : ℕ)
    (dm : dimensions ell M) (kbound : K≤min M ell) (loc : Placed P 144 reverseCode)
    (pc : s.pc=144) (live : s.status=.running) (regs : env s ell M)
    (width : s.naturals 209=2*K)
    (vals : ∀ i<2*K, s.fields (12*span ell M+i)=z i) (size : s.fieldSpace≤capacity ell M) :
    ∃ n y, DetPath P s y n ∧ y.pc=176 ∧ y.status=.running ∧
      (∀ k, 150≤k → y.naturals k=s.naturals k) ∧
      (∀ i<2*K, y.fields (filterAddr ell M+2*i)=(MPScalar.reversedSamples K z).coeff i) ∧
      (∀ a, a<filterAddr ell M → y.fields a=s.fields a) ∧
      y.fieldOps=s.fieldOps ∧ y.fieldSpace≤capacity ell M := by
  classical
  let S:=span ell M
  let srcAddr:=fun i ↦ 12*S+(2*K-1)-i
  let dstAddr:=fun i ↦ filterAddr ell M+2*i
  have sl : 2*min M ell+4<S:=dm.rows_lt
  let t:=controlState reverseHead s
  obtain ⟨ph,pl⟩:=placed_append loc
  have prep:=control_run P 144 reverseHead s ph pc live
  have nt0 (j : ℕ) (hj : 150≤j) : t.naturals j=s.naturals j := by
    simp (disch := omega) [t,reverseHead,arrayHeader,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne]
  have cursor : MPArray.At t 153 (srcAddr 0) (dstAddr 0) 1 2 (2*K) := by
    refine ⟨?_,live,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals first | rfl | simp [t,srcAddr,dstAddr,reverseHead,arrayHeader,controlState,NatCommand.apply,NatCommand.effect,
      pc,regs.zero,regs.one,regs.savedFilter,width,regs.buffer 4 (by decide),S]
  have port : MPArray.placed (RandomFieldRAM.deterministicCode P) .copy true false 153 176:=placed_code pl
  have out n (hn : n<2*K) : srcAddr n=12*S+(2*K-1-n) := by dsimp [srcAddr]; omega
  obtain ⟨py,go,data,frame,nats,cost,space⟩:=MPArray.array_run
    (RandomFieldRAM.deterministicCode P) .copy true false 153 176 t srcAddr dstAddr 1 2 (2*K)
    (capacity ell M) port cursor size (fun i hi ↦ by
      dsimp [srcAddr,dstAddr,filterAddr,capacity]; change _<24*S ∧ 6*S+1+2*i<24*S; omega)
    (fun i hi ↦ by dsimp [srcAddr,MPArray.shift]; omega)
    (fun i hi ↦ by dsimp [dstAddr,MPArray.shift]; omega)
    (fun _ i hi j hj ↦ by rw [out _ hi]; dsimp [dstAddr,filterAddr]; change _≠6*S+1+2*j; omega)
    (fun i hi j hj eq ↦ by dsimp [dstAddr] at eq; omega)
  have runY:=path_of_running P t _ go
  refine ⟨_,_,prep.trans runY,py,go,?_,?_,?_,cost,space⟩
  · intro j hj; exact (nats j (by omega) (by omega) (by omega)).trans (nt0 j hj)
  · intro i hi
    rw [show filterAddr ell M+2*i=dstAddr i from rfl,data i hi]
    change s.fields (srcAddr i)=_
    rw [out i hi,vals _ (by omega)]
    symm
    exact Polynomial.ofFn_coeff_eq_val_of_lt (fun j : Fin (2*K) ↦ z (2*K-1-j.val)) hi
  · intro j hj
    exact frame j (fun i _ ↦ by dsimp [dstAddr]; omega)
end ANTLocal.Ch18.MPReal
