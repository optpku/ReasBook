/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPTransfer
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPProjectionFilter
import Mathlib.Tactic
@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine
namespace ANTLocal.Ch18.MPReal
variable {F : Type*} [Field F]

def productWidths : List NatCommand :=
  [.add 203 2 193,.add 205 159 203,.mul 207 159 197,.add 209 207 203,.add 201 159 195]

def zerosRight : transfer := ⟨43,43,29,43,59,0,1,false,.constant 0⟩
def copyRight : transfer := ⟨43,43,29,9,53,2,1,false,.copy⟩
def reverseLeft : transfer := ⟨15,57,25,43,51,2,1,true,.copy⟩
def productPort : spec := ⟨51,55,25,29,45,45,45,31,35⟩

/-- Widths left by scalar/outer operators, kept in high registers for the
matrix accumulator and for emitting its complete canonical coefficient list. -/
structure productRegs (s : State F) (ell M d b : ℕ) : Prop extends env s ell M where
  left : s.naturals 159=d
  lw : s.naturals 201=d+1
  rw : s.naturals 203=b+1
  ow : s.naturals 205=d+b+1
  dbl : s.naturals 207=2*d
  both : s.naturals 209=2*d+b+1

theorem productRegs.frame {s y : State F} {ell M d b : ℕ} (r : productRegs s ell M d b)
    (nt : ∀ j, 150≤j → y.naturals j=s.naturals j) : productRegs y ell M d b :=
  ⟨env.frame (show env s ell M from r.1) (fun j hj _ _ _ ↦ nt j (by omega)),(nt _ (by decide)).trans r.left,
   (nt _ (by decide)).trans r.lw,(nt _ (by decide)).trans r.rw,(nt _ (by decide)).trans r.ow,
   (nt _ (by decide)).trans r.dbl,(nt _ (by decide)).trans r.both⟩

theorem set_product_regs (s : State F) {ell M d b : ℕ} (r : env s ell M)
    (left : s.naturals 159=d) (w : s.naturals 2=b+1) :
    productRegs (controlState productWidths s) ell M d b := by
  let y:=controlState productWidths s
  have st (j : ℕ) (hj : j≤197) : y.naturals j=s.naturals j := by
    simp (disch := omega) [y,productWidths,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne]
  refine ⟨r.frame (fun j _ hj _ _ ↦ st j hj),(st _ (by decide)).trans left,?_,?_,?_,?_,?_⟩
  all_goals simp [productWidths,controlState,NatCommand.apply,NatCommand.effect,r.one,r.two,r.zero,left,w] <;> omega

theorem zero_right (P : Program) (s : State F) {ell M d b : ℕ} (dm : dimensions ell M)
    (bd : d+b≤min M ell) (r : productRegs s ell M d b)
    (loc : Placed P 1541 (arrStage zerosRight 1541 1560)) (pc : s.pc=1541) (live : s.status=.running)
    (room : s.fieldSpace≤capacity ell M) :
    ∃ n y, DetPath P s y n ∧ y.pc=1560 ∧ y.status=.running ∧ productRegs y ell M d b ∧
      (∀ i≤2*d+b,y.fields (13*span ell M+i)=0) ∧
      (∀ k, k<13*span ell M → y.fields k=s.fields k) ∧ y.fieldOps=s.fieldOps ∧ y.fieldSpace≤capacity ell M := by
  let S:=span ell M
  have sl : 2*min M ell+4<S:=dm.rows_lt
  have z0 : s.naturals 193+s.naturals 193=0:=by rw [r.zero]
  have dst : s.naturals 179+s.naturals 193=13*S:=by rw [r.zero,Nat.add_zero]; exact r.buffer 5 (by decide)
  obtain ⟨n,y,path,done,go,nat,vals,frm,cost,cap⟩:=
    arr_stage P zerosRight 1541 1560 s loc pc live r.zero z0 dst r.both room
      (fun i hi ↦ by change 0+0*i<24*S ∧ 13*S+1*i<24*S; omega)
      (fun bad ↦ by contradiction) (by decide)
  refine ⟨n,y,path,done,go,r.frame nat,?_,?_,cost,cap⟩
  · intro i hi
    simpa [zerosRight,MPArray.valueAt] using vals i (Nat.lt_succ_of_le hi)
  · intro k hk
    exact frm k (fun i hi ↦ by change k≠13*S+1*i; omega)

theorem put_right (P : Program) (s : State F) {ell M d : ℕ} (u : F[X]) (dm : dimensions ell M)
    (bd : d+u.natDegree≤min M ell) (r : productRegs s ell M d u.natDegree)
    (loc : Placed P 1560 (arrStage copyRight 1560 1580)) (pc : s.pc=1560) (live : s.status=.running)
    (coeffs : ∀ i≤u.natDegree, s.fields (2*i)=u.coeff i)
    (zeros : ∀ i≤2*d+u.natDegree,s.fields (13*span ell M+i)=0) (room : s.fieldSpace≤capacity ell M) :
    ∃ n y, DetPath P s y n ∧ y.pc=1580 ∧ y.status=.running ∧ productRegs y ell M d u.natDegree ∧
      (∀ i≤2*d+u.natDegree, y.fields (13*span ell M+i)=(if d ≤ i then u.coeff (i-d) else 0)) ∧
      (∀ k, k<13*span ell M → y.fields k=s.fields k) ∧ y.fieldOps=s.fieldOps ∧ y.fieldSpace≤capacity ell M := by
  let S:=span ell M
  let b:=u.natDegree
  have sl : 2*min M ell+4<S:=dm.rows_lt
  have z0 : s.naturals 193+s.naturals 193=0:=by rw [r.zero]
  have dst : s.naturals 179+s.naturals 159=13*S+d:=by rw [r.left,r.buffer 5 (by decide)]
  obtain ⟨n,y,path,done,go,nat,vals,frm,cost,cap⟩:=
    arr_stage P copyRight 1560 1580 s loc pc live r.zero z0 dst r.rw room
      (fun i hi ↦ by change 0+2*i<24*S ∧ 13*S+d+1*i<24*S; omega)
      (fun _ i hi j hj ↦ by change 0+2*i≠13*S+d+1*j; omega) (by decide)
  refine ⟨n,y,path,done,go,r.frame nat,?_,?_,cost,cap⟩
  · intro i hi
    by_cases low : d ≤ i
    · rw [if_pos low]
      by_cases fits : i-d≤u.natDegree
      · have atI:=vals (i-d) (Nat.lt_succ_of_le fits)
        simp [copyRight,MPArray.valueAt,address] at atI
        rw [show 13*S+i=13*S+d+(i-d) by omega,atI,coeffs _ fits]
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_not_ge fits),frm _ (fun j hj ↦ by
          change 13*S+i≠13*S+d+1*j; omega),zeros i hi]
    · rw [if_neg low,frm _ (fun j hj ↦ by change 13*S+i≠13*S+d+1*j; omega),zeros i hi]
  · intro k hk; exact frm k (fun i hi ↦ by change k≠13*S+d+1*i; omega)
end ANTLocal.Ch18.MPReal
