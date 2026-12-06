/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.Theorem_20_5_1
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic

@[expose] public section
namespace ANTLocal.Ch20.DdfFullSweepLower
open ANTLocal.Computation ANTLocal.Computation.FieldRAM ANTLocal.Ch20.DdfMachine Polynomial

/-- Linear inputs require the constant remainder −f₀ for X.  Higher degrees
already store X at the end of the shared twelve-instruction DDF prefix. -/
def baseCorrection : Program :=
  [.branchNatEq 65 63 13 18,.natConst 67 0,.natConst 68 2,
   .fieldConst 68 0,.fieldSub 68 68 67,.jump 18]

def fullSweepStart : Program := ddfInitialCode ++ baseCorrection

structure FullSweepStartFrame {F : Type*} [Field F] (z : State F) (q : ℕ) (f : F[X]) : Prop where
  pc : z.pc=18
  live : z.status=.running
  zero : z.naturals 62=0
  one : z.naturals 63=1
  card : z.naturals 64=q
  width : z.naturals 65=f.natDegree
  modulus : ∀ i<f.natDegree+1,z.fields i=f.coeff i
  base : ∀ i<f.natDegree,z.fields (f.natDegree+1+i)=((X : F[X])%ₘf).coeff i
  ops : z.fieldOps=if f.natDegree=1 then 1 else 0

private theorem linear_remainder {F : Type*} [Field F] (f : F[X]) (mf : f.Monic) (d : f.natDegree=1) :
    (X : F[X])%ₘf = C (-(f.coeff 0)) := by
  have rep : f=X-C (-f.coeff 0) := by simpa using mf.eq_X_add_C d
  calc
    X%ₘf=X%ₘ(X-C (-f.coeff 0)) := congrArg (_ %ₘ ·) rep
    _=_ := by rw [modByMonic_X_sub_C_eq_C_eval]; simp

private theorem linear_patch {F : Type*} [Field F] (code : Program) (input : Input F)
    (q : ℕ) (f : F[X]) (d : f.natDegree=1) (mf : f.Monic)
    (fetch : ∀ k<6,code[12+k]?=baseCorrection[k]?)
    (s : State F) (same : run code input 12=s) (frame : DdfInitialFrame s f.natDegree q f) :
    FullSweepStartFrame (run code input 18) q f := by
  have h0:=fetch 0 (by decide)
  have h1:=fetch 1 (by decide)
  have h2:=fetch 2 (by decide)
  have h3:=fetch 3 (by decide)
  have h4:=fetch 4 (by decide)
  have h5:=fetch 5 (by decide)
  change code[12]?=some (.branchNatEq 65 63 13 18) at h0
  change code[13]?=some (.natConst 67 0) at h1
  change code[14]?=some (.natConst 68 2) at h2
  change code[15]?=some (.fieldConst 68 0) at h3
  change code[16]?=some (.fieldSub 68 68 67) at h4
  change code[17]?=some (.jump 18) at h5
  let v:=s.fields 0
  let z : State F := {s with
    pc := 18
    naturals := Function.update (Function.update s.naturals 67 0) 68 2
    fields := Function.update (Function.update s.fields 2 0) 2 (-v)
    fieldOps := s.fieldOps+1
    fieldSpace := max (max s.fieldSpace 3) 3}
  have eq : run code input (12+6)=z := by
    change step code (step code (step code (step code (step code (step code (run code input 12))))))=z
    rw [same]
    simp [step,z,v,frame.pc,frame.live,frame.r65,frame.r63,d,h0,h1,h2,h3,h4,h5,nextNat,nextField,touch]
  change FullSweepStartFrame (run code input (12+6)) q f
  rw [eq]
  refine ⟨rfl,frame.live,frame.r62,frame.r63,frame.r64,frame.r65,?_,?_,?_⟩
  · intro i hi
    have ne : i≠2 := by omega
    simpa [z,Function.update_of_ne ne] using frame.modulus i hi
  · intro i hi
    have zero : i=0 := by omega
    subst i
    simp [z,d,v,linear_remainder f mf d,frame.modulus 0 (by omega)]
  · simp [z,frame.ops,d]

private theorem run_next {F : Type*} [Ring F] (P : Program) (I : Input F) (t : ℕ) :
    run P I (t+1)=step P (run P I t) := rfl

attribute [local irreducible] run

set_option maxHeartbeats 650000 in
/-- Execute the initialization on raw polynomial input with the fixed
degree-one correction, obtaining precisely the reduced first Frobenius base. -/
theorem full_sweep_start_correct {F : Type*} [Field F] [Fintype F] (code : Program) (q : ℕ)
    (f : F[X]) (mf : f.Monic) (pos : 0<f.natDegree)
    (fetch : ∀ k<18,code[k]?=fullSweepStart[k]?) :
    FullSweepStartFrame (run code (polynomialInput [q] [f]) (if f.natDegree=1 then 18 else 13)) q f := by
  have headFetch (k : ℕ) (hk : k<12) : code[k]?=ddfInitialCode[k]? := by
    rw [fetch k (by omega)]; exact List.getElem?_append_left (by simpa only [ddfInitialCode_length] using hk)
  have patch (k : ℕ) (hk : k<6) : code[12+k]?=baseCorrection[k]? := by
    rw [fetch _ (by omega)]
    unfold fullSweepStart
    rw [List.getElem?_append_right (by rw [ddfInitialCode_length];omega),ddfInitialCode_length,Nat.add_sub_cancel_left]
  have start:=ddfInitialCode_correct code f q headFetch
  by_cases linear : f.natDegree=1
  · rw [if_pos linear]
    exact linear_patch code _ q f linear mf patch _ rfl start
  · rw [if_neg linear]
    let input:=polynomialInput [q] [f]
    let s:=run code input 12
    have get : code[12]?=some (.branchNatEq 65 63 13 18) := patch 0 (by decide)
    have eq : run code input 13={s with pc:=18} := by
      rw [show run code input 13=step code s from run_next code input 12]
      have sp : s.pc=12 := start.pc
      have sl : s.status=.running := start.live
      have sd : s.naturals 65=f.natDegree := start.r65
      have so : s.naturals 63=1 := start.r63
      simp [step,sp,sl,get,sd,so,linear]
    change FullSweepStartFrame (run code input 13) q f
    rw [eq]
    exact ⟨rfl,start.live,start.r62,start.r63,start.r64,start.r65,start.modulus,
      start.base_reduced mf rfl (by omega),by simpa [linear] using start.ops⟩

end ANTLocal.Ch20.DdfFullSweepLower
