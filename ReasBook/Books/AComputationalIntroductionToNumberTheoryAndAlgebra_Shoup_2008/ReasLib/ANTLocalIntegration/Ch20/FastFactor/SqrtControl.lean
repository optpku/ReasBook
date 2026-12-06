/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.FieldRAM
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

/-! The natural controller computes the block width and the canonical DDF
length without touching any field cell or incurring field operations. -/
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open ANTLocal.Computation.FieldRAM

def sqrtControlCode (e : ℕ) : Program :=
  [.natConst 63 1,.natConst 85 1,.natMul 86 85 85,.branchNatLt 60 86 (e+6) (e+4),
   .natAdd 85 85 63,.jump (e+2),.natAdd 64 85 63]

private structure SqrtControlAt {F : Type*} (s z : State F) (e d x : ℕ) : Prop where
  pc : z.pc=e+2
  live : z.status=.running
  degree : z.naturals 60=d
  one : z.naturals 63=1
  counter : z.naturals 85=x
  regs : ∀ i, i ≠ 63 → i ≠ 85 → i ≠ 86 → z.naturals i=s.naturals i
  fields : z.fields=s.fields
  ops : z.fieldOps=s.fieldOps
  space : z.fieldSpace=s.fieldSpace

attribute [local irreducible] run

/-- The seven-instruction controller also handles degree zero. Its natural
loop induces `4 sqrt(d)+5` machine steps and zero field operations. -/
theorem sqrt_control_run {F : Type*} [Ring F] (P : Program) (x : Input F) (t e d : ℕ)
    (site : ∀ j < 7, P[e+j]?=(sqrtControlCode e)[j]?)
    (pc : (run P x t).pc=e) (live : (run P x t).status=.running) (degree : (run P x t).naturals 60=d) :
    let s := run P x t
    let z := run P x (t+2+4*Nat.sqrt d+3)
    z.pc=e+7 ∧ z.status=.running ∧ z.naturals 63=1 ∧ z.naturals 85=Nat.sqrt d+1 ∧
    z.naturals 64=Nat.sqrt d+2 ∧ z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace ∧
    ∀ j, j ≠ 63 → j ≠ 64 → j ≠ 85 → j ≠ 86 → z.naturals j=s.naturals j := by
  have f0 : P[e]?=some (.natConst 63 1) := site 0 (by decide)
  have f1 : P[e+1]?=some (.natConst 85 1) := site 1 (by decide)
  have f2 : P[e+2]?=some (.natMul 86 85 85) := site 2 (by decide)
  have f3 : P[e+3]?=some (.branchNatLt 60 86 (e+6) (e+4)) := site 3 (by decide)
  have f4 : P[e+4]?=some (.natAdd 85 85 63) := site 4 (by decide)
  have f5 : P[e+5]?=some (.jump (e+2)) := site 5 (by decide)
  have f6 : P[e+6]?=some (.natAdd 64 85 63) := site 6 (by decide)
  let s := run P x t
  have first : run P x (t+1)=nextNat s 63 1 := by rw [run];simp [s,step,pc,live,f0]
  have second : run P x (t+2)=nextNat (nextNat s 63 1) 85 1 := by
    rw [run,first];simp [s,step,nextNat,pc,live,f1]
  have loop (i : ℕ) (within : i ≤ Nat.sqrt d) : SqrtControlAt s (run P x (t+2+4*i)) e d (i+1) := by
    induction i with
    | zero =>
      simp only [Nat.mul_zero,Nat.add_zero,second]
      constructor <;> simp [s,nextNat,pc,live,degree]
      intro j h63 h85 _;simp [Function.update_of_ne,h63,h85]
    | succ i ih =>
      let ti := t+2+4*i
      let u := run P x ti
      have h := ih (by omega)
      let v := nextNat u 86 ((i+1)*(i+1))
      let w := {v with pc:=e+4}
      let y := nextNat w 85 (i+1+1)
      have ok : ¬d < (i+1)*(i+1) := Nat.not_lt.mpr (Nat.le_sqrt.mp within)
      have V : run P x (ti+1)=v := by rw [run];simp [v,u,ti,step,h.pc,h.live,h.counter,f2]
      have W : run P x (ti+2)=w := by rw [run,V];simp [w,v,u,ti,step,nextNat,h.pc,h.live,h.degree,ok,f3]
      have Y : run P x (ti+3)=y := by rw [run,W];simp [y,w,v,u,ti,step,nextNat,h.counter,h.one,h.live,f4]
      have endBody : run P x (ti+4)={y with pc:=e+2} := by
        rw [run,Y];simp [y,w,v,u,ti,step,nextNat,h.live,f5]
      rw [show t+2+4*(i+1)=ti+4 by dsimp [ti];omega,endBody]
      constructor
      · rfl
      · exact h.live
      · simpa [y,w,v,u,ti,nextNat] using h.degree
      · simpa [y,w,v,u,ti,nextNat] using h.one
      · simp [y,nextNat]
      · intro j h63 h85 h86;simpa [y,w,v,u,ti,nextNat,Function.update_of_ne,h85,h86] using h.regs j h63 h85 h86
      · exact h.fields
      · exact h.ops
      · exact h.space
  let T := t+2+4*Nat.sqrt d
  let u := run P x T
  let m := Nat.sqrt d+1
  have h := loop (Nat.sqrt d) le_rfl
  let v := nextNat u 86 (m*m)
  let w := {v with pc:=e+6}
  have finish : d < m*m := Nat.lt_succ_sqrt d
  have V : run P x (T+1)=v := by rw [run];simp [v,u,T,m,step,h.live,h.pc,h.counter,f2]
  have W : run P x (T+2)=w := by rw [run,V];simp [w,v,u,T,step,nextNat,h.live,h.pc,h.degree,finish,f3]
  have E : run P x (T+3)=nextNat w 64 (m+1) := by
    rw [run,W];simp [w,v,u,T,m,step,nextNat,h.live,h.one,h.counter,f6]
  dsimp only
  change (run P x (T+3)).pc=_ ∧ _;rw [E]
  refine ⟨rfl,h.live,?_,?_,?_,h.fields,h.ops,h.space,?_⟩
  · simpa [w,v,u,T,nextNat] using h.one
  · simpa [w,v,u,T,nextNat] using h.counter
  · simp [nextNat,m]
  · intro j h63 h64 h85 h86
    simpa [w,v,u,T,nextNat,Function.update_of_ne,h64,h86] using h.regs j h63 h85 h86

end ANTLocal.Ch20.FastFactor
