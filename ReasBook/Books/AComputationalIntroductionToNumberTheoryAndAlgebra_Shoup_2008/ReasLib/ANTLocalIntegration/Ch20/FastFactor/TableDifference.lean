/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.FieldRAM
import Mathlib.Tactic

/-! Subtract two stored Frobenius representatives into the low GCD input bank.
The table banks may coincide. Both input banks lie above the destination. -/
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open ANTLocal.Computation.FieldRAM

/-- Register 71 walks the low output bank, 72 stores its length, 73 and 74
hold the table pointers, 75 holds one, and 76 and 77 are scratch pointers. -/
def tableDifferenceCode (e : ℕ) : Program :=
  [.branchNatEq 71 72 (e+6) (e+1), .natAdd 76 73 71, .natAdd 77 74 71,
   .fieldSub 71 76 77, .natAdd 71 71 75, .jump e]

private structure DifferenceAt {F : Type*} [Ring F] (s u : State F)
    (e n a b i : ℕ) : Prop where
  pc : u.pc=e
  live : u.status=.running
  index : u.naturals 71=i
  count : u.naturals 72=n
  left : u.naturals 73=a
  right : u.naturals 74=b
  one : u.naturals 75=1
  regs : ∀ j, j ≠ 71 → j ≠ 76 → j ≠ 77 → u.naturals j=s.naturals j
  values : ∀ j, u.fields j = if j < i then s.fields (a+j)-s.fields (b+j) else s.fields j
  ops : u.fieldOps=s.fieldOps+i
  space : u.fieldSpace ≤ max s.fieldSpace (max (a+n) (b+n))

attribute [local irreducible] run

private theorem difference_pass {F : Type*} [Ring F] (P : Program) (x : Input F)
    (t e n a b i : ℕ) (s : State F)
    (site : ∀ j < 6, P[e+j]? = (tableDifferenceCode e)[j]?)
    (hi : i < n) (h : DifferenceAt s (run P x t) e n a b i) :
    DifferenceAt s (run P x (t+6)) e n a b (i+1) := by
  let u := run P x t
  let v := {u with pc:=e+1}
  let w := nextNat v 76 (a+i)
  let y := nextNat w 77 (b+i)
  let z := nextField y i (s.fields (a+i)-s.fields (b+i)) [a+i,b+i] 1
  let f := nextNat z 71 (i+1)
  have f0 : P[e]?=some (.branchNatEq 71 72 (e+6) (e+1)) := site 0 (by decide)
  have f1 : P[e+1]?=some (.natAdd 76 73 71) := site 1 (by decide)
  have f2 : P[e+2]?=some (.natAdd 77 74 71) := site 2 (by decide)
  have f3 : P[e+3]?=some (.fieldSub 71 76 77) := site 3 (by decide)
  have f4 : P[e+4]?=some (.natAdd 71 71 75) := site 4 (by decide)
  have f5 : P[e+5]?=some (.jump e) := site 5 (by decide)
  have V : run P x (t+1)=v := by
    rw [run]; simp [v,u,step,h.live,h.pc,h.index,h.count,hi.ne,f0]
  have W : run P x (t+2)=w := by
    rw [run,V]; simp [w,v,u,step,h.live,f1,h.left,h.index]
  have Y : run P x (t+3)=y := by
    rw [run,W]; simp [y,w,v,u,step,nextNat,h.live,f2,h.right,h.index]
  have al := h.values (a+i); have bl := h.values (b+i)
  simp only [if_neg (show ¬ a+i < i by omega)] at al
  simp only [if_neg (show ¬ b+i < i by omega)] at bl
  have Z : run P x (t+4)=z := by
    rw [run,Y]; simp [z,y,w,v,u,step,nextNat,h.live,f3,h.index,al,bl]
  have endBody : run P x (t+5)=f := by
    rw [run,Z]; simp [f,z,y,w,v,u,step,nextNat,nextField,touch,h.live,f4,h.index,h.one]
  have E : run P x (t+6)={f with pc:=e} := by
    rw [run,endBody]; simp [f,z,y,w,v,u,step,nextNat,nextField,touch,h.live,f5]
  rw [E]
  constructor
  · rfl
  · exact h.live
  · simp [f,nextNat]
  · simpa [f,z,y,w,v,u,nextNat,nextField,touch] using h.count
  · simpa [f,z,y,w,v,u,nextNat,nextField,touch] using h.left
  · simpa [f,z,y,w,v,u,nextNat,nextField,touch] using h.right
  · simpa [f,z,y,w,v,u,nextNat,nextField,touch] using h.one
  · intro j h71 h76 h77
    simpa [f,z,y,w,v,u,nextNat,nextField,touch,Function.update_of_ne,h71,h76,h77] using h.regs j h71 h76 h77
  · intro j
    change Function.update u.fields i _ j = _
    by_cases eq : j=i
    · simp [eq]
    · rw [Function.update_of_ne eq]
      simpa [show j < i+1 ↔ j < i by omega] using h.values j
  · change u.fieldOps+1=s.fieldOps+(i+1)
    rw [show u.fieldOps=s.fieldOps+i from h.ops,Nat.add_assoc]
  · change max (max (max u.fieldSpace (i+1)) (a+i+1)) (b+i+1) ≤ _
    have H : u.fieldSpace ≤ max s.fieldSpace (max (a+n) (b+n)) := h.space
    omega

/-- One subtraction per output coefficient, with the preserved high cells,
including the caller's two table records and saved residual. -/
theorem table_difference_run {F : Type*} [Ring F] (P : Program) (x : Input F)
    (t e n a b : ℕ) (site : ∀ j < 6, P[e+j]? = (tableDifferenceCode e)[j]?)
    (pc : (run P x t).pc=e) (live : (run P x t).status=.running)
    (index : (run P x t).naturals 71=0) (count : (run P x t).naturals 72=n)
    (left : (run P x t).naturals 73=a) (right : (run P x t).naturals 74=b)
    (one : (run P x t).naturals 75=1) :
    let s := run P x t
    let z := run P x (t+6*n+1)
    z.pc=e+6 ∧ z.status=.running ∧ z.fieldOps=s.fieldOps+n ∧
    z.fieldSpace≤max s.fieldSpace (max (a+n) (b+n)) ∧
    (∀ j < n, z.fields j=s.fields (a+j)-s.fields (b+j)) ∧
    (∀ j, n≤j → z.fields j=s.fields j) ∧
    ∀ j, j≠71 → j≠76 → j≠77 → z.naturals j=s.naturals j := by
  have loop (i : ℕ) (hi : i≤n) : DifferenceAt (run P x t) (run P x (t+6*i)) e n a b i := by
    induction i with
    | zero =>
      simp only [Nat.mul_zero,Nat.add_zero]
      exact ⟨pc,live,index,count,left,right,one,fun _ _ _ _ => rfl,by simp,by simp,le_max_left _ _⟩
    | succ i ih =>
      rw [show t+6*(i+1)=t+6*i+6 by omega]
      exact difference_pass P x _ e n a b i _ site (by omega) (ih (by omega))
  have h := loop n le_rfl
  have f0 : P[e]?=some (.branchNatEq 71 72 (e+6) (e+1)) := site 0 (by decide)
  have endState : run P x (t+6*n+1)={run P x (t+6*n) with pc:=e+6} := by
    rw [run]; simp [step,h.live,h.pc,h.count,h.index,f0]
  dsimp only
  rw [endState]
  exact ⟨rfl,h.live,h.ops,h.space,fun j hj => by simpa [hj] using h.values j,
    fun j hj => by simpa [Nat.not_lt.mpr hj] using h.values j,h.regs⟩

end ANTLocal.Ch20.FastFactor
