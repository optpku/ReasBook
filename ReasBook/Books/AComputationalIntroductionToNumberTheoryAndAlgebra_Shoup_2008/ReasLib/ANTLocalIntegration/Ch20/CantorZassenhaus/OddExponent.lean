/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Boot
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Merged
import Mathlib.Tactic
@[expose] public section
open ANTLocal.Computation.FieldRAM
namespace ANTLocal.Ch20.CantorZassenhaus
variable {F : Type*} [Field F]

def oddExponent (q k : ℕ) := (q^k-1)/2

theorem exponent_pos {q k : ℕ} (q3 : 3≤q) (hk : 0<k) : 0<oddExponent q k := by
  have le : q≤q^k:=by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0<q) (show 1≤k by omega)
  unfold oddExponent
  omega

theorem exponent_size (q k : ℕ) (hk : 0<k) : (oddExponent q k).size≤k*q.size := by
  apply Nat.size_le.mpr
  have bound := Nat.pow_lt_pow_left (Nat.lt_size_self q) hk.ne'
  rw [←pow_mul,Nat.mul_comm q.size k] at bound
  unfold oddExponent
  omega

/-- Form (q^k-1)/2 from the real field cardinality and factor degree. The
six loop and output registers lie below the persistent EDF control bank. -/
def exponentCode (e : ℕ) : Program :=
  [.natConst 62 0,.natConst 63 1,.natConst 64 1,.natAdd 65 120 62,
   .natAdd 66 201 62,.natConst 70 2,.branchNatEq 66 62 (e+10) (e+7),
   .natMul 64 64 202,.natSub 66 66 63,.jump (e+6),
   .natSub 64 64 63,.natDiv 64 64 70]

private structure Cursor (s initial : State F) (e d q r count : ℕ) : Prop where
  pc : s.pc=e+6
  live : s.status=.running
  zero : s.naturals 62=0
  one : s.naturals 63=1
  acc : s.naturals 64=q^r
  d : s.naturals 65=d
  count : s.naturals 66=count
  two : s.naturals 70=2
  qval : s.naturals 202=q
  high : ∀ j,71≤j → s.naturals j=initial.naturals j
  fs : s.fields=initial.fields
  cost : s.fieldOps=initial.fieldOps
  space : s.fieldSpace=initial.fieldSpace

private theorem count_down (code : Program) (e : ℕ) (initial s : State F) (d q r n : ℕ)
    (loc : ∀ i<12,code[e+i]?=(exponentCode e)[i]?) (c : Cursor s initial e d q r n) :
    let z:=(step code)^[4*n+3] s
    z.pc=e+12 ∧ z.status=.running ∧ z.naturals 62=0 ∧ z.naturals 63=1 ∧
      z.naturals 64=oddExponent q (r+n) ∧ z.naturals 65=d ∧
      (∀ j,71≤j → z.naturals j=initial.naturals j) ∧ z.fields=initial.fields ∧
        z.fieldOps=initial.fieldOps ∧ z.fieldSpace=initial.fieldSpace := by
  have p6 : code[e+6]?=some (.branchNatEq 66 62 (e+10) (e+7)):=loc 6 (by decide)
  have p7 : code[e+7]?=some (.natMul 64 64 202):=loc 7 (by decide)
  have p8 : code[e+8]?=some (.natSub 66 66 63):=loc 8 (by decide)
  have p9 : code[e+9]?=some (.jump (e+6)):=loc 9 (by decide)
  have p10 : code[e+10]?=some (.natSub 64 64 63):=loc 10 (by decide)
  have p11 : code[e+11]?=some (.natDiv 64 64 70):=loc 11 (by decide)
  induction n generalizing r s with
  | zero =>
    dsimp only
    simp only [Nat.mul_zero,Nat.zero_add,Function.iterate_succ_apply',Function.iterate_zero_apply]
    simp [step,c.pc,c.live,p6,c.count,c.zero,p10,nextNat,p11,c.one,c.acc,c.two,c.d,
      c.fs,c.cost,c.space,oddExponent,Nat.add_assoc]
    intro j hj
    rw [Function.update_of_ne (by omega : j≠64)]
    exact c.high _ hj
  | succ n ih =>
    let v:=(step code)^[4] s
    have hh : Cursor v initial e d q (r+1) n := by
      dsimp only [v]
      simp only [Function.iterate_succ_apply',Function.iterate_zero_apply]
      simp [step,c.pc,c.live,c.count,c.zero,c.qval,c.one,c.acc,p6,p7,p8,p9,nextNat,Nat.add_assoc]
      refine ⟨rfl,rfl,?_,?_,?_,?_,?_,?_,?_,?_,c.fs,c.cost,c.space⟩ <;>
        simp [c.zero,c.one,pow_succ,c.d,c.two,c.qval]
      intro j hj
      rw [Function.update_of_ne (by omega : j≠66),Function.update_of_ne (by omega : j≠64)]
      exact c.high _ hj
    have hs:=ih v (r+1) hh
    dsimp only at hs ⊢
    rw [show 4*(n+1)+3=(4*n+3)+4 by omega,Function.iterate_add_apply]
    simpa only [show r+(n+1)=r+1+n by omega] using hs

theorem exponent_run (code : Program) (e : ℕ) (s : State F) (d q k : ℕ)
    (loc : ∀ i<12,code[e+i]?=(exponentCode e)[i]?) (pc : s.pc=e) (lv : s.status=.running)
    (rd : s.naturals 120=d) (rq : s.naturals 202=q) (rk : s.naturals 201=k) :
    let z:=(step code)^[4*k+9] s
    z.pc=e+12 ∧ z.status=.running ∧ z.naturals 62=0 ∧ z.naturals 63=1 ∧
      z.naturals 64=oddExponent q k ∧ z.naturals 65=d ∧
      (∀ j,71≤j → z.naturals j=s.naturals j) ∧ z.fields=s.fields ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace := by
  have p0 : code[e]?=some (.natConst 62 0):=by simpa [exponentCode] using loc 0 (by decide)
  have p1 : code[e+1]?=some (.natConst 63 1):=loc 1 (by decide)
  have p2 : code[e+2]?=some (.natConst 64 1):=loc 2 (by decide)
  have p3 : code[e+3]?=some (.natAdd 65 120 62):=loc 3 (by decide)
  have p4 : code[e+4]?=some (.natAdd 66 201 62):=loc 4 (by decide)
  have p5 : code[e+5]?=some (.natConst 70 2):=loc 5 (by decide)
  let v:=(step code)^[6] s
  have c : Cursor v s e d q 0 k := by
    dsimp only [v]
    simp only [Function.iterate_succ_apply',Function.iterate_zero_apply]
    simp [step,pc,lv,p0,p1,p2,p3,p4,p5,nextNat,rd,rk,Nat.add_assoc]
    refine ⟨rfl,rfl,?_,?_,?_,?_,?_,?_,?_,?_,rfl,rfl,rfl⟩ <;> simp [rq]
    intro j hj
    simp (disch := omega) [Function.update_of_ne]
  have h:=count_down code e s v d q 0 k loc c
  dsimp only at h ⊢
  rw [show 4*k+9=(4*k+3)+6 by omega,Function.iterate_add_apply]
  simpa only [Nat.zero_add] using h
end ANTLocal.Ch20.CantorZassenhaus
