/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.FieldRAM
public import Mathlib.Data.Nat.Prime.Pow
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.CardinalityParameters
open ANTLocal.Computation.FieldRAM

/-- Recover the prime characteristic and extension degree from a prime-power
cardinality. Natural control arithmetic incurs no field-operation charge. -/
def code (e done : ℕ) : Program :=
  [.natConst 1001 2,.natConst 1002 0,.natConst 1003 0,.natConst 1004 1,
   .natAdd 1005 1000 1003,.natMod 1006 1000 1001,
   .branchNatEq 1006 1003 (e+9) (e+7),.natAdd 1001 1001 1004,.jump (e+5),
   .branchNatEq 1005 1004 done (e+10),.natDiv 1005 1005 1001,
   .natAdd 1002 1002 1004,.jump (e+9)]

private noncomputable def steps {F : Type*} [Ring F] (P : Program) (n : ℕ) (s : State F) := (step P)^[n] s

structure Frame {F : Type*} (old s : State F) (pc q p residue exponent : ℕ) : Prop where
  point : s.pc=pc
  live : s.status=.running
  cardinal : s.naturals 1000=q
  prime : s.naturals 1001=p
  exponent : s.naturals 1002=exponent
  zero : s.naturals 1003=0
  one : s.naturals 1004=1
  residue : s.naturals 1005=residue
  retained : ∀ k,k<1001 ∨ 1006<k → s.naturals k=old.naturals k
  fields : s.fields=old.fields
  ops : s.fieldOps=old.fieldOps
  space : s.fieldSpace=old.fieldSpace

private theorem scan {F : Type*} [Ring F] (P : Program) (e done q prime i : ℕ)
    (old s : State F) (loc : ∀ k<13,P[e+k]?=(code e done)[k]?)
    (h : Frame old s (e+5) q i q 0) (lo : 2 ≤ i) (hi : i ≤ prime)
    (minimal : q.minFac=prime) (divides : prime ∣ q) :
    ∃ n z, steps P n s=z ∧ Frame old z (e+9) q prime q 0 := by
  classical
  induction fuelEq : prime-i using Nat.strong_induction_on generalizing s i with
  | h fuel ih =>
    have g5 : P[e+5]?=some (.natMod 1006 1000 1001) := loc 5 (by decide)
    have g6 : P[e+6]?=some (.branchNatEq 1006 1003 (e+9) (e+7)) := loc 6 (by decide)
    have g7 : P[e+7]?=some (.natAdd 1001 1001 1004) := loc 7 (by decide)
    have g8 : P[e+8]?=some (.jump (e+5)) := loc 8 (by decide)
    by_cases same : i=prime
    · have rem : q%i=0 := Nat.mod_eq_zero_of_dvd (same ▸ divides)
      let z : State F := {s with pc:=e+9,naturals:=Function.update s.naturals 1006 0}
      have ran : steps P 2 s=z := by
        simp [steps,Function.iterate_succ_apply,step,h.point,h.live,h.cardinal,h.prime,h.zero,g5,g6,nextNat,rem,z,Nat.add_assoc]
      refine ⟨2,z,ran,?_⟩
      refine ⟨rfl,h.live,?_,?_,?_,?_,?_,?_,?_,h.fields,h.ops,h.space⟩
      all_goals try {simp [z,h.cardinal,h.prime,h.exponent,h.zero,h.one,h.residue,same]}
      intro k hk
      simpa [z,Function.update_of_ne (show k ≠ 1006 by omega)] using h.retained k hk
    · have rem : q%i ≠ 0 := by
        intro div
        have small:=Nat.minFac_le_of_dvd lo (Nat.dvd_of_mod_eq_zero div)
        rw [minimal] at small
        omega
      let z : State F := {s with pc:=e+5,naturals:=Function.update (Function.update s.naturals 1006 (q%i)) 1001 (i+1)}
      have ran : steps P 4 s=z := by
        simp [steps,Function.iterate_succ_apply,step,h.point,h.live,h.cardinal,h.prime,h.zero,h.one,g5,g6,g7,g8,nextNat,rem,z,Nat.add_assoc]
      have next : Frame old z (e+5) q (i+1) q 0 := by
        refine ⟨rfl,h.live,?_,?_,?_,?_,?_,?_,?_,h.fields,h.ops,h.space⟩
        all_goals try {simp [z,h.cardinal,h.prime,h.exponent,h.zero,h.one,h.residue]}
        intro k hk
        simpa [z,Function.update_of_ne (show k ≠ 1006 by omega),Function.update_of_ne (show k ≠ 1001 by omega)] using h.retained k hk
      obtain ⟨n,out,run,frame⟩:=ih (prime-(i+1)) (by omega) (i+1) z next (by omega) (by omega) rfl
      refine ⟨4+n,out,?_,frame⟩
      simpa only [steps,Nat.add_comm 4 n,Function.iterate_add_apply] using (congrArg ((step P)^[n]) ran).trans run

private theorem powers {F : Type*} [Ring F] (P : Program) (e done q prime w a : ℕ)
    (old s : State F) (loc : ∀ k<13,P[e+k]?=(code e done)[k]?)
    (h : Frame old s (e+9) q prime (prime^w) a) (hp : 2 ≤ prime) :
    ∃ n z, steps P n s=z ∧ Frame old z done q prime 1 (a+w) := by
  classical
  induction w generalizing s a with
  | zero =>
    have g9 : P[e+9]?=some (.branchNatEq 1005 1004 done (e+10)) := loc 9 (by decide)
    let z : State F := {s with pc:=done}
    refine ⟨1,z,?_,?_⟩
    · simp [steps,Function.iterate_succ_apply,step,g9,h.point,h.live,h.one,h.residue,z]
    · exact ⟨rfl,h.live,h.cardinal,h.prime,by simpa using h.exponent,h.zero,h.one,by simpa using h.residue,h.retained,h.fields,h.ops,h.space⟩
  | succ w ih =>
    have ne : prime^(w+1) ≠ 1 := by have := Nat.one_lt_pow (show w+1 ≠ 0 by omega) (show 1<prime by omega);exact ne_of_gt this
    have g9 : P[e+9]?=some (.branchNatEq 1005 1004 done (e+10)) := loc 9 (by decide)
    have g10 : P[e+10]?=some (.natDiv 1005 1005 1001) := loc 10 (by decide)
    have g11 : P[e+11]?=some (.natAdd 1002 1002 1004) := loc 11 (by decide)
    have g12 : P[e+12]?=some (.jump (e+9)) := loc 12 (by decide)
    have quotient : prime^(w+1)/prime=prime^w := by rw [pow_succ,Nat.mul_div_cancel _ (show 0<prime by omega)]
    let z : State F := {s with pc:=e+9,naturals:=Function.update (Function.update s.naturals 1005 (prime^w)) 1002 (a+1)}
    have ran : steps P 4 s=z := by
      simp [steps,Function.iterate_succ_apply,step,h.point,h.live,h.prime,h.exponent,h.one,h.residue,g9,g10,g11,g12,nextNat,ne,show prime ≠ 1 by omega,quotient,z,Nat.add_assoc]
    have next : Frame old z (e+9) q prime (prime^w) (a+1) := by
      refine ⟨rfl,h.live,?_,?_,?_,?_,?_,?_,?_,h.fields,h.ops,h.space⟩
      all_goals try {simp [z,h.cardinal,h.prime,h.exponent,h.zero,h.one,h.residue]}
      intro k hk
      simpa [z,Function.update_of_ne (show k ≠ 1005 by omega),Function.update_of_ne (show k ≠ 1002 by omega)] using h.retained k hk
    obtain ⟨n,out,run,frame⟩:=ih (a+1) z next
    refine ⟨4+n,out,?_,?_⟩
    · simpa only [steps,Nat.add_comm 4 n,Function.iterate_add_apply] using (congrArg ((step P)^[n]) ran).trans run
    · simpa only [Nat.add_assoc,Nat.add_comm 1 w] using frame

/-- On the actual prime-power input this finite control segment returns its
prime and exponent. It preserves all field cells and spends zero field operations. -/
theorem prime_power_parameters {F : Type*} [Ring F] (P : Program) (e done q p w : ℕ)
    (s : State F) (loc : ∀ k<13,P[e+k]?=(code e done)[k]?)
    (pc : s.pc=e) (live : s.status=.running) (value : s.naturals 1000=q)
    (prime : p.Prime) (positive : 0<w) (card : q=p^w) :
    ∃ fuel z, (step P)^[fuel] s=z ∧ Frame s z done q p 1 w := by
  classical
  have g0 : P[e]?=some (.natConst 1001 2) := by simpa [code] using loc 0 (by decide)
  have g1 : P[e+1]?=some (.natConst 1002 0) := loc 1 (by decide)
  have g2 : P[e+2]?=some (.natConst 1003 0) := loc 2 (by decide)
  have g3 : P[e+3]?=some (.natConst 1004 1) := loc 3 (by decide)
  have g4 : P[e+4]?=some (.natAdd 1005 1000 1003) := loc 4 (by decide)
  let z : State F := {s with
    pc:=e+5
    naturals:=Function.update (Function.update (Function.update (Function.update (Function.update s.naturals 1001 2) 1002 0) 1003 0) 1004 1) 1005 q}
  have boot : steps P 5 s=z := by
    simp [steps,Function.iterate_succ_apply,step,pc,live,value,g0,g1,g2,g3,g4,nextNat,z,Nat.add_assoc]
  have ready : Frame s z (e+5) q 2 q 0 := by
    refine ⟨rfl,live,?_,?_,?_,?_,?_,?_,?_,rfl,rfl,rfl⟩
    all_goals try {simp [z,value]}
    intro k hk
    simp [z,Function.update_of_ne (show k≠1001 by omega),Function.update_of_ne (show k≠1002 by omega),
      Function.update_of_ne (show k≠1003 by omega),Function.update_of_ne (show k≠1004 by omega),Function.update_of_ne (show k≠1005 by omega)]
  have smallest : q.minFac=p := card ▸ prime.pow_minFac positive.ne'
  have divides : p∣q := by rw [card];exact dvd_pow_self p positive.ne'
  obtain ⟨n,a,scanrun,scanned⟩:=scan P e done q p 2 s z loc ready (by decide) prime.two_le smallest divides
  have powReady : Frame s a (e+9) q p (p^w) 0 := card ▸ scanned
  obtain ⟨m,out,division,answer⟩:=powers P e done q p w 0 s a loc powReady prime.two_le
  refine ⟨m+(n+5),out,?_,by simpa only [Nat.zero_add] using answer⟩
  change steps P (m+(n+5)) s=out
  simp only [steps,Function.iterate_add_apply]
  rw [show (step P)^[5] s=z from boot,show (step P)^[n] z=a from scanrun]
  exact division

end ANTLocal.Ch20.CardinalityParameters
