/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.SegmentLayout
import Mathlib.Data.Nat.Bits
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Berlekamp
open ANTLocal.Ch20.Berlekamp.B2Machine

/-- A leading one distinguishes exhaustion from a remaining zero bit. -/
def encodedBits : List Bool → ℕ
  | [] => 1
  | b::bs => 2*encodedBits bs+b.toNat

theorem encodedBits_pos (bs : List Bool) : 0 < encodedBits bs := by
  induction bs with
  | nil => simp [encodedBits]
  | cons b bs ih => simp only [encodedBits]; omega

def readBits (n : ℕ) : List Bool → ℕ
  | [] => n
  | b::bs => readBits (2*n+b.toNat) bs

theorem readBits_append (n : ℕ) (a b : List Bool) :
    readBits n (a++b) = readBits (readBits n a) b := by
  induction a generalizing n with
  | nil => rfl
  | cons x xs ih => exact ih _

theorem readBits_nat (n : ℕ) : readBits 0 n.bits.reverse = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih =>
    rw [Nat.bits_append_bit _ _ hn,List.reverse_cons,readBits_append,ih]
    cases b <;> simp [readBits,Nat.bit_val,two_mul]

def reversePorts : List NatCommand :=
  [.div 805 799 801,.add 806 805 805,.sub 807 799 806,
   .add 800 800 800,.add 800 800 807,.copy 799 805]

def reverseBitsCode (e : ℕ) : Program :=
  [det (.branchNatEq 799 ctlZero (e+8) (e+1))] ++
    (controlCode reversePorts ++ [det (.jump e)])

/-- Read the index from least to most significant, saving its bits in the
order consumed by left-to-right trace or norm doubling. No field operation is charged. -/
theorem reverse_bits_run {F : Type*} [Field F] (P : Program) (e n : ℕ)
    (bs : List Bool) (s : State F) (loc : Placed P e (reverseBitsCode e))
    (pc : s.pc=e) (live : s.status=.running)
    (remaining : s.naturals 799=n) (out : s.naturals 800=encodedBits bs)
    (two : s.naturals 801=2) (zero : s.naturals ctlZero=0) :
    ∃ ticks z, DetPath P s z ticks ∧ z.pc=e+8 ∧ z.status=.running ∧
      z.naturals 800=encodedBits (n.bits.reverse++bs) ∧
      (∀ i, i≠799 → i≠800 → i≠805 → i≠806 → i≠807 → z.naturals i=s.naturals i) ∧
      z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace := by
  obtain ⟨head,rest⟩ := placed_append loc
  obtain ⟨ports,last⟩ := placed_append rest
  have guard : P[e]?=some (det (.branchNatEq 799 ctlZero (e+8) (e+1))) := by
    simpa using head 0 (by simp)
  have back : P[e+7]?=some (det (.jump e)) := last 0 (by simp)
  induction n using Nat.binaryRec' generalizing s bs with
  | zero =>
    have gate := eq_branch_run P s guard pc live
    rw [if_pos (remaining.trans zero.symm)] at gate
    exact ⟨_,_,gate,rfl,live,by simpa using out,fun _ _ _ _ _ _ => rfl,rfl,rfl,rfl⟩
  | bit b n pos ih =>
    have neq : Nat.bit b n ≠ 0 := Nat.bit_ne_zero_iff.mpr pos
    have gate := eq_branch_run P s guard pc live
    rw [if_neg (by rw [remaining,zero]; exact neq)] at gate
    let u : State F := {s with pc:=e+1}
    let v := controlState reversePorts u
    let w : State F := {v with pc:=e}
    have script : DetPath P u v 6 := control_run P _ _ u ports rfl live
    have jump : DetPath P v w 1 := jump_run P v back (by
      simp [v,u,reversePorts,controlState,NatCommand.apply,Nat.add_assoc]) live
    have regs (i) (a : i≠799) (b : i≠800) (c : i≠805) (d : i≠806) (f : i≠807) :
        w.naturals i=s.naturals i := by
      simp [w,v,u,reversePorts,controlState,NatCommand.copy,NatCommand.apply,NatCommand.effect,
        Function.update_of_ne,a,b,c,d,f]
    have flags : w.naturals 799=n ∧ w.naturals 800=encodedBits (b::bs) := by
      simp only [w,v,u,reversePorts,controlState,List.foldl_cons,List.foldl_nil,NatCommand.copy,
        NatCommand.apply,NatCommand.effect,Function.update_apply,remaining,two,zero,out]
      cases b <;> simp [Nat.bit_val,encodedBits] <;> omega
    obtain ⟨t,z,loop,pcZ,liveZ,outZ,keep,fields,fee,space⟩ := ih (b::bs) w rfl live flags.1 flags.2
      ((regs _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans two)
      ((regs _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans zero)
    refine ⟨_,z,gate.trans (script.trans (jump.trans loop)),pcZ,liveZ,?_,?_,fields,fee,space⟩
    · simpa only [Nat.bits_append_bit _ _ pos,List.reverse_cons,List.append_assoc,List.singleton_append] using outZ
    · intro i a b c d f
      exact (keep i a b c d f).trans (regs i a b c d f)

end ANTLocal.Ch20.FastFactor
end
