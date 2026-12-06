/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_MulLayout
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_Borrow
@[expose] public section
namespace Ch3.SignedArithmetic
open ANTLocal.IntRAM ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open CRT.BinaryMerge CRT.BitRAM

def divBank (n i : ℕ) := 259+i*n
abbrev numeratorBank := 232
abbrev divisorBank := 233
abbrev workingRemainder := 234
abbrev testBank := 235
abbrev remainderBank := 236
abbrev quotientBank := 237
abbrev clearCount := 238
def bankTable : List (ℕ×ℕ) :=
  [(numeratorBank,0),(divisorBank,1),(workingRemainder,2),(testBank,3),(remainderBank,4),(quotientBank,12)]

/-- Fixed public interface into the signed floor correction. All dividend,
divisor, quotient, and remainder cells use ordinary individual bits. -/
structure DivisionWords (a b : ℤ) (m : Memory) : Prop where
  width : m workWidth=((pairLength a b):ℤ)
  source : m operandA=(259:ℤ)
  divAddress : m operandB=((divBank (pairLength a b) 1):ℤ)
  remAddress : m 221=((divBank (pairLength a b) 4):ℤ)
  quotientAddress : m resultBank=((divBank (pairLength a b) 12):ℤ)
  signLeft : m signA=signBit (asBool a)
  signRight : m signB=signBit (asBool b)
  divisor : NaturalWord m (divBank (pairLength a b) 1) (pairLength a b) b.natAbs
  remainder : NaturalWord m (divBank (pairLength a b) 4) (pairLength a b) (a.natAbs%b.natAbs)
  quotient : NaturalWord m (divBank (pairLength a b) 12) (pairLength a b) (a.natAbs/b.natAbs)

def addressWrites (dst k : ℕ) : List ControlWrite :=
  [⟨dst,.mul,reg workWidth,imm k⟩,⟨dst,.add,reg dst,imm 259⟩]
def bankWrites (ls : List (ℕ×ℕ)) := ls.flatMap (fun p => addressWrites p.1 p.2)
def installBanks (m : Memory) (n : ℕ) (ls : List (ℕ×ℕ)) :=
  ls.foldl (fun state p => Function.update state p.1 ((divBank n p.2):ℤ)) m

private theorem appendTrace {B : ℕ} {t u : List ControlWrite} {m mid out : Memory}
    (first : ControlTrace B t m mid) (second : ControlTrace B u mid out) : ControlTrace B (t++u) m out := by
  induction first with
  | empty => exact second
  | next a b c d _ ih => exact .next a b c d (ih second)

private theorem bank_trace (n B : ℕ) (ls : List (ℕ×ℕ)) (m : Memory) (width : m workWidth=(n:ℤ))
    (valid : ∀ p ∈ ls, p.1≠workWidth ∧ divBank n p.2 ≤ B) :
    ControlTrace B (bankWrites ls) m (installBanks m n ls) := by
  induction ls generalizing m with
  | nil => exact .empty _
  | cons p ps ih =>
    obtain ⟨r,k⟩ := p
    have pair := valid (r,k) (by simp)
    have size : 259+k*n ≤ B := pair.2
    let s := Function.update m r ((k*n:ℕ):ℤ)
    let z := Function.update s r ((divBank n k):ℤ)
    have h : ControlTrace B (addressWrites r k) m z := by
      apply ControlTrace.next (c:=⟨r,.mul,reg workWidth,imm k⟩) (m:=m) (x:=(n:ℤ)) (y:=(k:ℤ)) (z:=((k*n:ℕ):ℤ))
        (congrArg some width) rfl (by simp [arithmetic,mul_comm]) (by change k*n ≤ B;omega)
      apply ControlTrace.next (c:=⟨r,.add,reg r,imm 259⟩) (m:=s) (x:=((k*n:ℕ):ℤ)) (y:=259) (z:=((divBank n k):ℤ))
        (by simp [ANTLocal.IntRAM.read,s]) rfl (by simp [arithmetic,divBank,add_comm]) (by change divBank n k ≤ B;exact pair.2)
      exact .empty _
    have update : z=Function.update m r ((divBank n k):ℤ) := by simp [z,s]
    have atW : z workWidth=(n:ℤ) := by rw [update,Function.update_of_ne (Ne.symm pair.1)]; exact width
    have later := ih z atW (fun p hp => valid p (by simp [hp]))
    rw [update] at h later
    exact appendTrace h later

theorem bank_layout_run (P : Program) (pc B n : ℕ) (m : Memory) (width : m workWidth=(n:ℤ))
    (loc : Occurs P pc (controlTape (bankWrites bankTable))) (safe : StoreBound B m) (room : 259+15*n ≤ B) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+12,z⟩ 12 B ∧
      (∀ p ∈ bankTable, z p.1=((divBank n p.2):ℤ)) ∧
      (∀ i, i < 232 ∨ 237 < i → z i=m i) := by
  have valid (p : ℕ×ℕ) (hp : p ∈ bankTable) : p.1≠workWidth ∧ divBank n p.2 ≤ B := by
    rcases p with ⟨r,k⟩
    simp [bankTable] at hp
    rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> constructor <;> first | decide | dsimp [divBank];omega
  have tr := bank_trace n B bankTable m width valid
  refine ⟨_,controlTape_run _ _ _ _ _ _ loc tr safe,?_,?_⟩
  · intro p hp
    rcases p with ⟨r,k⟩
    simp [bankTable] at hp
    rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [installBanks,bankTable,numeratorBank,divisorBank,workingRemainder,testBank,remainderBank,quotientBank]
  · intro i hi
    apply tr.frame
    simp [bankWrites,bankTable,addressWrites,numeratorBank,divisorBank,workingRemainder,testBank,remainderBank,quotientBank]
    omega
end Ch3.SignedArithmetic
