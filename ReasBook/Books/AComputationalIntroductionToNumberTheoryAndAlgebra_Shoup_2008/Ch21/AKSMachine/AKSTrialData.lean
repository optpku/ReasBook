/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.AKSCore
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.CyclicTargets
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.CyclicGeometry
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.AKSSparse
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Remark_21_3_2_AksCongruence

@[expose] public section
namespace AKS.IntProgram
open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final registerWrite_path)
open CRT.BitRAM (NaturalWord bit)
open Cyclic

def rhsBase (L r : ℕ) : ℕ := squareBase (workBase L) r (L+1)+vectorCells r (L+1)
def trialEnvelope (L r : ℕ) : ℕ := rhsBase L r+vectorCells r (L+1)
def trialStop (L r : ℕ) : ℕ := 265+5*trialEnvelope L r

theorem trialEnvelope_closedForm (L r : ℕ) :
    trialEnvelope L r=workBase L+(4*r+1)*(2*(L+1)) := by
  unfold trialEnvelope rhsBase squareBase fixedBase accumulatorBase vectorCells
  ring

theorem trialStop_le (L r : ℕ) :
    trialStop L r ≤ 100*(4096+r+L)^2 := by
  unfold trialStop
  rw [trialEnvelope_closedForm]
  unfold workBase inputBase
  nlinarith only [Nat.zero_le L,Nat.zero_le r,Nat.zero_le (L*L),
    Nat.zero_le (r*r),Nat.zero_le (r*L)]

theorem archive_before_workspace (L : ℕ) : inputBase L+(L+1) ≤ workBase L := by
  unfold workBase
  omega

theorem saved_input_binary {n : ℕ} {m : Memory} (h : SavedInput n m) (hn : n≠0) :
    NaturalWord m (inputBase n.size) n.size n := by
  refine ⟨Nat.lt_size_self n,?_⟩
  intro j hj
  rw [h.word j hj,binaryDigits,if_neg hn,Nat.getD_digits n j (b:=2) (by decide)]
  rfl

def modulusPadCode : Program :=
  [.arithmetic .add (reg inputBaseReg) (reg inputLengthReg) (dst 229),
    .arithmetic .add (imm 0) (imm 0) (.indirect 229)]

theorem modulusPad_run (P : Program) (pc n B stop : ℕ) (m : Memory)
    (loc : Placed P pc modulusPadCode) (saved : SavedInput n m) (nPos : 0<n)
    (cap : inputBase n.size+n.size ≤ B) (safe : StoreBound B m) (heap : BinaryHeap stop m) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+2,out⟩ 2 B ∧
      NaturalWord out (inputBase n.size) (n.size+1) n ∧ BinaryHeap stop out ∧
      SavedInput n out ∧ (∀ i, i≠229 → i≠inputBase n.size+n.size → out i=m i) := by
  let b := inputBase n.size
  let L := n.size
  let a := Function.update m 229 ((b+L:ℕ):ℤ)
  let out := Function.update a (b+L) 0
  have low : 1024 ≤ b := by unfold b inputBase; omega
  have pa : BoundedPath P ⟨pc,m⟩ ⟨pc+1,a⟩ 1 B := by
    apply registerWrite_path (loc 0 (by decide)) (congrArg some saved.base)
      (congrArg some saved.length)
    · simp [arithmetic,b,L]
    · rfl
    · exact safe
    · simpa only [Int.natAbs_natCast] using cap
  have pb : BoundedPath P ⟨pc+1,a⟩ ⟨pc+2,out⟩ 1 B :=
    registerWrite_path (loc 1 (by decide)) rfl rfl rfl (indirect_address (r:=229) (by simp [a]))
      (boundedPath_final pa) (by simp)
  have frame (i : ℕ) (one : i≠229) (two : i≠b+L) : out i=m i := by
    simp [out,a,Function.update_of_ne one,Function.update_of_ne two]
  have mWord := saved_input_binary saved (Nat.ne_of_gt nPos)
  have newWord : NaturalWord out b (L+1) n := by
    refine ⟨(Nat.lt_size_self n).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ L)),?_⟩
    intro j hj
    by_cases atEnd : j=L
    · subst j
      have div : n/2^L=0 := Nat.div_eq_of_lt (Nat.lt_size_self n)
      simp [out,bit,div]
    · rw [frame _ (by omega) (by omega)]
      exact mWord.digits j (by omega)
  refine ⟨out,boundedPath_trans pa pb,newWord,?_,?_,?_⟩
  · intro i hi hs
    by_cases eq : i=b+L
    · simp [out,eq]
    · rw [frame _ (by omega) eq]
      exact heap i hi hs
  · apply saved.frame
    intro i h
    change (50 ≤ i ∧ i ≤ 53) ∨ b ≤ i ∧ i < b+L at h
    exact frame i (by omega) (by omega)
  · exact frame

theorem input_twice_fits (n : ℕ) : 2*n ≤ 2^(n.size+1) := by
  have := Nat.mul_le_mul_left 2 (Nat.le_of_lt (Nat.lt_size_self n))
  simpa [pow_succ,Nat.mul_comm] using this

theorem sparsePair_is_polynomialPair {n r e j : ℕ} (rPos : 0<r) (nLarge : 1<n)
    (jred : j<n) (nzero : e%r≠0) :
    (sparsePair j (e%r) : Fin r → ℕ) = polynomialPair n rPos e j := by
  rw [polynomial_pair_coeff rPos nLarge e j nzero jred]
  funext i
  by_cases h : i.val=0
  · simp [sparsePair,h,Ne.symm nzero]
  · simp [sparsePair,h]

theorem sparseConstant_one {n r : ℕ} (rPos : 0<r) :
    interpret (n:=n) (sparseConstant 1 : Fin r → ℕ)=1 :=
  interpret_unit rPos

theorem congruence_is_vector_equation {n r j : ℕ} (rLarge : 1<r) (nLarge : 1<n)
    (jred : j<n) (residue : n%r≠0) (v : Fin r→ℕ) (reduced : ∀ i, v i<n)
    (pow : interpret (n:=n) v = (interpret (n:=n) (sparsePair j 1 : Fin r→ℕ))^n) :
    v=sparsePair j (n%r) ↔ aksCongruence n r j := by
  have rPos : 0<r := by omega
  have const : (1:ℕ)%r=1 := Nat.mod_eq_of_lt rLarge
  have eqBase : interpret (n:=n) (sparsePair j 1 : Fin r→ℕ) =
      quotient n r (Polynomial.X + Polynomial.C (j:ZMod n)) := by
    have base := sparsePair_is_polynomialPair rPos nLarge jred (e:=1) (by rw [const];decide)
    rw [const] at base
    rw [base,interpret_polynomialPair,pow_one]
  have hL : interpret (n:=n) v =
      (quotient n r (Polynomial.X + Polynomial.C (j:ZMod n)))^n := by rw [pow,eqBase]
  have hR : interpret (n:=n) (sparsePair j (n%r) : Fin r → ℕ) =
      quotient n r (Polynomial.X^n + Polynomial.C (j:ZMod n)) := by
    rw [sparsePair_is_polynomialPair rPos nLarge jred residue,interpret_polynomialPair]
  have rred (i : Fin r) : sparsePair j (n%r) i<n := by
    unfold sparsePair
    split <;> (first | omega | (split <;> omega))
  have iff : v=sparsePair j (n%r) ↔
      interpret (n:=n) v=interpret (n:=n) (sparsePair j (n%r) : Fin r → ℕ) :=
    ⟨fun a => congrArg (interpret (n:=n)) a,interpret_injective rPos nLarge _ _ reduced rred⟩
  rw [iff,hL,hR]
  unfold aksCongruence
  simp [quotient,map_pow]

end AKS.IntProgram
