/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLBinaryPower
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEDLElim
open AKS.IntProgram.Cyclic AKS.IntProgram ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.TwoSquaresMachine.Assembly
open ANT.Ch4.TwoSquaresMachine.Timing CRT.BitRAM
open Polynomial
open scoped BigOperators

private theorem scalar_interp (p : ℕ) [NeZero p] (a : ZMod p) :
    interpret (n:=p) (fun _ : Fin 1 => a.val) =
      quotient p 1 (C a) := by
  unfold interpret canonicalPolynomial
  rw [Fin.sum_univ_one]
  simp only [Fin.val_zero,pow_zero,mul_one,ZMod.natCast_zmod_val]

/-- Genuine binary modular powering with an independently supplied
exponent. The inputs can be sampled words. The result occupies the
physical accumulator and all intermediate integer registers satisfy B. -/
theorem mod_power_run {P : Program} {pc p a b s tmp mb w L env stop B eb exponent : ℕ}
    [Fact p.Prime] {m:Memory} (x:ZMod p)
    (site : Occurs P pc exponentCore)
    (layout : PowerGeometry 1 a b s tmp mb w L env stop B (by decide))
    (ex : ExternalExponent eb a s 1 w tmp L B)
    (ctrl : IndependentPowerControls m p 1 a b s tmp mb w L eb exponent)
    (one : NaturalWord m a (2*w) 1) (base : NaturalWord m b (2*w) x.val)
    (fit : 2*p≤2^w) (heap:BinaryHeap stop m) (safe:StoreBound B m) :
    ∃out, BoundedPath P ⟨pc,m⟩ ⟨pc+353,out⟩ (exponentCoreTicks 1 w L) B ∧
      NaturalWord out a (2*w) (x^exponent).val ∧ BinaryHeap stop out ∧
      powerFrame m out a s 1 w tmp := by
  let v : Fin 1→ℕ := fun _=>1
  let xs : Fin 1→ℕ := fun _=>x.val
  have oneW : VectorWord m a w v := by
    intro i
    fin_cases i
    simpa [coefficientAddress,v] using one
  have baseW : VectorWord m b w xs := by
    intro i
    fin_cases i
    simpa [coefficientAddress,xs] using base
  have val1 : interpret (n:=p) v = 1 := by
    simp [v,interpret,canonicalPolynomial]
  have hprime := (Fact.out : p.Prime)
  obtain ⟨out,rr,ran,word,red,heap',eval,frame⟩ :=
    independent_core site layout ex ctrl oneW baseW (fun _=>hprime.one_lt)
      (fun _=>ZMod.val_lt x) val1 hprime.pos fit heap safe
  have eq : rr=(fun _ => (x^exponent).val) := by
    apply interpret_injective (by decide) hprime.one_lt _ _ red (fun _=>ZMod.val_lt _)
    rw [eval,scalar_interp,scalar_interp,map_pow,map_pow]
  have got := word 0
  rw [eq] at got
  exact ⟨out,ran,by simpa [coefficientAddress] using got,heap',frame⟩
end ANTLocal.Ch15.SEDLElim
