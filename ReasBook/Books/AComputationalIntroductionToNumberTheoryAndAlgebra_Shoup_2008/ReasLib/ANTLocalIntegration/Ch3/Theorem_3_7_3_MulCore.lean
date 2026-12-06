/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_MulLayout
@[expose] public section
namespace Ch3.SignedArithmetic
open ANTLocal.IntRAM ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing ANT.Ch4.TwoSquaresMachine.Multiplication
open CRT.SerialIO CRT.BinaryMerge CRT.BitRAM
open ANT.Ch4.ExtendedEuclid (occurs_seq)

def mulPorts (flip : Bool) : MultiplyPorts :=
  ⟨if flip then operandB else operandA, if flip then operandA else operandB,
   resultBank,zeroBank,if flip then wordWidth else firstWidth,workWidth⟩
def clearAddend := stagedTransfer ⟨zeroBank,zeroBank,workWidth⟩ true
def mulLeaf (flip neg : Bool) :=
  seq clearAddend (seq (configuredMultiplyAdd (mulPorts flip)) (signedOutput resultBank workWidth neg))

theorem mulLeaf_accurate (flip neg : Bool) : accurate (mulLeaf flip neg) := by
  intro e;cases flip <;> cases neg <;> rfl

private theorem operand_fits (x : ℤ) : x.natAbs < 2^(bitLength x) :=
  (Nat.lt_size_self x.natAbs).trans_le (Nat.pow_le_pow_right (by decide) (le_max_right _ _))

private theorem product_fits (a b : ℤ) :
    (a.natAbs*b.natAbs).size+2 ≤ pairLength a b ∧ a.natAbs*b.natAbs < 2^(pairLength a b) := by
  have h : a.natAbs*b.natAbs < 2^(bitLength a + bitLength b) := by
    rw [pow_add]
    exact (Nat.mul_le_mul_left _ (operand_fits b).le).trans_lt
      (Nat.mul_lt_mul_of_pos_right (operand_fits a) (by positivity))
  have eq := pair_length a b
  simp only [binaryDigits_length_eq_bitLength] at eq
  exact ⟨by have u := Nat.size_le.mpr h;omega,h.trans_le (Nat.pow_le_pow_right (by decide) (by omega))⟩

/-- Choose the shorter word for the outer column count. All row scans have the
length of the joint input, giving a product rather than a square-of-the-longer bound. -/
private theorem multiply_clock (wa wb t n : ℕ) (a : 1 ≤ wa) (b : 1 ≤ wb)
    (ta : t ≤ wa) (tb : t ≤ wb) (frame : n=5+wa+wb) :
    4+6*n+(18+20*n+t*(12+23*n)+(19+11*n)) ≤ 600*(wa*wb) := by
  have ha : wa ≤ wa*wb := by simpa using Nat.mul_le_mul_left wa b
  have hb : wb ≤ wa*wb := by simpa using Nat.mul_le_mul_right wb a
  have h1 : t*wa ≤ wa*wb := by simpa [Nat.mul_comm] using Nat.mul_le_mul_right wa tb
  have h2 : t*wb ≤ wa*wb := Nat.mul_le_mul_right wb ta
  have expand : t*n=5*t+t*wa+t*wb := by rw [frame];ring
  have formula : 4+6*n+(18+20*n+t*(12+23*n)+(19+11*n))=41+37*n+12*t+23*(t*n) := by ring
  omega

theorem mulLeaf_run (P : Program) (pc B : ℕ) (a b : ℤ) (m : Memory) (flip neg : Bool)
    (loc : Occurs P pc (mulLeaf flip neg)) (ready : MulLayout a b m)
    (shorter : if flip then bitLength b ≤ bitLength a else bitLength a ≤ bitLength b)
    (safe : StoreBound B m) (room : heapStart+4*pairLength a b ≤ B) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+(mulLeaf flip neg).length,z⟩
      (600*(bitLength a*bitLength b)) B ∧ outputMatches z [signed neg (a.natAbs*b.natAbs)] := by
  let n := pairLength a b
  let wa := bitLength a
  let wb := bitLength b
  let t := if flip then wb else wa
  let x := if flip then b.natAbs else a.natAbs
  let y := if flip then a.natAbs else b.natAbs
  let l := if flip then heapStart+n else heapStart
  let r := if flip then heapStart else heapStart+n
  let d := heapStart+2*n
  let h := heapStart+3*n
  let p := mulPorts flip
  change heapStart+4*n ≤ B at room
  have frame : n=5+wa+wb := by simpa only [binaryDigits_length_eq_bitLength] using pair_length a b
  have ta : t ≤ wa := by cases flip <;> first | exact le_rfl | exact shorter
  have tb : t ≤ wb := by cases flip <;> first | exact le_rfl | exact shorter
  have bounded : heapStart ≤ l ∧ heapStart ≤ r ∧ l+n ≤ d ∧ r+n ≤ d := by cases flip <;> simp [l,r,d] <;> omega
  have qFits : x < 2^t := by cases flip <;> exact operand_fits _
  have prod : x*y=a.natAbs*b.natAbs := by cases flip <;> simp [x,y,Nat.mul_comm]
  have qAddr : m p.q=(l:ℤ) := by cases flip <;> first | exact ready.ptrs.left | exact ready.ptrs.right
  have vAddr : m p.base=(r:ℤ) := by cases flip <;> first | exact ready.ptrs.left | exact ready.ptrs.right
  have qWord : NaturalWord m l n x := by cases flip <;> first | exact ready.left | exact ready.right
  have vWord : NaturalWord m r n y := by cases flip <;> first | exact ready.left | exact ready.right
  have count : m p.count=(t:ℤ) := by cases flip <;> first | exact ready.widthA | exact ready.widthB
  have ports : p.High := by cases flip <;> constructor <;> decide
  obtain ⟨clear,rest⟩ := occurs_seq (a:=clearAddend) loc rfl
  obtain ⟨mul,emit⟩ := occurs_seq (a:=configuredMultiplyAdd p) rest (by cases flip <;> rfl)
  obtain ⟨u,cp,zero,stable⟩ := stagedTransfer_run P pc h h n B ⟨zeroBank,zeroBank,workWidth⟩ m true clear
    (by decide) (by decide) (by decide) ready.zeroAddr ready.zeroAddr ready.ptrs.width
    (by dsimp [h,heapStart];omega) (by dsimp [h,heapStart];omega) (by dsimp [h];omega) (by dsimp [h];omega) (.inl le_rfl) safe
  have low (i : ℕ) (hi : 128 ≤ i) (lo : i < h) := stable i hi (.inl lo)
  have reg (i : ℕ) (hi : 128 ≤ i) (lo : i < 259) := low i hi (by dsimp [h,heapStart];omega)
  have qLow : p.q < 259 := by cases flip <;> decide
  have vLow : p.base < 259 := by cases flip <;> decide
  have countLow : p.count < 259 := by cases flip <;> decide
  have clean : NaturalWord u h n 0 := NaturalWord.zero (fun i hi => zero i hi)
  have qa' := (reg _ ports.q qLow).trans qAddr
  have ba' := (reg _ ports.base vLow).trans vAddr
  have da' := (reg resultBank (by decide) (by decide)).trans ready.ptrs.dest
  have za' := (reg zeroBank (by decide) (by decide)).trans ready.zeroAddr
  have nw' := (reg workWidth (by decide) (by decide)).trans ready.ptrs.width
  have co' := (reg _ ports.count countLow).trans count
  have qr' : NaturalWord u l n x := qWord.transport fun i hi =>
    low _ (by dsimp [heapStart] at bounded;omega) (by dsimp [h,d] at *;omega)
  have vr' : NaturalWord u r n y := vWord.transport fun i hi =>
    low _ (by dsimp [heapStart] at bounded;omega) (by dsimp [h,d] at *;omega)
  have geometry : MulAddGeometry l r d h t n B := by
    have hl : 259 ≤ l := by dsimp [heapStart] at bounded;omega
    have hr : 259 ≤ r := by dsimp [heapStart] at bounded;omega
    refine ⟨⟨hl,hr,?_,?_,?_,?_,.inl (by omega),.inl bounded.2.2.2⟩,?_,?_,.inr ?_⟩ <;>
      dsimp [d,h,heapStart] at * <;> omega
  obtain ⟨v,mp,word,tail⟩ := configuredMultiplyAdd_run P (pc+9) l r d h t n x y 0 B u p mul ports
    (by change resultBank < 259;decide) geometry qa' (vr'.as_inverseWord ba') da' (clean.as_inverseWord za')
    nw' co' (fun i hi => qr'.digits i (by omega)) qFits (by simpa [prod] using (product_fits a b).2) (bound_at_end cp)
  have src : InverseWord v resultBank d n ((a.natAbs*b.natAbs:ℕ):ℤ) := by
    have pd : p.dest=resultBank := rfl
    simpa only [Nat.zero_add,prod,pd] using word
  have widthAt : v workWidth=(n:ℤ) :=
    (tail _ (by decide) (.inl (by dsimp [d,heapStart,workWidth];omega))).trans nw'
  obtain ⟨z,ep,done⟩ := signedOutput_run P (pc+9+68) resultBank workWidth d n _ B v neg emit
    (by decide) (by dsimp [d,heapStart];omega) (by dsimp [d];omega) (product_fits ..).1 src widthAt (bound_at_end mp)
  have len : (mulLeaf flip neg).length=105 := by cases flip <;> cases neg <;> rfl
  rw [len]
  exact ⟨z,boundedPath_mono (boundedPath_trans cp (boundedPath_trans mp ep))
    (multiply_clock wa wb t n (le_max_left _ _) (le_max_left _ _) ta tb frame),done⟩
end Ch3.SignedArithmetic
