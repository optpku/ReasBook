/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PacketRow

/-! Read a single triple, write the signed result, then read back the field
for the typed column array. Counts include the three source writers and
both joins. Typed array access and conversion to initial words are external. -/
namespace FlatnessBits.OperandShear
open Binary OperandPad Conforti96
attribute [local irreducible] OperandBundle.routine OperandBundle.evaluate
open WordShear (width fits)
open PacketRow (cap cap_add compute computed)
variable (x y a : ℤ)

def write (xs : Bits) := IndexedCode.evalCode SignedOutput.code xs (SignedOutput.fuel xs.length)

def ticks (w : ℕ) (z : ℤ) (h : EncodingSize.integer z ≤ w) : ℕ :=
  ((write (word w z)).get (by
    obtain ⟨t,ht⟩ := SignedOutput.execution w z h
    rw [write,word_length,IndexedCode.exact_run,ht]; rfl)).2

theorem written (w : ℕ) (z : ℤ) (h : EncodingSize.integer z ≤ w) :
    write (word w z) = some (integer z,ticks w z h) ∧
    (integer z).length < ticks w z h ∧ ticks w z h ≤ SignedOutput.fuel w := by
  obtain ⟨t,ht⟩ := SignedOutput.execution w z h
  have e : write (word w z) = some (integer z,t) := by
    rw [write,word_length,IndexedCode.exact_run,ht]
  obtain ⟨_,hb,hl⟩ := cost_bounds ht
  simpa only [ticks,Option.get_of_eq_some _ e] using
    And.intro e (And.intro (show (integer z).length < t by simpa using hl) hb)

def bits (xs : Bits) : Option (Bits × ℕ) := do
  let (v,t) ← compute xs
  let (ys,u) ← write v
  return (ys,t+u)

def charge := PacketRow.loadTicks x y a + PacketRow.price (width x y a) +
  ticks (width x y a) (x + -a*y) (fits x y a)

theorem bits_spec : bits (input x y a) = some (integer (x + -a*y),charge x y a) ∧
    (integer (x + -a*y)).length < charge x y a := by
  obtain ⟨hw,hl,_⟩ := written _ _ (fits x y a)
  exact ⟨by simp only [bits,computed,hw,charge,Option.bind_eq_bind,Option.bind_some,Option.pure_def],hl.trans_le (Nat.le_add_left _ _)⟩

def source := WireWriter.join (WireWriter.signed x)
  (WireWriter.join (WireWriter.signed y) (WireWriter.signed a))

def writer (z : ℤ) := ticks (EncodingSize.integer z) z le_rfl

theorem signed (z : ℤ) : WireWriter.signed z = (integer z,writer z) := by
  have e := (written (EncodingSize.integer z) z le_rfl).1
  rw [write,word_length,IndexedCode.exact_run] at e
  rw [WireWriter.signed,TotalRun.agrees _ e]
  rfl

def initial := writer x + (writer y + writer a +
    (2*((integer y).length+(integer a).length)+3)) +
    (2*((integer x).length+(integer y ++ integer a).length)+3)

theorem start : source x y a = (input x y a,initial x y a) := by
  simp only [source,signed,WireWriter.join_eq,QueueFields.cat_spec,input,initial]

def row : Option (ℤ × ℕ) := do
  let (xs,i) := source x y a
  let (ys,t) ← bits xs
  let (z,[],u) ← RowDigits.signed ys | none
  return (z,i+t+u)

def total := initial x y a + charge x y a + (3*(x + -a*y).natAbs.size+4)

theorem row_spec : row x y a = some (x + -a*y,total x y a) := by
  have h := ReadDigits.int_spec (x + -a*y) []
  rw [List.append_nil] at h
  simp only [row,start,(bits_spec x y a).1,RowDigits.signed_eq,h,total,
    Option.bind_eq_bind,Option.bind_some,Option.pure_def]

def limit (w : ℕ) := 48*w*w+101*w+51

theorem writer_bound {w : ℕ} {z : ℤ} (h : EncodingSize.integer z ≤ w) :
    ticks w z h ≤ limit w := by
  apply (written w z h).2.2.trans
  simp only [SignedOutput.fuel,ProgramChain.allowance,WordMagnitude.negCost,limit]
  exact le_of_eq (by ring)

theorem input_bound {w : ℕ} {z : ℤ} (h : EncodingSize.integer z ≤ w) :
    writer z ≤ limit w := by
  apply (writer_bound (z := z) le_rfl).trans
  unfold limit
  gcongr

theorem overhead : initial x y a +
    ticks (width x y a) (x + -a*y) (fits x y a) + (3*(x + -a*y).natAbs.size+4)
    ≤ 4*limit (width x y a) + 11*width x y a + 7 := by
  have hx := input_bound (z := x) (w := width x y a) (by unfold width; omega)
  have hy := input_bound (z := y) (w := width x y a) (by unfold width; omega)
  have ha := input_bound (z := a) (w := width x y a) (by unfold width; omega)
  have hz := writer_bound (fits x y a)
  have hf := fits x y a
  rw [EncodingSize.integer_eq] at hf
  have hlen (v : ℤ) : (integer v).length = 2*EncodingSize.integer v := by
    rw [integer,List.length_cons,natural_length,EncodingSize.integer_eq]; omega
  rw [initial,List.length_append,hlen,hlen,hlen]
  have hw : width x y a = EncodingSize.integer x +
    (EncodingSize.integer a + EncodingSize.integer y) := rfl
  omega

theorem row_bound : total x y a ≤ cap (WordShear.ticks (width x y a)) := by
  let w := width x y a
  have ht : LoadedShear.ticks x y a = 6*w*w*w+43*w*w+70*w+36 := by
    simp only [LoadedShear.ticks,FractionOps.loadCost,show (-1 : ℤ).natAbs.size = 1 by decide,
      StackProduct.cost,StackProduct.perBit,StackProduct.addCost,FrameAdder.budget,doubleCost,
      w,width,EncodingSize.integer_eq]
    ring
  have hh := overhead x y a
  have hw : 3 ≤ w := by simp only [w,width,EncodingSize.integer_eq]; omega
  have hc : 6*w*w*w+43*w*w+70*w+36 + (4*limit w+11*w+7) ≤ LoadedShear.cap (WordShear.ticks w) := by
    simp only [LoadedShear.cap,limit,WordShear.ticks,termCost,mulCost,addCost,doubleCost]
    ring_nf
    omega
  have hr := PacketRow.charge_bound x y a
  rw [ht] at hr
  have he : w ≤ WordShear.ticks w := by
    simp only [WordShear.ticks,termCost,mulCost,addCost,doubleCost]
    omega
  apply le_trans _ (PacketRow.absorb he (by omega))
  rw [total,charge]
  unfold w at *
  omega

variable {n : ℕ} (U : Change n) (j k : Fin n) (q : ℤ)

def run : Option (Change n × ℕ) := do
  if k < j then
    let (v,t) ← FractionValue.tabulate n fun i ↦ row (U i j) (U i k) q
    return (Matrix.of (fun i l ↦ if l = j then v i else U i l),t)
  else none

def cost := ∑ i, total (U i j) (U i k) q

theorem execution (h : k < j) :
    run U j k q = some (U * Matrix.transvection k j (-q),cost U j k q) := by
  have ht := FractionValue.tabulate_spec n (fun i ↦ row (U i j) (U i k) q)
    (fun i ↦ U i j + -q * U i k) (fun i ↦ total (U i j) (U i k) q)
    (fun i ↦ row_spec _ _ _)
  have he : Matrix.of (fun i l ↦ if l = j then U i j + -q * U i k else U i l) =
      U * Matrix.transvection k j (-q) := by
    ext i l
    by_cases hl : l = j
    · subst l
      simp
    · simp [hl]
  simp only [run,if_pos h,ht,Option.bind_eq_bind,Option.bind_some,he,cost,Option.pure_def]

theorem compared : cost U j k q ≤ cap (WordShear.cost U j k q) := by
  let f (i : Fin n) := WordShear.ticks (width (U i j) (U i k) q)
  have h (s : Finset (Fin n)) : ∑ i ∈ s, cap (f i) ≤ cap (∑ i ∈ s, f i) := by
    induction s using Finset.induction_on with
    | empty => simp [cap]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi]
      exact (Nat.add_le_add_left ih _).trans (cap_add _ _)
  exact (Finset.sum_le_sum (fun i _ ↦ row_bound (U i j) (U i k) q)).trans (h Finset.univ)

end FlatnessBits.OperandShear
