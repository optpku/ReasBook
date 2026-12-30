/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_MatrixCommit
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_OperandShear

/-! Count the input writers, the matrix instruction trace and the decoder.
The old arithmetic charge already dominates the input length up to a factor two. -/
namespace FlatnessBits.MatrixCharge
open Conforti96 RestoreSize Polynomial MatrixCommit
open MatrixPackets (input)
open MatrixWrite (emit enc readCost decode)
variable {n : ℕ} (U : Change n) (j k : Fin n) (a : ℤ)
attribute [local irreducible] routine applyStep budget

def source := WireWriter.join (WireWriter.signed a) (emit U)
def initial := OperandShear.writer a + (emit U).2 +
    (2*((integer a).length+(enc U).length)+3)

theorem start : source U a = (input U a,initial U a) := by
  have h := (WriteLoop.emit_bound U le_rfl).1
  unfold source
  rw [h,OperandShear.signed,WireWriter.join_eq,QueueFields.cat_spec]
  rfl

theorem ran : ∃ t, applyStep j k (input U a) = some (enc (result U a j k),t) ∧
    t ≤ budget (input U a).length := by
  obtain ⟨t,h,_,hb⟩ := IndexedCode.measured (produces U a j k)
  exact ⟨t,by rw [exact_step]; exact h,by rw [exact_budget j k]; exact hb⟩

def ticks := PacketRow.timeOf _ (ran U j k a)

theorem counted :
    applyStep j k (input U a) = some (enc (result U a j k),ticks U j k a) ∧
    (enc (result U a j k)).length < ticks U j k a ∧
    ticks U j k a ≤ budget (input U a).length := by
  obtain ⟨t,h,hl,hb⟩ := IndexedCode.measured (produces U a j k)
  have ht := PacketRow.recorded _ (ran U j k a)
  refine ⟨ht.1,?_,ht.2⟩
  rw [← exact_step,ht.1] at h
  cases h
  exact hl

def run : Option (Change n × ℕ) := do
  let (xs,r) := source U a
  let (ys,t) ← applyStep j k xs
  let (V,[],u) ← decode n ys | none
  return (V,r+t+u)

def cost := initial U a + ticks U j k a + readCost (result U a j k)

theorem execution :
    run U j k a = some (U * Matrix.transvection k j (-a),cost U j k a) := by
  simp only [run,start,(counted U j k a).1,(MatrixWrite.read_cost _).1,
    Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  rfl

theorem matrix_le (B : RationalBasis n) (i : Fin n) :
    matrixSize U ≤ WordBasisColumns.cost B U := by
  rw [matrixSize,WordBasisColumns.cost]
  simp only [EncodingSize.integerVector_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun v _ ↦ le_trans ?_
    (Finset.single_le_sum (f := fun l ↦ ReducedValue.cost (WordBasisColumns.entry B U v l))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
  have h : (∑ r, EncodingSize.integer (U r v)) ≤
      EncodingSize.rationalVector (WordPoint.input (U.col v)) := by
    rw [EncodingSize.rationalVector_eq_sum]
    apply Finset.sum_le_sum
    intro r _
    change EncodingSize.integer (U r v) ≤ EncodingSize.rational ((U r v : ℤ) : ℚ)
    simp only [EncodingSize.rational_eq,EncodingSize.integer_eq,Rat.num_intCast,Rat.den_intCast]
    omega
  apply h.trans
  simp only [ReducedValue.cost,WordRatio.charge,DenSign.cost,WordBasisColumns.entry,
    FractionRows.dot_weight]
  omega

theorem scalar_le : EncodingSize.integer a ≤ WordShear.cost U j k a := by
  let f := fun i ↦ WordShear.ticks (WordShear.width (U i j) (U i k) a)
  apply le_trans _ (Finset.single_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
  simp only [f,WordShear.ticks,Binary.termCost,Binary.mulCost,Binary.addCost,Binary.doubleCost,
    WordShear.width]
  omega

noncomputable def factor (s : ℕ) :=
  1 + OperandShear.limit s + (QueueBuild.limit SignedOutput.bound).eval (2*s) +
  (4*s+3) + 3*budget (2*s)

noncomputable def cap (s : ℕ) := s*factor s

theorem factor_poly : ∃ p : Polynomial ℕ, ∀ s : ℕ, p.eval s = factor s := by
  obtain ⟨p,hp⟩ := (routine (0 : Fin 1) 0).polynomial
  refine ⟨1+(48*X*X+101*X+51)+(QueueBuild.limit SignedOutput.bound).comp (2*X)+
    (4*X+3)+3*p.comp (2*X),?_⟩
  intro s
  simp only [factor,OperandShear.limit,eval_add,eval_mul,eval_comp,eval_one,eval_ofNat,eval_X,hp,
    exact_budget (0 : Fin 1) 0]

theorem cap_poly : ∃ p : Polynomial ℕ, ∀ s : ℕ, p.eval s = cap s := by
  obtain ⟨p,hp⟩ := factor_poly
  exact ⟨X*p,fun s ↦ by rw [eval_mul,eval_X,hp,cap]⟩

theorem factor_mono {x y : ℕ} (h : x ≤ y) : factor x ≤ factor y := by
  obtain ⟨p,hp⟩ := factor_poly
  rw [← hp,← hp]
  exact evalMono _ h

theorem cap_add (s t : ℕ) : cap s + cap t ≤ cap (s+t) := by
  simp only [cap,Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left s (factor_mono (Nat.le_add_right _ _)))
    (Nat.mul_le_mul_left t (factor_mono (Nat.le_add_left _ _)))

theorem cap_id (s : ℕ) : s ≤ cap s :=
  Nat.le_mul_of_pos_right s (by unfold factor; omega)

theorem price {s : ℕ} (h : matrixSize U + EncodingSize.integer a ≤ s) :
    1 + cost U j k a ≤ factor s := by
  have hw := OperandShear.input_bound (z := a) (w := s) (by omega)
  have he := (WriteLoop.emit_bound U (a := s) (by omega)).2
  obtain ⟨_,hl,ht⟩ := counted U j k a
  have hr := (MatrixWrite.read_cost (result U a j k)).2
  have hm : budget (input U a).length ≤ budget (2*s) := by
    obtain ⟨p,hp⟩ := (routine j k).polynomial
    rw [exact_budget j k,exact_budget j k,← hp,← hp]
    apply evalMono
    rw [MatrixPackets.size]
    omega
  have hs := MatrixPackets.size U a
  rw [input,List.length_append] at hs
  unfold cost initial factor
  omega

theorem combined (B : RationalBasis n) {s : ℕ} (h : WordBasisColumns.cost B U ≤ s) :
    s + cost U j k a ≤ cap (s + WordShear.cost U j k a) := by
  let t := s + WordShear.cost U j k a
  have hp : 1 + cost U j k a ≤ factor t :=
    price U j k a (Nat.add_le_add ((matrix_le U B j).trans h) (scalar_le U j k a))
  have hn : 1 ≤ t := by
    have := scalar_le U j k a
    rw [EncodingSize.integer_eq] at this
    unfold t
    omega
  have ht := Nat.mul_le_mul_left t hp
  rw [Nat.mul_add,Nat.mul_one] at ht
  have hx := Nat.mul_le_mul_right (cost U j k a) hn
  rw [Nat.one_mul] at hx
  change _ ≤ t * factor t
  have : s ≤ t := Nat.le_add_right _ _
  omega

end FlatnessBits.MatrixCharge
