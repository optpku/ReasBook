/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerGuard

/-! Preparing both operands of a translation in (9.9), multiplying
them and returning a canonical integer. -/
namespace FlatnessBits.LayerProduct
open Binary PairPadding LayerFeed

def prepare (x y : ℤ) := PlainTape.finish (PlainTape.signed y ∘ PlainTape.signed x)

def compute (xs : Bits) : Option (Bits × ℕ) := do
  let ((p,q),t) ← LayerGuard.words xs
  let (zs,u) ← multiply p q
  let (ys,v) ← IndexedCode.evalCode SignedOutput.code zs (SignedOutput.fuel zs.length)
  return (ys,t+u+v)

def product (x y : ℤ) : Option (ℤ × ℕ) := do
  let a := prepare x y
  let (bs,t) ← compute a.1
  let (z,[],u) ← CompactSigned.int bs | none
  return (z,a.2+t+u)

theorem cap (w : ℕ) (h : 2 ≤ w) :
    16*w+3+(30*w+mulCost w+SignedOutput.fuel w)+(3*w+4) ≤ 23*mulCost w := by
  unfold SignedOutput.fuel ProgramChain.allowance WordMagnitude.negCost
  unfold mulCost addCost doubleCost
  nlinarith [Nat.mul_le_mul_left w h]

theorem emitted (x y : ℤ) :
    let w := width x y
    ∃ t, compute (input x y) = some (integer (x*y),t) ∧
      t ≤ 30*w+mulCost w+SignedOutput.fuel w := by
  intro w
  have hw : EncodingSize.integer (x*y) ≤ w := by
    have h := RestoreSize.integer_mul x y
    simp only [EncodingSize.integer_eq] at h ⊢
    unfold w width
    omega
  obtain ⟨v,hv⟩ := SignedOutput.execution w (x*y) hw
  have hb := (cost_bounds hv).2.1
  refine ⟨LayerGuard.ticks x y+mulCost w+v,?_,?_⟩
  · simp only [compute, LayerGuard.operands, Option.bind_eq_bind, Option.bind_some,
      multiply_word, word_length, IndexedCode.exact_run]
    unfold w at hv
    rw [hv]
    rfl
  · have ht : LayerGuard.ticks x y ≤ 30*w := LayerGuard.tick_limit _ _
    omega

theorem measured (x y : ℤ) :
    ∃ t, product x y = some (x*y,t) ∧ t ≤ 23*mulCost (OriginWords.width x y) := by
  obtain ⟨t,ht,hb⟩ := emitted x y
  have he : (prepare x y).1 = input x y :=
    (PlainTape.flushed (PlainTape.join (PlainTape.int_ok x) (PlainTape.int_ok y))).output
  have hs : (prepare x y).2 ≤ 8*(input x y).length+3 :=
    (PlainTape.flushed (PlainTape.join (PlainTape.int_ok x) (PlainTape.int_ok y))).bounds.2
  have hu := ReadDigits.int_spec (x*y) []
  rw [List.append_nil,← CompactSigned.int_eq] at hu
  refine ⟨(prepare x y).2+t+(3*(x*y).natAbs.size+4),?_,?_⟩
  · simp only [product,he,ht,hu,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  · have hw : OriginWords.width x y = width x y := by
      simp only [OriginWords.width, EncodingSize.integer_eq,width]; omega
    have hl : (input x y).length = 2*width x y := by
      simp only [input,List.length_append,integer,List.length_cons,natural_length,width];omega
    have hz : EncodingSize.integer (x*y) ≤ OriginWords.width x y := RestoreSize.integer_mul _ _
    rw [hw, EncodingSize.integer_eq] at hz
    rw [hw]
    have := cap (width x y) (by unfold width;omega)
    omega

open BranchSearch FractionValue
variable {n : ℕ}

theorem products (x : ℤ) (v : Fin n → ℤ) :
    Same (tabulate n (fun i ↦ OriginWords.product x (v i)))
      (tabulate n (fun i ↦ product x (v i))) := by
  induction n with
  | zero => exact unchanged _
  | succ n ih =>
    obtain ⟨u,hu,hb⟩ := measured x (v 0)
    rw [tabulate,tabulate,OriginWords.product_spec,hu]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rcases ih (fun i ↦ v i.succ) with ⟨a,b⟩ | ⟨ys,t,w,a,b,h⟩
    · rw [a,b]; exact .inl ⟨rfl,rfl⟩
    · rw [a,b]
      exact .inr ⟨_,mulCost (OriginWords.width x (v 0))+t,u+w,rfl,rfl,by omega⟩

def origin (c : Cut n) (j : ℤ) : Option ((Fin (n + 1) → ℤ) × ℕ) := do
  let (g,t) ← RowGcd.run c.d
  let (q,u) ← ReducedQuotient.run j g
  let (v,w) ← tabulate (n+1) fun i ↦ product q.num (c.T i 0)
  return (v,t+u+w)

theorem translation (c : Cut n) (j : ℤ) : Same (OriginWords.run c j) (origin c j) := by
  unfold OriginWords.run origin
  rcases RowGcd.run c.d with _|⟨g,t⟩
  · exact .inl ⟨rfl,rfl⟩
  simp only [Option.bind_eq_bind, Option.bind_some]
  rcases ReducedQuotient.run j g with _|⟨q,u⟩
  · exact .inl ⟨rfl,rfl⟩
  simp only [Option.bind_some]
  rcases products q.num (fun i ↦ c.T i 0) with ⟨a,b⟩ | ⟨z,w,v,a,b,h⟩
  · rw [a,b]; exact .inl ⟨rfl,rfl⟩
  · rw [a,b]
    exact .inr ⟨z,t+u+w,t+u+v,rfl,rfl,by omega⟩

end FlatnessBits.LayerProduct
