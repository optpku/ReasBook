/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ColumnResume

/-! Convert a reduced pair of word fields to the book's rational encoding.
The sign bit comes from the magnitude computation. Each magnitude is
emitted by a word program, and both concatenations copy their inputs. -/
namespace FlatnessBits.RawCanonical
open RawReader Binary FractionExpr Polynomial

def emit (f : WordReduce.Fields) : Option (Bits × ℕ) := do
  let (xs,t) ← EmitNatural.emit f.top
  let (ys,u) ← EmitNatural.emit f.bottom
  let (zs,v) := WireJoin.left xs ys [] (t+u)
  return WireJoin.left [f.negative] zs [] v

def price (w p q : ℕ) :=
  (EmitNatural.cost w p + EmitNatural.cost w q +
    2*((natural p).length+(natural q).length)+3) +
    2*(1+((natural p).length+(natural q).length))+3

def charge (a b : ℤ) :=
  let g := Nat.gcd a.natAbs b.natAbs
  price (width a b) (a.natAbs/g) (b.natAbs/g)

theorem digits (a : ℤ) (d : ℕ) (hd : d ≠ 0) :
    rational (Rat.divInt a d) =
      [decide (a < 0)] ++ (natural (a.natAbs/Nat.gcd a.natAbs d) ++
        natural (d/Nat.gcd a.natAbs d)) := by
  obtain ⟨hn,hq,_⟩ := ReducedPair.fields a d hd
  rw [← ReducedPair.correct _ _ hd,rational,hn,hq,integer]
  have hp : a < 0 → 0 < a.natAbs/Nat.gcd a.natAbs d := by
    intro ha
    have h : 0 < a.natAbs := Int.natAbs_pos.mpr ha.ne
    exact Nat.div_pos (Nat.le_of_dvd h (Nat.gcd_dvd_left _ _))
      (Nat.gcd_pos_of_pos_left _ h)
  by_cases h : a < 0
  · have := hp h
    rw [if_pos h,Int.natAbs_neg,Int.natAbs_natCast,
      decide_eq_true (show -((a.natAbs / Nat.gcd a.natAbs d : ℕ) : ℤ) < 0 by omega),
      decide_eq_true h]
    rfl
  · rw [if_neg h,Int.natAbs_natCast,decide_eq_false
      (show ¬ ((a.natAbs / Nat.gcd a.natAbs d : ℕ) : ℤ) < 0 from not_lt.mpr (Int.natCast_nonneg _)),decide_eq_false h]
    rfl

theorem execution (a b : ℤ) (hb : 0 < b) :
    emit (fields a b) = some (rational (Rat.divInt a b),charge a b) := by
  let g := Nat.gcd a.natAbs b.natAbs
  have ha : (a.natAbs/g).size ≤ width a b :=
    (Nat.size_le_size (Nat.div_le_self _ _)).trans (by simp only [width,EncodingSize.integer_eq]; omega)
  have hd : (b.natAbs/g).size ≤ width a b :=
    (Nat.size_le_size (Nat.div_le_self _ _)).trans (by simp only [width,EncodingSize.integer_eq]; omega)
  have e := digits a b.natAbs (by omega)
  rw [Int.natAbs_of_nonneg hb.le] at e
  rw [e]
  simp only [emit,fields,WordReduce.raw,EmitNatural.execution _ _ ha,EmitNatural.execution _ _ hd,
    Option.bind_eq_bind,Option.bind_some,Option.pure_def,WireJoin.result,List.reverse_nil,
    List.nil_append,List.length_singleton,List.length_append,charge,price,g]

theorem lengths (a b : ℤ) (hb : 0 < b) :
    (rational (Rat.divInt a b)).length < (pair a b).length ∧
      charge a b ≤ 20*(pair a b).length+30 := by
  let g := Nat.gcd a.natAbs b.natAbs
  have ha := Nat.size_le_size (Nat.div_le_self a.natAbs g)
  have hd := Nat.size_le_size (Nat.div_le_self b.natAbs g)
  have e := digits a b.natAbs (by omega)
  rw [Int.natAbs_of_nonneg hb.le] at e
  rw [e]
  unfold g at ha hd
  simp only [pair,integer,List.length_append,List.length_cons,List.length_nil,natural_length,
    charge,price,EmitNatural.cost,width,EncodingSize.integer_eq]
  omega

def one : ReadSystem.Parser Bits := fun xs ↦ do
  let (f,ys,t) ← RawReader.read xs
  let (zs,u) ← emit f
  return (zs,ys,t+u)

open BasisProducts (raw)
def out (e : Expr) := rational (val e)
def costOne (e : Expr) := RawReader.cost (num e) (den e) + charge (num e) (den e)

theorem one_spec (e : Expr) (tail : Bits) :
    one (raw e ++ tail) = some (out e,tail,costOne e) := by
  change one (pair (num e) (den e) ++ tail) = _
  simp only [one,RawReader.execution _ _ (den_pos e),Option.bind_eq_bind,Option.bind_some,
    execution _ _ (den_pos e),out,costOne,value,Option.pure_def]

noncomputable def rateOne : Polynomial ℕ := RawReader.rate + (20*X+30)

theorem one_bound (e : Expr) :
    (out e).length < (raw e).length ∧ costOne e ≤ rateOne.eval (raw e).length := by
  obtain ⟨l,h⟩ := lengths (num e) (den e) (den_pos e)
  rw [value] at l
  refine ⟨l,?_⟩
  rw [rateOne,eval_add,eval_add,eval_mul,eval_ofNat,eval_X,eval_ofNat]
  exact Nat.add_le_add (RawReader.cost_bound _ _) h

/-- Consume exactly m records and preserve the unconsumed input. -/
def take : ℕ → ReadSystem.Parser Bits
  | 0 => fun xs ↦
    let z := RoutineRun.attach [] []
    some (z.1,xs,z.2)
  | m+1 => fun xs ↦ do
    let (a,ys,t) ← one xs
    let (b,zs,u) ← take m ys
    let (v,k) := WireJoin.left a b [] (t+u)
    return (v,zs,k)

noncomputable def per : Polynomial ℕ := rateOne + (2*X+3)

theorem collect (es : List Expr) (tail : Bits) (L : ℕ)
    (hl : (es.flatMap raw).length ≤ L) :
    ∃ t, take es.length (es.flatMap raw ++ tail) = some (es.flatMap out,tail,t) ∧
      (es.flatMap out).length ≤ (es.flatMap raw).length ∧
      t ≤ es.length * per.eval L + 2 := by
  induction es with
  | nil =>
    exact ⟨2,by simp [take,RoutineRun.attached],le_rfl,by simp⟩
  | cons e es ih =>
    rw [List.flatMap_cons,List.length_append] at hl
    obtain ⟨t,he,hle,ht⟩ := ih (by omega)
    obtain ⟨ho,hc⟩ := one_bound e
    have hm := hc.trans (evalMono rateOne (show (raw e).length ≤ L by omega))
    let k := costOne e+t+2*((out e).length+(es.flatMap out).length)+3
    refine ⟨k,?_,?_,?_⟩
    · simp only [List.flatMap_cons,List.append_assoc,take,one_spec,
        Option.bind_eq_bind,Option.bind_some,he,WireJoin.result,List.reverse_nil,
        List.nil_append,Option.pure_def,k]
    · rw [List.flatMap_cons,List.flatMap_cons,List.length_append,List.length_append]
      omega
    · rw [List.length_cons,Nat.succ_mul]
      have hper : per.eval L = rateOne.eval L + (2*L+3) := by
        rw [per,eval_add,eval_add,eval_mul,eval_ofNat,eval_X,eval_ofNat]
      unfold k
      omega

noncomputable def budget : Polynomial ℕ := X * per + 2

theorem normalized (es : List Expr) (tail : Bits) :
    ∃ t, take es.length (es.flatMap raw ++ tail) = some (es.flatMap out,tail,t) ∧
      (es.flatMap out).length ≤ (es.flatMap raw).length ∧
      t ≤ budget.eval (es.flatMap raw).length := by
  have hs : es.length ≤ (es.flatMap raw).length := by
    induction es with
    | nil => simp
    | cons e es ih =>
      have := (one_bound e).1
      rw [List.length_cons,List.flatMap_cons,List.length_append]
      omega
  obtain ⟨t,he,hl,ht⟩ := collect es tail _ le_rfl
  refine ⟨t,he,hl,ht.trans ?_⟩
  rw [budget,eval_add,eval_mul,eval_X,eval_ofNat]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hs) _

open Conforti96 RationalOrthogonal MatrixPackets

def encode {d : ℕ} (X : Table d) :=
  (cells d).flatMap fun c ↦ rational (X c.1 c.2)

theorem product {d : ℕ} (B : RationalBasis d) (U : Change d) (tail : Bits) :
    ∃ t, take (d*d) (ColumnRun.result B U ++ tail) =
      some (encode (columns B U),tail,t) ∧
      (encode (columns B U)).length ≤ (ColumnRun.result B U).length ∧
      t ≤ budget.eval (ColumnRun.result B U).length := by
  let f := fun c : FractionTape.Cell d ↦ WordBasisColumns.entry B U c.1 c.2
  have h := normalized ((cells d).map f) tail
  have he : (fun x ↦ out (f x)) = (fun x : FractionTape.Cell d ↦
      rational (columns B U x.1 x.2)) := by
    funext c
    rw [out,show val (f c) = _ from ColumnRun.identifies B U c]
  simp only [List.length_map,count,List.flatMap_map] at h
  rw [he] at h
  exact h

def run (cap d : ℕ) (xs : Bits) : Option (Bits × ℕ × ℕ) := do
  let (ys,t) ← ColumnResume.eval cap d xs
  let (zs,[],u) ← take (d*d) ys | none
  return (zs,t,u)

theorem certified : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (B : RationalBasis d) (U : Change d)
    (cap : ℕ), ∃ t u, run cap d (BasisFields.source B U) =
      some (encode (columns B U),t,u) ∧ (encode (columns B U)).length < t ∧
      t+u ≤ p.eval (B.encodingSize + RestoreSize.matrixSize U) := by
  obtain ⟨p,hp⟩ := ColumnRun.certified
  refine ⟨p + budget.comp p,?_⟩
  intro d B U cap
  obtain ⟨t,ht,hl,hb⟩ := hp B U
  rw [ColumnRun.eval,IndexedCode.exact_run] at ht
  obtain ⟨u,hu,hs,hk⟩ := product B U []
  rw [List.append_nil] at hu
  refine ⟨t,u,?_,hs.trans_lt hl,?_⟩
  · simp only [run,ColumnResume.trace,run_mono ht (Nat.le_add_right _ cap),
      Option.bind_eq_bind,Option.bind_some,hu,Option.pure_def]
  · rw [eval_add,eval_comp]
    exact Nat.add_le_add hb (hk.trans (evalMono _ (hl.le.trans hb)))

theorem columns_order {n : ℕ} (A : Table n) :
    encode A = (List.ofFn A).flatMap rationals := by
  have h {α : Type} (f : Fin n → α) : List.ofFn f = (ids n).map f := by
    rw [ids,List.map_ofFn]; rfl
  rw [encode,cells,List.flatMap_assoc,h,List.flatMap_map]
  apply congrArg (fun f : Fin n → Bits ↦ (ids n).flatMap f)
  funext i
  rw [List.flatMap_map,rationals,h,List.flatMap_map]

def write {n : ℕ} (B : RationalBasis n) (U : Change n) (cap : ℕ) := do
  let (xs,r) := ColumnWire.write B U
  let (ys,t,u) ← run cap n xs
  return (ys,r+t+u)

theorem written : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (B : RationalBasis d) (U : Change d)
    (cap : ℕ), ∃ t, write B U cap =
      some ((List.ofFn (columns B U)).flatMap rationals,t) ∧
      ((List.ofFn (columns B U)).flatMap rationals).length < t ∧
      t ≤ p.eval (B.encodingSize + RestoreSize.matrixSize U) := by
  obtain ⟨p,hp⟩ := certified
  refine ⟨ColumnWire.writerCost.comp (3*X)+p,?_⟩
  intro d B U cap
  obtain ⟨r,hr,hw⟩ := ColumnWire.written B U
  obtain ⟨t,u,ht,hl,hb⟩ := hp B U cap
  rw [← columns_order]
  refine ⟨r+t+u,?_,by omega,?_⟩
  · simp only [write,hr,ht,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  · rw [eval_add,eval_comp,eval_mul,eval_ofNat,eval_X,Nat.add_assoc]
    refine Nat.add_le_add (hw.trans (evalMono _ ?_)) hb
    rw [BasisFields.size]
    have := MatrixPackets.square U
    omega

end FlatnessBits.RawCanonical
