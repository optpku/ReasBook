/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RawCanonical

/-! Read and replace vectors on a rational tape, restoring the input on reads. -/
namespace FlatnessBits.TableSlice
open Stream SwapField MatrixProbe Conforti96 RationalOrthogonal

def copySign : Block := fun k ↦
  [.pop false (k+5) (k+1) (k+3),.emit false (k+2),.push true false (k+5),
   .emit true (k+4),.push true true (k+5)]

def magnitude : Block := fun k ↦
  [.pop false (k+10) (k+1) (k+3),.emit false (k+2),.push true false (k+10),
   .emit true (k+4),.push true true (k+5),
   .pop false (k+10) (k+6) (k+8),.emit false (k+7),.push true false k,
   .emit true (k+9),.push true true k]

theorem bit (b : Bool) (r : Bits) : Pass copySign [b] r (b::r) [b] 3 := by
  intro pre post tail acc out fuel cost p h
  cases b <;> simp [p,SwapField.state,copySign,List.append_assoc,execute,advance] at h ⊢ <;>
    rw [h] <;> rfl

theorem digits (n : ℕ) (r : Bits) :
    Pass magnitude (natural n) r ((natural n).reverse ++ r)
      (natural n) (3*(natural n).length) := by
  induction n using Nat.binaryRec' generalizing r with
  | zero =>
    intro pre post tail acc out fuel cost p h
    simp [natural,p,SwapField.state,magnitude,List.append_assoc,execute,advance] at h ⊢
    rw [h]; rfl
  | bit b n hb ih =>
    rw [show natural (Nat.bit b n) = true :: b :: natural n by
      simp [natural, Nat.bits_append_bit n b hb]]
    intro pre post tail acc out fuel cost p h
    have e := ih (b::true::r) pre post tail (acc ++ [true,b]) out fuel cost (by
      simpa [p,List.reverse_cons,List.append_assoc] using h)
    have ar (k : ℕ) : k + 3*((natural n).length+1+1) = k + 3*(natural n).length + 6 := by omega
    rw [List.length_cons,List.length_cons,ar,ar]
    cases b <;> simp [p,SwapField.state,magnitude,List.append_assoc,execute,advance] at e ⊢
    all_goals rw [e]; rfl

def copyRat := copySign ⊙ₛ magnitude ⊙ₛ magnitude

theorem copied (q : ℚ) (r : Bits) :
    Pass copyRat (rational q) r ((rational q).reverse ++ r) (rational q)
      (3*(rational q).length) := by
  simpa [copyRat,rational,integer,List.reverse_cons,List.reverse_append,List.append_assoc,
    Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
    (bit (decide (q.num < 0)) r).seq ((digits q.num.natAbs _).seq (digits q.den _))

theorem copies (l : List ℚ) (r : Bits) :
    Pass (repeatB copyRat l.length) (l.flatMap rational) r
      ((l.flatMap rational).reverse ++ r) (l.flatMap rational) (3*(l.flatMap rational).length) := by
  induction l generalizing r with
  | nil =>
    intro pre post tail acc out fuel cost p he
    simpa [repeatB,nilB] using he
  | cons a l ih =>
    simpa only [List.flatMap_cons,List.length_cons,repeatB,List.reverse_append,
      List.append_assoc,List.length_append,Nat.mul_add] using (copied a r).seq (ih _)

def block (i k : ℕ) :=
  (repeatB BasisFields.passRat i ⊙ₛ repeatB copyRat k) ⊙ₛ SwapField.restore

theorem exact (a b : List ℚ) (tail : Bits) :
    let x := a.flatMap rational
    let y := b.flatMap rational
    Keep (block a.length b.length) ((x ++ y) ++ tail) y (4*x.length+5*y.length+1) := by
  have h := (BasisFields.passList a BasisFields.saved_rat []).seq (copies b _)
  rw [List.append_nil,List.nil_append,← List.reverse_append] at h
  have e := keep h tail
  rw [List.length_append] at e
  dsimp only
  unfold block
  convert e using 1
  omega

theorem size (i k pc : ℕ) : (block i k pc).length = i*15+k*25+3 := by
  rw [block,seqB,List.length_append,seqB,List.length_append,
    ColumnSize.rep (f := BasisFields.passRat) (k := 15) (fun _ ↦ rfl),
    ColumnSize.rep (f := copyRat) (k := 25) (fun _ ↦ rfl)]
  rfl

open FractionTape (At)
variable {n : ℕ}

def row (d j : ℕ) := block (j*d) d

theorem row_spec {l : List (Vec n)} {j : ℕ} {x : Vec n} (h : At l j x) (tail : Bits) :
    Bounded (row n j) (l.flatMap rationals ++ tail) (rationals x)
      (5*(l.flatMap rationals ++ tail).length+1) := by
  obtain ⟨a,b,ha,rfl⟩ := h
  have e := exact (a.flatMap List.ofFn) (List.ofFn x) (b.flatMap rationals ++ tail)
  rw [FractionTape.width (k := n) List.ofFn (fun _ ↦ List.length_ofFn),ha,
    List.length_ofFn,List.flatMap_assoc] at e
  change Keep (row n j) ((a.flatMap rationals ++ rationals x) ++
    (b.flatMap rationals ++ tail)) (rationals x)
      (4*(a.flatMap rationals).length+5*(rationals x).length+1) at e
  rw [List.flatMap_append,List.flatMap_cons,← List.append_assoc,List.append_assoc]
  refine ⟨_,e,?_⟩
  simp only [List.length_append]
  omega

theorem rows {α : Type} (l : List (Vec n)) (tail : Bits) (indices : List α)
    (addr : α → ℕ) (data : α → Vec n) (h : ∀ i, At l (addr i) (data i)) :
    let xs := l.flatMap rationals ++ tail
    Bounded (blocks (fun i ↦ row n (addr i)) indices) xs
      (indices.flatMap fun i ↦ rationals (data i)) (indices.length*(5*xs.length+1)) :=
  grouped _ _ _ (fun i ↦ row_spec (h i) tail)

open MatrixPackets (ids)
open RawCanonical (encode)

def read (j : Fin n) := program (row n j.val)

theorem read_spec (T : Table n) (j : Fin n) (tail : Bits) :
    let xs := encode T ++ tail
    ∃ t, run (read j) xs (1+(5*xs.length+1)) = some (rationals (T j),t) ∧
      t ≤ 1+(5*xs.length+1) := by
  rw [RawCanonical.columns_order]
  exact (row_spec (MatrixPackets.at_index T j) tail).finish

def addr (j i : Fin n) := if i = j then 0 else i.val+1
def replace (j : Fin n) := program (blocks (fun i ↦ row n (addr j i)) (ids n))

theorem at_update (T : Table n) (j i : Fin n) (v : Vec n) :
    At (v :: List.ofFn T) (addr j i) (Function.update T j v i) := by
  by_cases h : i = j
  · subst i
    simp only [addr,Function.update_self]
    exact ⟨[],List.ofFn T,rfl,rfl⟩
  · rw [addr,if_neg h,Function.update_of_ne h]
    obtain ⟨a,b,ha,hb⟩ := MatrixPackets.at_index T i
    exact ⟨v::a,b,by simp [ha],by rw [hb]; rfl⟩

theorem replace_spec (T : Table n) (j : Fin n) (v : Vec n) (tail : Bits) :
    let xs := rationals v ++ encode T ++ tail
    ∃ t, run (replace j) xs (1+n*(5*xs.length+1)) =
      some (encode (Function.update T j v),t) ∧ t ≤ 1+n*(5*xs.length+1) := by
  have h := (rows (v::List.ofFn T) tail (ids n) (addr j)
    (Function.update T j v) (fun i ↦ at_update T j i v)).finish
  rw [List.flatMap_cons,ids,List.length_ofFn] at h
  rw [RawCanonical.columns_order,RawCanonical.columns_order,
    show List.ofFn (Function.update T j v) =
        (List.ofFn (id : Fin n → Fin n)).map (Function.update T j v) by
      rw [List.map_ofFn]; rfl,List.flatMap_map]
  exact h

theorem replace_size (j : Fin n) :
    (replace j).length ≤ n * (n*n*15+n*25+3) + 1 := by
  have ha (i : Fin n) : addr j i ≤ n := by
    unfold addr
    split
    · omega
    · exact i.isLt
  have hb (i : Fin n) (pc : ℕ) :
      (row n (addr j i) pc).length ≤ n*n*15+n*25+3 := by
    rw [row,size]
    have := Nat.mul_le_mul_right n (ha i)
    omega
  rw [replace,program,List.length_append,List.length_singleton]
  simpa only [ids,List.length_ofFn] using Nat.add_le_add_right
    (block_size (g := fun i ↦ row n (addr j i)) (ids n) hb 0) 1

def pair (j k : Fin n) := program (row n j.val ⊙ₛ row n (n+k.val))

theorem pair_spec (X T : Table n) (j k : Fin n) (tail : Bits) :
    let xs := (encode X ++ encode T) ++ tail
    ∃ t, run (pair j k) xs (10*xs.length+3) = some (rationals (X j) ++ rationals (T k),t) ∧
      t ≤ 10*xs.length+3 := by
  have a := FractionTape.left (MatrixPackets.at_index X j) (List.ofFn T)
  have b := FractionTape.right (MatrixPackets.at_index T k) (List.ofFn X)
  rw [List.length_ofFn] at b
  have e := ((row_spec a tail).seq (row_spec b tail)).finish
  rw [List.flatMap_append] at e
  rw [RawCanonical.columns_order,RawCanonical.columns_order]
  have s (l : ℕ) : 1+((5*l+1)+(5*l+1)) = 10*l+3 := by omega
  rw [s] at e
  exact e

theorem pair_size (j k : Fin n) :
    (pair j k).length ≤ (n*n*15+n*25+3)+(2*n*n*15+n*25+3)+1 := by
  have h : n+k.val ≤ 2*n := by omega
  rw [pair,program,List.length_append,List.length_singleton,seqB,List.length_append,row,row,size,size]
  gcongr
  exact j.isLt.le

theorem update (X : Table n) (j : Fin n) (tail : Bits) :
    let T := table X j.val
    let v := residual (X j) T j
    let xs := rationals v ++ encode T ++ tail
    ∃ t, run (replace j) xs (1+n*(5*xs.length+1)) =
      some (encode (table X (j.val+1)),t) ∧ t ≤ 1+n*(5*xs.length+1) := by
  rw [table,dif_pos j.isLt]
  exact replace_spec _ _ _ _

def extract (j : Fin n) (xs : Bits) := IndexedCode.evalCode (read j) xs (1+(5*xs.length+1))

def productColumn (B : RationalBasis n) (U : Change n) (j : Fin n) (cap : ℕ) := do
  let (ys,t) ← RawCanonical.write B U cap
  let (zs,u) ← extract j ys
  return (zs,t+u)

open Polynomial
theorem column_bound : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (A : RationalBasis d) (U : Change d)
    (j : Fin d) (cap : ℕ), ∃ t, productColumn A U j cap = some (rationals (columns A U j),t) ∧
      t ≤ p.eval (A.encodingSize + RestoreSize.matrixSize U) := by
  obtain ⟨p,h⟩ := RawCanonical.written
  refine ⟨6*p+2,?_⟩
  intro d A U j cap
  obtain ⟨t,ht,hl,hc⟩ := h A U cap
  rw [← RawCanonical.columns_order] at ht hl
  obtain ⟨u,he,hu⟩ := read_spec (columns A U) j []
  rw [List.append_nil] at he hu
  refine ⟨t+u,?_,?_⟩
  · simp only [productColumn,ht,Option.bind_eq_bind,Option.bind_some,extract,IndexedCode.exact_run,
      he,Option.pure_def]
  · rw [eval_add,eval_mul,eval_ofNat,eval_ofNat]
    omega

end FlatnessBits.TableSlice
