/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ColumnSize
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReducedInput

/-! Read unreduced pairs through the verified digit and ratio routines.
The decoding subtotal covers the actual digit loads and word operations.
Host reconstruction and the traversal of the decoded table are separate. -/
namespace FlatnessBits.ColumnValues
open Binary FractionExpr Conforti96 RationalOrthogonal Polynomial
open ReadSystem (Parser many)
open BasisProducts (raw)

def fraction : Parser ℚ := fun xs ↦ do
  let (a,ys,t) ← ReadDigits.int xs
  let (b,zs,u) ← ReadDigits.int ys
  if 0 < b then
    let (q,v) ← ReducedInput.ratio a b.natAbs
    return (q,zs,t+u+v)
  else none

def price (e : Expr) :=
  (3*(num e).natAbs.size+4) + (3*(den e).natAbs.size+4) +
    ReducedInput.cost (num e) (den e).natAbs

theorem fraction_eq (e : Expr) (tail : Bits) :
    fraction (raw e ++ tail) = some (val e,tail,price e) := by
  have h : ((den e).natAbs : ℤ) = den e := Int.natAbs_of_nonneg (den_pos e).le
  simp only [fraction,raw,List.append_assoc,ReadDigits.int_spec,Option.bind_eq_bind,
    Option.bind_some,if_pos (den_pos e),ReducedInput.ratio_spec,h,value,price,Option.pure_def]

noncomputable def rate : Polynomial ℕ := 10*X+20+WordRatio.limit

theorem price_bound (e : Expr) : price e ≤ rate.eval (raw e).length := by
  have hw : ReducedInput.width (num e) (den e).natAbs ≤ (raw e).length := by
    simp only [raw,integer,List.length_append,List.length_cons,natural_length,ReducedInput.width]
    omega
  have h := (WordRatio.bound _ (num e) _ (ReducedInput.den_size (num e) (den e).natAbs)).trans
    (evalMono WordRatio.limit hw)
  simp only [price,rate,eval_add,eval_mul,eval_ofNat,eval_X,ReducedInput.cost,
    FractionOps.loadCost,Int.natAbs_natCast]
  unfold ReducedInput.width at *
  omega

theorem collect {α β : Type} {get : Parser β} {put : α → Bits} {v : α → β} {K : ℕ}
    {m : ℕ} (f : Fin m → α)
    (h : ∀ i tail, ∃ t, get (put (f i) ++ tail) = some (v (f i),tail,t) ∧ t ≤ K)
    (tail : Bits) :
    ∃ t, many get m ((List.ofFn f).flatMap put ++ tail) =
      some ((fun i ↦ v (f i)),tail,t) ∧ t ≤ m*K := by
  induction m generalizing tail with
  | zero =>
    have e : (Fin.elim0 : Fin 0 → β) = fun i ↦ v (f i) := Subsingleton.elim _ _
    exact ⟨0,by simp [many,e],by simp⟩
  | succ m ih =>
    let g := fun i : Fin m ↦ f i.succ
    obtain ⟨t,ht,ha⟩ := h 0 ((List.ofFn g).flatMap put ++ tail)
    obtain ⟨u,hu,hb⟩ := ih g (fun i ↦ h i.succ) tail
    have he : Fin.cons (v (f 0)) (fun i ↦ v (g i)) = fun i ↦ v (f i) :=
      Fin.cons_self_tail (fun i ↦ v (f i))
    refine ⟨t+u,?_,?_⟩
    · rw [List.ofFn_succ,List.flatMap_cons,List.append_assoc,many]
      change ((get (put (f 0) ++ ((List.ofFn g).flatMap put ++ tail))).bind _) = _
      rw [ht]
      simp only [Option.bind_eq_bind,Option.bind_some,hu,he]
      rfl
    · rw [Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add hb ha

variable {n : ℕ} (B : RationalBasis n) (U : Change n)

def putRow (xs : Fin n → Expr) := (List.ofFn xs).flatMap raw
def vec (xs : Fin n → Expr) := fun i ↦ val (xs i)
def read (d : ℕ) := many (many fraction d) d

theorem arranged : ColumnRun.result B U =
    (List.ofFn (WordBasisColumns.entry B U)).flatMap putRow := by
  have h {α : Type} (f : Fin n → α) : List.ofFn f = (MatrixPackets.ids n).map f := by
    rw [MatrixPackets.ids,List.map_ofFn]; rfl
  rw [ColumnRun.result,ColumnTape.pack,MatrixPackets.cells,List.flatMap_assoc,h,List.flatMap_map]
  apply congrArg (fun f : Fin n → Bits ↦ (MatrixPackets.ids n).flatMap f)
  funext i
  rw [putRow,h,List.flatMap_map,List.flatMap_map]
  rfl

noncomputable def budget : Polynomial ℕ := X * rate.comp (4*(4+10*X))

theorem decoded (tail : Bits) :
    ∃ t, read n (ColumnRun.result B U ++ tail) = some (columns B U,tail,t) ∧
      t ≤ budget.eval (WordBasisColumns.size B U) := by
  let K := rate.eval (4*(4+10*WordBasisColumns.size B U))
  have h (j i : Fin n) (ys : Bits) : ∃ t,
      fraction (raw (WordBasisColumns.entry B U j i) ++ ys) =
        some (val (WordBasisColumns.entry B U j i),ys,t) ∧ t ≤ K :=
    ⟨_,fraction_eq _ _, (price_bound _).trans (evalMono _
      ((RawAdd.length _).trans (Nat.mul_le_mul_left 4 (WordBasisColumns.entry_weight B U j i))))⟩
  obtain ⟨t,ht,hu⟩ := collect (get := many fraction n) (put := putRow) (v := vec)
    (K := n*K) (WordBasisColumns.entry B U)
    (fun j ↦ collect (v := val) (put := raw) (get := fraction) _ (h j)) tail
  have he : (fun j ↦ vec (WordBasisColumns.entry B U j)) = columns B U := by
    funext j i
    exact WordBasisColumns.value B U j i
  rw [he] at ht
  refine ⟨t,by rw [arranged]; exact ht,hu.trans ?_⟩
  rw [← Nat.mul_assoc,budget,eval_mul,eval_X,eval_comp,eval_mul,eval_add,eval_mul,
    eval_ofNat,eval_ofNat,eval_X]
  exact Nat.mul_le_mul_right _ ((MatrixPackets.square U).trans (Nat.le_add_left _ _))

end FlatnessBits.ColumnValues

namespace FlatnessBits.ColumnValues
open Conforti96 RationalOrthogonal Polynomial

def withFuel (d : ℕ) (xs : Bits) (f : ℕ) : Option (Table d × ℕ × ℕ) := do
  let (ys,t) ← ColumnFetch.executeView d xs f
  let (z,[],u) ← read d ys | none
  return (z,t,u)

def run (d : ℕ) (xs : Bits) := withFuel d xs (ColumnRun.limit xs.length)

theorem execution {n : ℕ} (B : RationalBasis n) (U : Change n) {t : ℕ}
    (ht : ColumnRun.eval n (BasisFields.source B U) = some (ColumnRun.result B U,t)) :
    ∃ u, run n (BasisFields.source B U) = some (columns B U,t,u) ∧
      u ≤ budget.eval (B.encodingSize + RestoreSize.matrixSize U) := by
  obtain ⟨u,hu,hs⟩ := decoded B U []
  rw [List.append_nil] at hu
  refine ⟨u,?_,hs⟩
  simp only [run,withFuel,ColumnFetch.eval_eq,ht,Option.bind_eq_bind,Option.bind_some,hu]
  rfl

theorem certified : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (A : RationalBasis d) (V : Change d),
    ∃ t u, run d (BasisFields.source A V) = some (columns A V,t,u) ∧
    (ColumnRun.result A V).length < t ∧
    t+u ≤ p.eval (A.encodingSize + RestoreSize.matrixSize V) := by
  obtain ⟨p,hp⟩ := ColumnRun.certified
  refine ⟨p+budget,?_⟩
  intro d A V
  obtain ⟨t,ht,hl,hu⟩ := hp A V
  obtain ⟨u,he,hv⟩ := execution A V ht
  refine ⟨t,u,he,hl,?_⟩
  rw [eval_add]
  exact Nat.add_le_add hu hv

end FlatnessBits.ColumnValues
