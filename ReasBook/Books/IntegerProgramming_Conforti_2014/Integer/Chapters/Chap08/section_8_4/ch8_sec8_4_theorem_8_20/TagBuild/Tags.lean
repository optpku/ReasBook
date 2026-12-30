/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.TagBuild.Endpoints

/-! The unary positions of a tag are shared between all pairs using them.
The second range is built two positions at a time. No binary input value
is used as a unary iteration count. -/
namespace CuttingStockProblem.Cells820.TagBuild
open BitRun
variable {m L : ℕ}

def grow {n : ℕ} (xs : List (Fin n)) : Work (List (Fin (n+1))) := do
  let ys ← visit (fun i => pure i.succ) xs
  return 0::ys

theorem grow_spec (n : ℕ) :
    (grow (List.finRange n)).out = List.finRange (n+1) ∧
    (grow (List.finRange n)).steps = 3+4*n := by
  constructor
  · simp only [grow,bind_out,pure_out,visit_spec,List.finRange_succ]
  · simp [grow,visit_steps,List.map_const',List.sum_replicate]; omega

def positions : (n : ℕ) → Work (List (Fin n))
  | 0 => pure []
  | n+1 => do grow (← positions n)

def doubled : (n : ℕ) → Work (List (Fin (2*n)))
  | 0 => pure []
  | n+1 => do grow (← grow (← doubled n))

def rangeCost (n : ℕ) := 1+2*n*(n+1)

theorem positions_spec (n : ℕ) :
    (positions n).out = List.finRange n ∧ (positions n).steps = rangeCost n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    simp only [positions,bind_out,bind_steps,ih.1,ih.2,(grow_spec n).1,(grow_spec n).2,
      true_and,rangeCost]
    ring

theorem doubled_spec (n : ℕ) :
    (doubled n).out = List.finRange (2*n) ∧ (doubled n).steps = rangeCost (2*n) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    simp only [doubled,bind_out,bind_steps,ih.1,ih.2,(grow_spec (2*n)).1,(grow_spec (2*n)).2,(grow_spec (2*n+1)).1,(grow_spec (2*n+1)).2,
      rangeCost]
    exact ⟨rfl,by ring⟩

variable {α β γ : Type}

def cross (f : α → β → γ) (xs : List α) (ys : List β) :=
  expand (fun x => visit (fun y => pure (f x y)) ys) xs

lemma cross_out (f : α → β → γ) (xs : List α) (ys : List β) :
    (cross f xs ys).out = (xs ×ˢ ys).map fun z => f z.1 z.2 := by
  simp only [cross,expand_spec,visit_spec,pure_out]
  induction xs <;> simp_all [List.product_cons,Function.comp_def]

lemma prod_out (xs : List α) (ys : List β) :
    (cross Prod.mk xs ys).out = xs ×ˢ ys := by simp [cross_out]

lemma cross_steps (f : α → β → γ) (xs : List α) (ys : List β) :
    (cross f xs ys).steps = 1+xs.length*(6*ys.length+4) := cartesian_steps _ _ _

def tags (m L : ℕ) : Work (List (SmallTag m L)) := do
  let ks ← positions (L+1)
  let js ← doubled (m+2)
  let ksjs ← cross Prod.mk ks js
  let lr ← cross Prod.mk ks ks
  cross Prod.mk ksjs lr

def count (m L : ℕ) := (L+1)*(2*(m+2))*((L+1)*(L+1))
def tagsCost (m L : ℕ) :=
  rangeCost (L+1)+rangeCost (2*(m+2))+(L+1)*(6*(2*(m+2))+4)+
  (L+1)*(6*(L+1)+4)+(L+1)*(2*(m+2))*(6*((L+1)*(L+1))+4)+7

lemma tags_length (m L : ℕ) : (Windows.tags m L).length = count m L := by
  simp only [Windows.tags,List.length_product,List.length_finRange,count]

theorem tags_out (m L : ℕ) : (tags m L).out = Windows.tags m L := by
  simp only [tags,bind_out,(positions_spec _).1,(doubled_spec _).1,prod_out,Windows.tags]

theorem tags_steps (m L : ℕ) : (tags m L).steps = tagsCost m L := by
  simp only [tags,bind_steps,(positions_spec _).1,(positions_spec _).2,(doubled_spec _).1,
    (doubled_spec _).2,prod_out,cross_steps,List.length_product,List.length_finRange,tagsCost]
  ring

abbrev Item (m L : ℕ) := SmallTag m L × Ends

def inspect (W : Word) (a : SmallTag m L) : Work (Option (Item m L)) := do
  let e ← endpoints W (m+2) a.1.1 a.1.2 a.2.1 a.2.2
  let ok ← leW e.1 e.2
  return if ok then some (a,e) else none

def select (W : Word) : List (SmallTag m L) → Work (List (Item m L))
  | [] => pure []
  | a::as => do
    let h ← inspect W a
    let t ← select W as
    return match h with | none => t | some i => i::t

def active (m L : ℕ) (W : Word) : Work (List (Item m L)) := do
  select W (← tags m L)

variable (p : CuttingStockProblem m)

def ends (a : SmallTag m p.fieldBits) : Ends :=
  ((Windows.lower (m+2) p.stockWidth (widen p a)).bits,
   (Windows.upper (m+2) p.stockWidth (widen p a)).bits)

def item (a : SmallTag m p.fieldBits) : Item m p.fieldBits := (a,ends p a)

lemma inspect_out (a : SmallTag m p.fieldBits) :
    (inspect (enc p.stockWidth) a).out =
      if Windows.admits p a then some (item p a) else none := by
  simp only [inspect,bind_out,pure_out,endpoints_out _ _ _ _ _ _ a.1.2.isLt,le_out,
    Windows.admits,item,ends,widen]
  simp only [enc_bits]
  rfl

lemma select_out (xs : List (SmallTag m p.fieldBits)) :
    (select (enc p.stockWidth) xs).out = (xs.filter (Windows.admits p)).map (item p) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [select,bind_out,pure_out,inspect_out,ih,List.filter_cons]
    cases Windows.admits p a <;> simp

theorem active_out :
    (active m p.fieldBits (enc p.stockWidth)).out = (Windows.active p).map (item p) := by
  simp only [active,bind_out,tags_out,select_out,Windows.active]

theorem active_labels :
    (active m p.fieldBits (enc p.stockWidth)).out.map Prod.fst = Windows.active p := by
  simp [active_out,Function.comp_def,item]

def itemCost (m L : ℕ) := fee (m+2) L + 2*L+9
def activeCost (m L : ℕ) := tagsCost m L + count m L * itemCost m L + 2

lemma inspect_steps (a : SmallTag m p.fieldBits) :
    (inspect (enc p.stockWidth) a).steps + 3 ≤ itemCost m p.fieldBits := by
  have h := endpoints_steps _ _ _ _ _ _ _ (fieldW p) a.1.2.isLt
    (Nat.le_of_lt_succ a.1.1.isLt) (Nat.le_of_lt_succ a.2.1.isLt) (Nat.le_of_lt_succ a.2.2.isLt)
  have u : Windows.upper (m+2) p.stockWidth (widen p a) < 2^p.fieldBits :=
    lt_of_le_of_lt (min_le_left _ _) (fieldW p)
  have t := le_steps (Windows.lower (m+2) p.stockWidth (widen p a)) _ _ u
  unfold widen at t
  simp only [inspect,bind_steps,pure_steps,endpoints_out _ _ _ _ _ _ a.1.2.isLt,itemCost]
  omega

lemma select_steps (xs : List (SmallTag m p.fieldBits)) :
    (select (enc p.stockWidth) xs).steps ≤ 1+xs.length*itemCost m p.fieldBits := by
  induction xs with
  | nil => simp [select]
  | cons a xs ih =>
    have := inspect_steps p a
    simp only [select,bind_steps,pure_steps,List.length_cons,Nat.succ_mul]
    omega

theorem active_steps :
    (active m p.fieldBits (enc p.stockWidth)).steps ≤ activeCost m p.fieldBits := by
  have h := select_steps p (Windows.tags m p.fieldBits)
  rw [tags_length] at h
  simp only [active,bind_steps,tags_out,tags_steps,activeCost]
  omega

end CuttingStockProblem.Cells820.TagBuild
