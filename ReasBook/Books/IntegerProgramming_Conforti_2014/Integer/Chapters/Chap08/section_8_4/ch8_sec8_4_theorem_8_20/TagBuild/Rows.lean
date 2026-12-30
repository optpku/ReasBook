/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.TagBuild.Tags

namespace CuttingStockProblem.Cells820.TagBuild
open BitRun
variable {m L n : ℕ}

abbrev Prefix (m L n : ℕ) := (Fin n → SmallTag m L) × List Ends
abbrev Box (m L : ℕ) := (Axis m → SmallTag m L) × List Ends

/-- The label component is a shared chain of cons cells. The endpoint
component is an explicit list, in the column order of Windows.rows. -/
def prepend (a : Item m L) (r : Prefix m L n) : Prefix m L (n+1) :=
  (Fin.cons a.1 r.1, a.2 :: r.2)

def rows (xs : List (Item m L)) : (n : ℕ) → Work (List (Prefix m L n))
  | 0 => pure [(Fin.elim0,[])]
  | n+1 => do cross prepend xs (← rows xs n)

def reindex (r : Prefix m L (m+1)) : Box m L :=
  (fun i => r.1 ((finSuccEquiv m).symm i),r.2)

def windows (m L : ℕ) (W : Word) : Work (List (Box m L)) := do
  let xs ← active m L W
  let rs ← rows xs (m+1)
  visit (fun r => pure (reindex r)) rs

lemma rows_length (xs : List (Item m L)) (n : ℕ) :
    (rows xs n).out.length = xs.length^n := by
  induction n <;> simp_all [rows,cross_out,List.length_product,pow_succ']

lemma rows_steps (xs : List (Item m L)) (n : ℕ) :
    (rows xs n).steps ≤ 1+n*(6*(xs.length+1)^n+4*xs.length+2) := by
  induction n with
  | zero => simp [rows]
  | succ n ih =>
    simp only [rows,bind_steps,cross_steps,rows_length]
    have h₁ : (xs.length+1)^n ≤ (xs.length+1)^(n+1) := Nat.pow_le_pow_right (Nat.succ_pos xs.length) (Nat.le_succ n)
    have h₂ : xs.length*(6*xs.length^n+4) ≤ 6*(xs.length+1)^(n+1)+4*xs.length := by
      have := Nat.pow_le_pow_left (Nat.le_succ xs.length) (n+1)
      rw [pow_succ' xs.length] at this
      nlinarith
    have h₃ := Nat.mul_le_mul_left n
      (show 6*(xs.length+1)^n+4*xs.length+2 ≤ 6*(xs.length+1)^(n+1)+4*xs.length+2 by omega)
    rw [Nat.succ_mul n]
    omega

lemma prod_map {α β γ δ : Type} (xs : List α) (ys : List β) (f : α → γ) (g : β → δ) :
    xs.map f ×ˢ ys.map g = (xs ×ˢ ys).map fun z => (f z.1,g z.2) := by
  induction xs <;> simp_all [List.product_cons,Function.comp_def]

variable (p : CuttingStockProblem m)

def annotate (f : Fin n → SmallTag m p.fieldBits) : Prefix m p.fieldBits n :=
  (f,List.ofFn fun i => ends p (f i))

lemma rows_out (xs : List (SmallTag m p.fieldBits)) (n : ℕ) :
    (rows (xs.map (item p)) n).out = (Windows.choices xs n).map (annotate p) := by
  induction n with
  | zero => simp [rows,Windows.choices,annotate]
  | succ n ih =>
    simp only [rows,bind_out,cross_out,ih,prod_map,Windows.choices,List.map_map]
    apply List.map_congr_left
    rintro ⟨a,r⟩ _
    simp [annotate,item,prepend,List.ofFn_succ]

def table (a : Windows.Window p) : List Ends :=
  List.ofFn fun i => ends p (a (finSuccEquiv m i))

theorem windows_out :
    (windows m p.fieldBits (enc p.stockWidth)).out =
      (Windows.windows p).map fun a => (a,table p a) := by
  simp only [windows,bind_out,active_out,rows_out,visit_spec,pure_out,List.map_map,
    Windows.windows]
  apply List.map_congr_left
  intro f _
  simp [annotate,reindex,table]

theorem windows_labels :
    (windows m p.fieldBits (enc p.stockWidth)).out.map Prod.fst = Windows.windows p := by
  simp [windows_out,Function.comp_def]

def windowCost (m L : ℕ) :=
  activeCost m L + (m+1)*(6*(count m L+1)^(m+1)+4*count m L+2) +
    4*Windows.limit m L + 4

theorem windows_steps :
    (windows m p.fieldBits (enc p.stockWidth)).steps ≤ windowCost m p.fieldBits := by
  let xs := (active m p.fieldBits (enc p.stockWidth)).out
  have hx : xs.length ≤ count m p.fieldBits := by
    unfold xs
    rw [active_out,List.length_map,← tags_length]
    exact List.length_filter_le _ _
  have hl : xs.length^(m+1) ≤ Windows.limit m p.fieldBits := Nat.pow_le_pow_left hx _
  have hr := rows_steps xs (m+1)
  have hb : (xs.length+1)^(m+1) ≤ (count m p.fieldBits+1)^(m+1) := Nat.pow_le_pow_left (Nat.succ_le_succ hx) (m+1)
  have hc := Nat.mul_le_mul_left (m+1)
    (show 6*(xs.length+1)^(m+1)+4*xs.length+2 ≤
        6*(count m p.fieldBits+1)^(m+1)+4*count m p.fieldBits+2 by omega)
  have ha := active_steps p
  simp only [windows,bind_steps,visit_steps,rows_length,pure_steps,List.map_const',
    List.sum_replicate,smul_eq_mul,mul_one,windowCost]
  unfold xs at *
  omega

end CuttingStockProblem.Cells820.TagBuild
