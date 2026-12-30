/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LevelHeader

namespace FlatnessBits.LevelRows
open BranchSearch Binary Polynomial
variable {m n : ℕ}

open LayerSlices (allowed)
open EncodingSize (integerVector)
open DescentShared (pair share)
open LayerBatch (size allowance)
open DescentVolume (limit)

def output (c : Cut n) (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ) :=
  share (ResidualPath.rows c.D) ((allowed c c.levels).map (pair c A b))

def stages {α : Type} (ct : Option (α × ℕ)) (gd : Option (ℕ × ℕ))
    (ls : Option (List ℤ × ℕ)) (pack : α → ℕ → List ℤ → Option (Bits × ℕ))
    (head : α → Bits → Option (Bits × ℕ)) := do
  let (c,t) ← ct
  let (g,k) ← gd
  let (js,e) ← ls
  let (xs,w) ← pack c g js
  let (ys,h) ← head c xs
  return (ys,t+k+e+w+h)

theorem staged {α : Type} {ct : Option (α × ℕ)} {gd : Option (ℕ × ℕ)}
    {ls : Option (List ℤ × ℕ)} (pack : α → ℕ → List ℤ → Option (Bits × ℕ))
    (head : α → Bits → Option (Bits × ℕ)) {c : α} {t g k e w h : ℕ}
    {js : List ℤ} {xs ys : Bits}
    (ec : ct = some (c,t)) (ek : gd = some (g,k)) (ee : ls = some (js,e))
    (ew : pack c g js = some (xs,w)) (ea : head c xs = some (ys,h)) :
    stages ct gd ls pack head = some (ys,t+k+e+w+h) := by
  simp only [stages,ec,ek,ee,ew,ea,Option.bind_eq_bind,Option.bind_some,Option.pure_def]

def run (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ)
    (d : Fin (n+1) → ℤ) (l u : ℚ) :=
  stages (RowTransform.cut d l u) (RowGcd.run d) (MeasuredLevels.run l u)
    (fun c => LevelPacked.run c A b) LevelHeader.run

/-- The bound includes discarded levels as well as every retained child.
Its domain is the bounded list length proved for the textbook directions. -/
theorem certified (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ)
    (d : Fin (n+1) → ℤ) (l u : ℚ),
    let c := makeCut d l u
    c.levels.length ≤ limit n →
    ∃ t, run A b d l u = some (output c A b,t) ∧
      (output c A b).length < t ∧ t ≤ p.eval (size A b d l u) := by
  obtain ⟨p,hp⟩ := RowTransform.certified
  obtain ⟨q,hq⟩ := RowGcd.certified
  obtain ⟨r,hr⟩ := LevelPacked.assembled n
  obtain ⟨v,hv⟩ := LevelHeader.certified n
  obtain ⟨z,hz⟩ := MeasuredLevels.certified
  let width := allowance + C (limit n)
  let total := p + r.comp width
  refine ⟨p + q + C (limit n+1)*z + r.comp width + v.comp total,?_⟩
  intro m A b d l u c hn
  let s := size A b d l u
  have hd : integerVector d ≤ s := by unfold s size; omega
  have hs : s ≤ width.eval s := by simp only [width,allowance,eval_add,eval_C,eval_X]; omega
  have ht (i k) : EncodingSize.integer (c.T i k) ≤ width.eval s := by
    simp only [width,allowance,eval_add,eval_C,eval_X]
    exact ((NormalForm.transform_size d i k).trans (RowAssembly.wide d hd)).trans
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  have hj (j) (h : j ∈ c.levels) : EncodingSize.integer j ≤ width.eval s :=
    (Levels.size (l := l) (u := u) h).trans ((Nat.le_add_left _ _).trans hs)
  have hl : c.levels.length ≤ width.eval s := by
    simp only [width,eval_add,eval_C]
    exact hn.trans (Nat.le_add_left _ _)
  obtain ⟨t,et,bt⟩ := hp d
  obtain ⟨k,ek,bk⟩ := hq d
  obtain ⟨e,ee,be⟩ := hz l u
  obtain ⟨w,ew,bw⟩ := hr c A b c.levels (width.eval s)
    ((show rational_linear_system_encoding_size A b ≤ s by unfold s size; omega).trans hs)
    (hd.trans hs) ht hl hj
  have b₁ : t + RestoreSize.matrixSize c.T ≤ p.eval s := bt.trans (evalMono p hd)
  have b₂ := bk.trans (evalMono q hd)
  have b₃ : e ≤ (limit n+1) * z.eval s :=
    be.trans (Nat.mul_le_mul (Nat.add_le_add_right hn 1) (evalMono _ (Nat.le_add_left _ _)))
  have sum : total.eval s = p.eval s + r.eval (width.eval s) := by
    simp only [total,eval_add,eval_comp]
  obtain ⟨a,ea,ba,ca⟩ := hv c ((allowed c c.levels).map (pair c A b)) (total.eval s)
    (by rw [sum]; exact ((Nat.le_add_left _ _).trans b₁).trans (Nat.le_add_right _ _))
    (by rw [sum]; exact ((Nat.le_add_left _ _).trans bw).trans (Nat.le_add_left _ _))
  have ec : RowTransform.cut d l u = some (c,t) := by rw [RowTransform.cut,et]; rfl
  change MeasuredLevels.run l u = some (c.levels,e) at ee
  change LevelPacked.run c A b (coefficientGcd d).natAbs c.levels = _ at ew
  refine ⟨t+k+e+w+a,?_,ba.trans_le (Nat.le_add_left _ _),?_⟩
  · exact staged (fun c => LevelPacked.run c A b) LevelHeader.run ec ek ee ew ea
  · change _ ≤ (p + q + C (limit n+1)*z + r.comp width + v.comp total).eval s
    rw [eval_add,eval_add,eval_add,eval_add,eval_mul,eval_C,eval_comp,eval_comp]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      ((Nat.le_add_right _ _).trans b₁) b₂) b₃) ((Nat.le_add_right _ _).trans bw)) ca

end FlatnessBits.LevelRows
