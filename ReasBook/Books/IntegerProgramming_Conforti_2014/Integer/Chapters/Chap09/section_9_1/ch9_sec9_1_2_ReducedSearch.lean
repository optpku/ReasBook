/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReducedValue
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FrameSearch
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordAffineSystem

/-! Transfer an aggregate instruction bound to expression evaluations with
word reduction, including empty tables. The new runs compute their own
instruction counts. The old counts only occur in proofs. -/
namespace FlatnessBits.ReductionBudget
open FractionExpr Polynomial

def Covers (t r : ℕ) : Prop := ∀ s, r ≤ s → t ≤ r * ReducedValue.limit.eval s

theorem width (w : ℕ) (e : Expr) : w + 1 ≤ FractionEval.charge w e := by
  induction e with
  | lit q => simp only [FractionEval.charge,FractionOps.loadCost]; omega
  | add a b ha hb | sub a b ha hb | mul a b ha hb =>
    rw [FractionEval.charge]
    omega

theorem scalar (e : Expr) :
    Covers (ReducedValue.cost e) (FractionEval.charge (weight e) e) := by
  intro s hs
  have hw := width (weight e) e
  have ht := (ReducedValue.bound e).trans (evalMono ReducedValue.limit
    (show weight e ≤ s by omega))
  exact ht.trans (Nat.le_mul_of_pos_left _ (by omega))

theorem plus {a b r t : ℕ} (ha : Covers a r) (hb : Covers b t) :
    Covers (a+b) (r+t) := by
  intro s hs
  rw [Nat.add_mul]
  exact Nat.add_le_add (ha s (by omega)) (hb s (by omega))

theorem total {ι : Type} [Fintype ι] {f g : ι → ℕ}
    (h : ∀ i, Covers (f i) (g i)) : Covers (∑ i, f i) (∑ i, g i) := by
  intro s hs
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi ↦ h i s ((Finset.single_le_sum
    (f := g) (fun _ _ ↦ Nat.zero_le _) hi).trans hs)

noncomputable def transform (p : Polynomial ℕ) := p * ReducedValue.limit.comp p + p

theorem transfer {a r z s : ℕ} {p : Polynomial ℕ} (h : Covers a r)
    (hp : r + z ≤ p.eval s) : a + z ≤ (transform p).eval s := by
  rw [transform,eval_add,eval_mul,eval_comp]
  have hr : r ≤ p.eval s := by omega
  exact Nat.add_le_add ((h _ hr).trans (Nat.mul_le_mul_right _ hr)) (by omega)

end FlatnessBits.ReductionBudget

namespace FlatnessBits.ReducedFrameMatrix
open FrameDet FractionExpr Polynomial
variable {n : ℕ} (u : Point n) (z : Frame n)

open WordFrameMatrix ReductionBudget

def run : Option (Columns.Shape n × ℕ) := do
  let (a,t) ← FractionValue.tabulate n fun i ↦
    FractionValue.tabulate n fun j ↦ ReducedValue.eval (entry u z i j)
  return (Matrix.of a,t)

def cost := ∑ i, ∑ j, ReducedValue.cost (entry u z i j)

theorem execution : run u z = some (matrix u z, cost u z) := by
  have h := FractionValue.tabulate_spec n
    (fun i ↦ FractionValue.tabulate n fun j ↦ ReducedValue.eval (entry u z i j))
    (fun i j ↦ z j i - u i)
    (fun i ↦ ∑ j, ReducedValue.cost (entry u z i j))
    (fun i ↦ FractionValue.tabulate_spec n _ _ _ (fun j ↦ ReducedValue.execution (entry u z i j)))
  rw [run,h]
  rfl

theorem covers : Covers (cost u z) (WordFrameMatrix.cost u z) :=
  total fun i ↦ total fun j ↦ scalar (entry u z i j)

theorem polynomial (d : ℕ) :
    ∃ p : Polynomial ℕ, ∀ (xs : List (Point d)) (u : Point d) (z : Frame d),
      u ∈ xs → From xs z →
      cost u z + rational_matrix_encoding_size (matrix u z) ≤ p.eval (PeakSize.peak xs) := by
  obtain ⟨p,hp⟩ := WordFrameMatrix.polynomial d
  exact ⟨transform p, fun xs u z hu hz ↦ transfer (covers u z) (hp xs u z hu hz)⟩

end FlatnessBits.ReducedFrameMatrix

open scoped Matrix
namespace FlatnessBits.ReducedAffineSystem
open FractionExpr FractionRows Columns Polynomial

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
  (B : Shape n) (u : Fin n → ℚ)

open WordAffineSystem ReductionBudget

def cost := (∑ i, ∑ j, ReducedValue.cost (entry A B i j)) + ∑ i, ReducedValue.cost (slack A b u i)

def run : Option ((Matrix (Fin m) (Fin n) ℚ × (Fin m → ℚ)) × ℕ) := do
  let (M,t) ← FractionValue.tabulate m fun i ↦
    FractionValue.tabulate n fun j ↦ ReducedValue.eval (entry A B i j)
  let (v,s) ← FractionValue.tabulate m fun i ↦ ReducedValue.eval (slack A b u i)
  return ((Matrix.of M,v),t+s)

theorem execution : run A b B u = some ((A * B, b - A *ᵥ u),cost A b B u) := by
  have hr (i : Fin m) := FractionValue.tabulate_spec n
    (fun j ↦ ReducedValue.eval (entry A B i j)) ((A * B) i) (fun j ↦ ReducedValue.cost (entry A B i j))
    (fun j ↦ by simp only [ReducedValue.execution, entry_val])
  unfold run
  rw [FractionValue.tabulate_spec m _ (fun i ↦ (A * B) i)
    (fun i ↦ ∑ j, ReducedValue.cost (entry A B i j)) hr]
  have hs := FractionValue.tabulate_spec m
    (fun i ↦ ReducedValue.eval (slack A b u i)) (b - A *ᵥ u) (fun i ↦ ReducedValue.cost (slack A b u i))
    (fun i ↦ by simp only [ReducedValue.execution, slack_val])
  simp only [Option.bind_eq_bind, Option.bind_some, hs]
  rfl

theorem covers : Covers (cost A b B u) (WordAffineSystem.cost A b B u) :=
  plus (total fun i ↦ total fun j ↦ scalar (entry A B i j))
    (total fun i ↦ scalar (slack A b u i))

theorem polynomial : ∃ p : Polynomial ℕ, ∀ {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (B : Shape n) (u : Fin n → ℚ),
    cost A b B u + rational_linear_system_encoding_size (A * B) (b - A *ᵥ u) ≤
      p.eval (n + rational_linear_system_encoding_size A b + rational_matrix_encoding_size B +
        EncodingSize.rationalVector u) := by
  obtain ⟨p,hp⟩ := WordAffineSystem.polynomial
  exact ⟨transform p, fun A b B u ↦ transfer (covers A b B u) (hp A b B u)⟩

end FlatnessBits.ReducedAffineSystem

namespace FlatnessBits.ReducedSearch
open FrameDet FrameBody Polynomial RationalGrid FlatnessGeometry ReductionBudget
open Columns (Shape)
open scoped Matrix
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def run : Option (Data n × Data n × ℕ × ℕ) := do
  let (xs,t) ← WordVertices.run A b
  let u ← xs.head?
  let (z,r) ← FramePick.run u xs
  let (B,w) ← ReducedFrameMatrix.run u z
  let ((U,v),l) ← ReducedAffineSystem.run A b B u
  let (ans,s) := ScaledSearch.run U v
  let (p,c) ← ans
  return ((B,u),p,c,t+r+w+l+s)

theorem replaceCost (k : ℕ) : Covers k k := by
  intro s _
  have h : 1 ≤ ReducedValue.limit.eval s := by
    simp only [ReducedValue.limit,eval_add,eval_ofNat]
    omega
  exact Nat.le_mul_of_pos_right _ h

set_option maxHeartbeats 600000 in
theorem simulate (B : Shape n) (u : Point n) (p : Data n) (c t : ℕ)
    (h : FrameSearch.run A b = some ((B, u), p, c, t)) :
    ∃ t', run A b = some ((B,u),p,c,t') ∧ Covers t' t := by
  cases hx : WordVertices.run A b with
  | none => simp [FrameSearch.run,FrameStart.run,FrameStart.pick,hx] at h
  | some x =>
    obtain ⟨xs,i⟩ := x
    cases hu : xs.head? with
    | none => simp [FrameSearch.run,FrameStart.run,FrameStart.pick,hx,hu] at h
    | some y =>
      cases hz : FramePick.run y xs with
      | none => simp [FrameSearch.run,FrameStart.run,FrameStart.pick,hx,hu,hz] at h
      | some z' =>
        obtain ⟨z,j⟩ := z'
        let D := matrix y z
        cases hs : ScaledSearch.run (A * D) (b - A *ᵥ y) with
        | mk a l =>
          unfold D at hs
          cases a with
          | none =>
            simp [FrameSearch.run,FrameStart.run,FrameStart.pick,hx,hu,hz,
              WordFrameMatrix.execution,WordAffineSystem.execution,hs] at h
          | some pair =>
            obtain ⟨p',c'⟩ := pair
            have he : some ((matrix y z,y),p',c',i+j+WordFrameMatrix.cost y z+
                WordAffineSystem.cost A b (matrix y z) y+l) =
                some ((B,u),p,c,t) := by
              simpa only [FrameSearch.run,FrameStart.run,FrameStart.pick,hx,hu,hz,
                WordFrameMatrix.execution,WordAffineSystem.execution,hs,
                Option.bind_eq_bind,Option.bind_some,Option.pure_def] using h
            simp only [Option.some.injEq,Prod.mk.injEq] at he
            obtain ⟨⟨hB,hy⟩,hp,hc,ht⟩ := he
            subst B u p c t
            refine ⟨_,?_,plus (plus (plus (replaceCost (i+j))
              (ReducedFrameMatrix.covers y z)) (ReducedAffineSystem.covers A b (matrix y z) y))
              (replaceCost l)⟩
            simp [run,hx,hu,hz,ReducedFrameMatrix.execution,ReducedAffineSystem.execution,hs]

end FlatnessBits.ReducedSearch
