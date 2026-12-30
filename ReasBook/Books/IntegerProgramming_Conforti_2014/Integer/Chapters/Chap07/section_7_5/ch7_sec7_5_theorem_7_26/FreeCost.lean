/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.FreePolar

/-! Account for the actual coordinate scan, chart, restricted support
queries, and final cut extracted from the optimized polar point. -/
namespace EllipsoidCut.Grid.FreeAxis
open EncodingSize FixedQuery Homogeneous Support Eliminate
open scoped Matrix
variable {n : ℕ}

lemma scan_le (p : Solver n) {U : ℕ} (ha : ∀ i, p.cost (Reduce.axis i) ≤ U)
    (l : List (Fin n)) :
    (scan p l).2 ≤ l.length*(8*(n+1)+U+U+3)+1 ∧
    ∀ w, (scan p l).1 = some w → size (chart w) ≤ (scan p l).2 := by
  induction l with
  | nil => simp [scan]
  | cons i l ih =>
    have h := ha i
    simp only [Solver.cost] at h
    simp only [scan,List.length_cons]
    rw [Nat.succ_mul l.length]
    cases e : (p.ask (Reduce.axis i)).1 <;> rw [e] at h <;>
      simp only [Reply.size] at h ⊢
    case improve d =>
      have hz : rationalVector (Replay.rayRow d) = 2+rationalVector d := by
        rw [split_bits,show tail (Replay.rayRow d) = d by ext; simp [Replay.rayRow,tail]]
        simp only [Replay.rayRow,Fin.cons_zero,show rational 0 = 2 by decide]
      refine ⟨by omega,fun w hw => ?_⟩
      cases hw
      simp only [size,chart,hz,show rational 0 = 2 by decide]
      omega
    all_goals
      exact ⟨by have := ih.1; omega,fun w hw => (ih.2 w hw).trans (Nat.le_add_left _ _)⟩

lemma scan_uniform {ι : Type*} {len dim : ι → ℕ} (hd : ∀ i, dim i ≤ len i)
    (p : ∀ i, Solver (dim i)) (π : Polynomial ℕ)
    (speed : ∀ i q, (p i).cost q ≤ π.eval (len i+rationalVector q)) :
    ∃ σ : Polynomial ℕ, ∀ i,
      let z := scan (p i) (List.finRange (dim i))
      z.2 ≤ σ.eval (len i) ∧ ∀ w, z.1 = some w → size (chart w) ≤ z.2 := by
  have l : Rate len len := Rate.small fun _ => le_rfl
  have d : Rate len dim := Rate.small hd
  have t := Rate.const len 3
  have a := Rate.const len 1
  have b := (l.add (d.mul t)).eval π
  have z := ((((Rate.const len 8).mul (d.add a)).add b).add b).add t
  obtain ⟨σ,hσ⟩ := (d.mul z).add a
  refine ⟨σ,fun i => ?_⟩
  have hw (j : Fin (dim i)) := (speed i (Reduce.axis j)).trans
    (poly_mono π (Nat.add_le_add_left (vec_le (Reduce.axis_small j)) _))
  obtain ⟨hc,hy⟩ := scan_le (p i) hw (List.finRange (dim i))
  rw [List.length_finRange] at hc
  exact ⟨hc.trans (hσ i),hy⟩

def boxed (p : Solver n) : Opaque.Source (n+1) where
  ask := (callback p).run
  writes := by
    intro q a b he
    simp only [callback,Opaque.wrap,Opaque.call] at he ⊢
    split at he <;> rename_i h
    · rw [if_pos h]
      exact ((DualLevel.reader p).writes q he).trans (Nat.le_add_left _ _)
    · rw [if_neg h]
      exact (Opaque.answer_length _ _ he).trans (Nat.le_add_left _ _)

lemma written_run (r : Parameters) (L : ℕ) (p : Opaque.Source (n+1)) (s : Chart n)
    (c : Vec (n+1)) {y : Axis.Result (n+1)}
    (he : (Eliminate.run r L p s c).1 = some y) :
    ∃ x v, y = .finite x v ∧ rationalVector x+rational v ≤ (Eliminate.run r L p s c).2 := by
  simp only [Eliminate.run] at he ⊢
  split at he <;> rename_i h
  · contradiction
  cases he
  refine ⟨_,_,rfl,?_⟩
  simp only [Eliminate.restore]
  omega

lemma extract_rate {ι : Type*} {len W : ι → ℕ} (hw : Rate len W) :
    Rate len (fun i => extractCost (W i)) := by
  have b := Rate.const len 2
  have c := Rate.const len (rational 1)
  have w := ((Rate.const len 4).mul ((c.add hw).add b)).add (Rate.const len 15)
  exact ((((c.add hw).bits).add b).add hw).add (w.cap.add w)

end EllipsoidCut.Grid.FreeAxis
