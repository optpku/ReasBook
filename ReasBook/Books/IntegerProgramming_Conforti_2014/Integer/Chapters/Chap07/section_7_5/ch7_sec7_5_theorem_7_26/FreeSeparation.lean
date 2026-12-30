/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.FreeCost

/-! The chart is recovered by the procedure, then the homogeneous polar
is optimized in that chart. The cost includes reading the chosen direction
and lifting and writing the final separating inequality. -/
namespace EllipsoidCut.Grid.FreeAxis
open EncodingSize FixedQuery Homogeneous Support Eliminate
open scoped Matrix
variable {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i))} {n : ℕ}

def solve (r : Parameters) (L : ℕ) (p : Solver n) (q : Vec n) : Action n × ℕ :=
  let z := scan p (List.finRange n)
  let w := 3*(n+1)+z.2+L+2+rationalVector (lift q)
  match z.1 with
  | none => (.inside,w)
  | some a =>
    let t := Eliminate.run r (L+1) (boxed p) (chart a) (lift q)
    let b := w+t.2+3
    match t.1 with
    | some (.finite x v) =>
      let y := extract x v
      (y.1,b+y.2)
    | _ => (.inside,b)

def cost (σ ρ : Polynomial ℕ) (n L Q : ℕ) :=
  let U := rational 1+Q
  let W := ρ.eval (L+1+U)
  3*(n+1)+σ.eval L+L+2+U+W+3+extractCost W

lemma solve_ok {P : Set (V n)} {m : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    (e : P = rational_matrix_polyhedron A b) (r : Parameters) (L : ℕ)
    (p : Solver n) (q : Vec n) (a : Found n) (σ ρ : Polynomial ℕ)
    (he : (scan p (List.finRange n)).1 = some a)
    (hu : (scan p (List.finRange n)).2 ≤ σ.eval L)
    (hv : let t := Eliminate.run r (L+1) (boxed p) (chart a) (lift q)
          t.2 ≤ ρ.eval (L+1+rationalVector (lift q)) ∧
          ∃ y, t.1 = some y ∧ Axis.Correct (polar P) (lift q) y) :
    Separates P q (solve r L p q).1 ∧
    (solve r L p q).2 ≤ cost σ ρ n L (rationalVector q) := by
  obtain ⟨hc,y,hy,ho⟩ := hv
  obtain ⟨x,v,rfl,hw⟩ := written_run _ _ _ _ _ hy
  have ht := extract_le (hw.trans hc)
  have hz : Separates P q (extract x v).1 := by
    rw [ho.2]
    exact extract_ok e ho.1
  simp only [solve,he,hy]
  refine ⟨hz,?_⟩
  have hg := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left hu (3*(n+1))) L) 2
  have hp := Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add_right hg (rationalVector (lift q))) hc) 3) ht
  rw [lift_bits] at hp ⊢
  exact hp

lemma cost_rate {Q : ι → ℕ} (hd : ∀ i, dim i ≤ len i) (σ ρ : Polynomial ℕ) :
    Rate (fun i => len i+Q i) (fun i => cost σ ρ (dim i) (len i) (Q i)) := by
  let S := fun i => len i+Q i
  have a := Rate.const S 1
  have b := Rate.const S 2
  have t := Rate.const S 3
  have l : Rate S len := Rate.small fun _ => Nat.le_add_right _ _
  have n : Rate S dim := Rate.small fun i => (hd i).trans (Nat.le_add_right _ _)
  have q : Rate S Q := Rate.small fun _ => Nat.le_add_left _ _
  have u := (Rate.const S (rational 1)).add q
  have w := ((l.add a).add u).eval ρ
  have z := ((((t.mul (n.add a)).add (l.eval σ)).add l).add b).add u
  exact ((z.add w).add t).add (extract_rate w)

end EllipsoidCut.Grid.FreeAxis
