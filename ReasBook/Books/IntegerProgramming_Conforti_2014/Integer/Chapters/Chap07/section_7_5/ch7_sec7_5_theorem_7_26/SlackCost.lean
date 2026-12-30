/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.SlackPenalty

/-! Charge the rewrite, the power-of-two objective, the lifted optimization
and the return of the original coordinates. -/
namespace EllipsoidCut.Grid.Slack
open EncodingSize FixedQuery
open Homogeneous
open scoped Matrix
variable {n m : ℕ}


def initialCost (K e L C H : ℕ) :=
  let w := K+e+L+C+H+exponent C H+8
  L+(e+32)*w^2+C+exponent C H+4

def solve (r : Parameters) (K e L : ℕ) (p : Plan n) (c : Vec n) : Axis.Result n × ℕ :=
  let H := major K e (L+1)
  let s := convert p
  let v := convertPlan r (L+1) (.direct s.1) (costVector c H)
  let w := initialCost K e L (rationalVector c) H+s.2+v.2
  match v.1 with
  | none => (.empty,w+1)
  | some (x,z) => (.finite (tail x) z,w+1+rationalVector (tail x)+rational z)

lemma cost_length (c : Vec n) (H : ℕ) :
    rationalVector (costVector c H) ≤ exponent (rationalVector c) H+3+rationalVector c := by
  rw [split_bits]
  have h := (Cell.nat_safe (m:=2^exponent (rationalVector c) H)
    (s:=exponent (rationalVector c) H+3) (by rw [Nat.size_pow])).1
  simp only [costVector,Fin.cons_zero,Cell.neg_size]
  rw [show tail (Fin.cons (-(2^exponent (rationalVector c) H)) c : Vec (n+1)) = c by
    ext; simp [tail]]
  simpa [Cell.natural,Cell.read] using Nat.add_le_add_right h (rationalVector c)

lemma erase_slack (c : Vec n) {H : ℕ} {x : Vec (n+1)} (hx : x 0 = 0) :
    costVector c H ⬝ᵥ x = c ⬝ᵥ tail x := by
  simp [costVector,dotProduct,tail,Fin.sum_univ_succ,hx]

def price (ρ σ : Polynomial ℕ) (K e n L C : ℕ) :=
  let H := major K e (L+1)
  let U := ρ.eval L
  let w := σ.eval (L+1+(exponent C H+3+C))
  initialCost K e L C H+buildCost n (n*U+U)+w+1+w

lemma solve_ok {k K e L : ℕ} {r : Parameters}
    {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    (hne : (rational_matrix_polyhedron A b).Nonempty)
    {v : Fin k → Vec (n+1)} (eq : body A b = convexHull ℝ (Set.range fun j => realVec (v j)))
    (hw : ∀ j, rationalVector (v j) ≤ major K e (L+1))
    (ρ σ : Polynomial ℕ) (hm : m ≤ ρ.eval L) (ha : ∀ i j, rational (A i j) ≤ ρ.eval L)
    (hb : ∀ i, rational (b i) ≤ ρ.eval L)
    (c : Vec n) (x : Vec (n+1))
    (hopt : let a := costVector c (major K e (L+1))
            let z := convertPlan r (L+1) (.direct (convert (table A b)).1) a
            z.1 = some (x,a ⬝ᵥ x) ∧ Optimizes (body A b) a (.vertex x) ∧
              z.2 ≤ σ.eval (L+1+rationalVector a)) :
    Axis.Correct (rational_matrix_polyhedron A b) c (solve r K e L (table A b) c).1 ∧
    (solve r K e L (table A b) c).2 ≤ price ρ σ K e n L (rationalVector c) := by
  obtain ⟨he,ho,hc⟩ := hopt
  obtain ⟨hz,hx⟩ := penalty hne eq hw c ho
  have hl := hc.trans (poly_mono σ (Nat.add_le_add_left (cost_length c _) _))
  have hout := (Nat.add_le_add_right (tail_bits x) _).trans ((conversion_size he).trans hl)
  have hs := convert_le hm ha hb
  simp only [solve,he,price]
  exact ⟨⟨hx,erase_slack c hz⟩,by omega⟩

lemma price_rate {ι : Type*} {L d C : ι → ℕ} (ρ σ : Polynomial ℕ) (K e : ℕ)
    (hd : ∀ i, d i ≤ L i) :
    Rate (fun i => L i+C i) (fun i => price ρ σ K e (d i) (L i) (C i)) := by
  let S := fun i => L i+C i
  have hn : Rate S d := Rate.small fun i => (hd i).trans (Nat.le_add_right _ _)
  have hl : Rate S L := Rate.small fun _ => Nat.le_add_right _ _
  have hc : Rate S C := Rate.small fun _ => Nat.le_add_left _ _
  have a := Rate.const S 1
  have b := Rate.const S 2
  have t := Rate.const S 3
  have f := Rate.const S 4
  have hh := (hl.add a).maj K e
  have u := hl.eval ρ
  have h := (hh.add ((b.mul (hc.add hh)).add t)).add b
  have w := ((hl.add a).add ((h.add t).add hc)).eval σ
  have z := ((((((Rate.const S (K+e)).add hl).add hc).add hh).add h).add (Rate.const S 8))
  have init := (((hl.add ((Rate.const S (e+32)).mul (z.pow 2))).add hc).add h).add f
  have x := (hn.mul u).add u
  have build := (b.add (x.mul (t.mul ((x.add x).add (Rate.const S 5))))).add
    ((Rate.const S 12).mul (hn.add f))
  exact (((init.add build).add w).add a).add w

lemma scan_rate {ι : Type*} {L d : ι → ℕ} (ρ : Polynomial ℕ) (hd : ∀ i, d i ≤ L i) :
    ∃ σ : Polynomial ℕ, ∀ i (q : Vec (d i+1)), runCost (d i) (ρ.eval (L i)) (rationalVector q) ≤
      σ.eval (L i+1+rationalVector q) := by
  let I := Σ i, Vec (d i+1)
  let S := fun z : I => L z.1+1+rationalVector z.2
  have hn : Rate S (fun z => d z.1+1) := Rate.small fun z =>
    (Nat.add_le_add_right (hd z.1) 1).trans (Nat.le_add_right _ _)
  have hl : Rate S (fun z => L z.1) := Rate.small fun z =>
    (Nat.le_succ _).trans (Nat.le_add_right _ _)
  have hq : Rate S (fun z => rationalVector z.2) := Rate.small fun _ => Nat.le_add_left _ _
  have a := Rate.const S 1
  have b := Rate.const S 2
  have t := Rate.const S 3
  have u := hl.eval ρ
  have w := u.add t
  have h := (hq.add (hn.mul w)).add w
  have row := ((h.bits.add (h.add ((b.mul h).add t)).bits).add a).add (a.add h)
  obtain ⟨σ,hσ⟩ := ((u.add b).mul row).add a
  exact ⟨σ,fun i q => hσ ⟨i,q⟩⟩

end EllipsoidCut.Grid.Slack
