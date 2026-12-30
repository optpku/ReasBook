/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.AxisAnswer

/-! A single polynomial for all low-dimensional inputs, including
inconsistent systems, points, rays and the whole line. -/
namespace EllipsoidCut.Grid.Axis
open EncodingSize FixedQuery
open scoped Matrix


lemma one_rate {ι : Type*} {S L Q D : ι → ℕ} (π : Polynomial ℕ)
    (hl : Rate S L) (hq : Rate S Q) (hd : Rate S D) :
    Rate S (fun i => oneCost π (L i) (Q i) (D i)) := by
  have c1 := Rate.const S 1
  have c2 := Rate.const S 2
  have c3 := Rate.const S 3
  have c4 := Rate.const S 4
  have t := (hd.add c2).add ((c2.mul hd).add c1)
  have w := ((hd.add c1).add (c2.mul (t.add c1))).add c1
  have y := (c2.mul (c3.add w)).add c3
  have u := (hl.add y).eval π
  have z := (c2.mul (u.add c3)).add c3
  have test := ((((y.cap.add y).add u).add c2).add z.cap).add (((Rate.const S (rational 0)).add z).bits)
  have mid := (c2.mul ((((c4.mul (w.add w)).add (Rate.const S 15)).add
    (Rate.const S (rational 2))).add c2)).add c3
  have step := ((t.add c2).add (mid.cap.add mid)).add test
  obtain ⟨post,result⟩ := c3.post w hd
  have locate := (((c1.add w).add (t.mul step))).add post
  have point := (c2.mul (c3.add result)).add c3
  have check := (((((((c3.add (point.cap.add point)).add ((hl.add point).eval π)).add
    result).add (hd.add c4)).add hq).add point).add c3).add c3
  have v := hq.add point
  exact ((hq.add c3).add locate).add ((check.add v.bits).add ((c2.mul v).add c3))

def zero (p : Plan 0) : Result 0 × ℕ :=
  let z := p.run 0
  (if inside z.1.1 then .finite 0 0 else .empty,z.2+4)

lemma zero_ok {P : Set (V 0)} (s : LinearSeparationSolver P) (c : Vec 0) :
    Correct P c (zero s.program).1 := by
  simp only [zero]
  split
  · rename_i h
    exact ⟨⟨(inside_iff s _).mp h,fun z _ => by simp [dotProduct]⟩,by simp [dotProduct]⟩
  · rename_i h
    exact Set.eq_empty_of_forall_notMem fun x hx =>
      h ((inside_iff s _).mpr ((show x = realVec 0 by ext i; exact Fin.elim0 i) ▸ hx))

def low (K e L : ℕ) : {n : ℕ} → Plan n → Vec n → Result n × ℕ
  | 0,p,_ => zero p
  | 1,p,c =>
    let B := major K e L
    let z := one p c (bits B)
    (z.1,L+(e+32)*(K+e+L+bits B+8)^2+z.2)
  | _+2,_,_ => (.empty,1)

def lowCost (π : Polynomial ℕ) (K e L Q : ℕ) :=
  let D := bits (major K e L)
  π.eval L+4+(L+(e+32)*(K+e+L+D+8)^2+oneCost π L Q D)

lemma low_rate {ι : Type*} {S L Q : ι → ℕ} (π : Polynomial ℕ) (K e : ℕ)
    (hl : Rate S L) (hq : Rate S Q) : Rate S (fun i => lowCost π K e (L i) (Q i)) := by
  have b := Rate.const S 2
  have c := Rate.const S 3
  have a := hl.maj K e
  have D := (b.mul ((a.add ((b.mul (a.add c)).add c)).add b)).add c
  have setup := hl.add ((Rate.const S (e+32)).mul (((((Rate.const S (K+e)).add hl).add D).add
    (Rate.const S 8)).pow 2))
  exact ((hl.eval π).add (Rate.const S 4)).add (setup.add (one_rate π hl hq D))

theorem low_spec {n m K e L : ℕ} {P : Set (V n)} (hn : n ≤ 1)
    {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    (h : P = rational_matrix_polyhedron A b)
    (ha : ∀ i j, rational (A i j) ≤ major K e L) (hb : ∀ i, rational (b i) ≤ major K e L)
    (s : LinearSeparationSolver P) (π : Polynomial ℕ)
    (speed : ∀ q, (s.program.run q).2 ≤ π.eval (L+rationalVector q)) (c : Vec n) :
    Correct P c (low K e L s.program c).1 ∧
    (low K e L s.program c).2 ≤ lowCost π K e L (rationalVector c) := by
  rcases (show n = 0 ∨ n = 1 by omega) with rfl|rfl
  · have hs := speed 0
    rw [show rationalVector (0:Vec 0) = 0 by simp [rationalVector_eq_sum],add_zero] at hs
    exact ⟨zero_ok s c,(Nat.add_le_add_right hs 4).trans (Nat.le_add_right _ _)⟩
  · exact ⟨one_ok h ha hb s c,(Nat.add_le_add_left (one_le π _ speed c (bits (major K e L))) _).trans
      (Nat.le_add_left _ _)⟩

theorem low_uniform {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i))}
    (h : IsWellDescribedFamily len dim P) (s : ∀ i, LinearSeparationSolver (P i))
    (π : Polynomial ℕ) (speed : ∀ i q, ((s i).program.run q).2 ≤ π.eval (len i+rationalVector q)) :
    ∃ K e : ℕ, ∃ p : Polynomial ℕ, ∀ i, dim i ≤ 1 → ∀ c : Vec (dim i),
      Correct (P i) c (low K e (len i) (s i).program c).1 ∧
      (low K e (len i) (s i).program c).2 ≤ p.eval (len i+rationalVector c) := by
  obtain ⟨a,ha⟩ := (isWellDescribedFamily_iff _ _ _).mp h
  let I := Σ i, Vec (dim i)
  let S := fun z : I => len z.1 + rationalVector z.2
  have hl : Rate S (fun z => len z.1) := Rate.small fun _ => Nat.le_add_right _ _
  have hq : Rate S (fun z => rationalVector z.2) := Rate.small fun _ => Nat.le_add_left _ _
  obtain ⟨p,hp⟩ := low_rate π (a.eval 1) a.natDegree hl hq
  refine ⟨a.eval 1,a.natDegree,p,fun i hn c => ?_⟩
  obtain ⟨_,m,A,b,e,hw,hv⟩ := ha i
  have hg := major_le a (len i)
  obtain ⟨ok,hc⟩ := low_spec hn e (fun j k => (hw j k).trans hg) (fun j => (hv j).trans hg)
    (s i) π (speed i) c
  exact ⟨ok,hc.trans (hp ⟨i,c⟩)⟩

end EllipsoidCut.Grid.Axis
