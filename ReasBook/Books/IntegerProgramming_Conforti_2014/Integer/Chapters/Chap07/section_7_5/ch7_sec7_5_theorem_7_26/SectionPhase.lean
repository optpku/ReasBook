/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.SectionScan

/-! The preliminary optimization uses the same bounded solver on every
input that passed the length test. -/
namespace EllipsoidCut.Grid.Guard
open EncodingSize FixedQuery Homogeneous Truncate
open scoped Matrix
variable {n m : ℕ}

structure Phase where
  r : Parameters
  K : ℕ
  e : ℕ

def wrapper (n : ℕ) := 12*(n+4)+2*((n+1)+(n+1))*((n+1)*(n+1+25)+8)+4

def test (s : Phase) (L : ℕ) (p : Plan n) : Bool × ℕ :=
  let z := liftRows p
  let q := clip 0 (addRow (Slack.low n) 0 z.1)
  let a := Slack.solve s.r s.K s.e (L+1) q (Slack.high n)
  let w := wrapper n+z.2+a.2
  match a.1 with
  | .finite _ v =>
    let t := QueryBits.lt 0 v
    (t.1,w+t.2+2)
  | _ => (false,w+2)

def budget (n U W : ℕ) :=
  wrapper n+(2+U*(3*(n*U+U+6)))+W+QueryBits.bound (rational 0+W)+2

lemma test_ok (s : Phase) (L : ℕ) {U W : ℕ}
    {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    (hm : m ≤ U) (ha : ∀ i j, rational (A i j) ≤ U) (hb : ∀ i, rational (b i) ≤ U)
    (h : let z := Slack.solve s.r s.K s.e (L+1) (sectionPlan (table A b)) (Slack.high n)
         Axis.Correct (sectionBody A b) (Slack.high n) z.1 ∧ z.2 ≤ W) :
    ((test s L (table A b)).1 = true ↔ (rational_matrix_polyhedron A b).Nonempty) ∧
    (test s L (table A b)).2 ≤ budget n U W := by
  obtain ⟨ok,hc⟩ := h
  obtain ⟨x,v,e,hv⟩ := result (section_ne A b) ok
  rw [e] at ok
  have hl := lift_le hm ha hb
  have ht := (QueryBits.lt_cost_le 0 v).trans
    (QueryBits.bound_mono (Nat.add_le_add_left ((Nat.le_add_left _ _).trans (hv.trans hc)) _))
  unfold sectionPlan at hc e
  simp only [test,e,QueryBits.lt_iff,budget]
  exact ⟨positive_iff _ _ ok,by omega⟩

lemma high_size (n : ℕ) : rationalVector (Slack.high n) ≤ (n+1)*3 := by
  apply vec_le
  simp only [Slack.high,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ,Pi.zero_apply]
  exact ⟨by decide,fun _ => by decide⟩

lemma budget_rate {ι : Type*} {L d U : ι → ℕ} (hd : ∀ i, d i ≤ L i)
    (hu : Rate L U) (σ : Polynomial ℕ) :
    Rate L (fun i => budget (d i) (U i) (σ.eval (L i+1+(d i+1)*3))) := by
  have l : Rate L L := Rate.small fun _ => le_rfl
  have n : Rate L d := Rate.small hd
  have a := Rate.const L 1
  have b := Rate.const L 2
  have t := Rate.const L 3
  have f := Rate.const L 4
  have y := n.add a
  have w := ((l.add a).add (y.mul t)).eval σ
  have u := (Rate.const L 12).mul (n.add f)
  have z := (b.mul (y.add y)).mul ((y.mul (y.add (Rate.const L 25))).add (Rate.const L 8))
  have r := b.add (hu.mul (t.mul (((n.mul hu).add hu).add (Rate.const L 6))))
  exact (((((u.add z).add f).add r).add w).add (((Rate.const L (rational 0)).add w).bits)).add b

theorem phase {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i))}
    (hd : ∀ i, dim i ≤ len i) (p : ∀ i, Plan (dim i)) (hs : ∀ i, Slack.Scan (P i) (p i))
    {U : ι → ℕ} (hu : Rate len U) (hw : ∀ i, walk (U i) (U i) (p i) = true) :
    ∃ s : Phase, ∃ π : Polynomial ℕ, ∀ i, 0 < dim i →
      ((test s (len i) (p i)).1 = true ↔ (P i).Nonempty) ∧
      (test s (len i) (p i)).2 ≤ π.eval (len i) := by
  unfold Slack.Scan at hs
  choose m A b eq hp using hs
  let B := fun i => U i+U i+1
  have hB : Rate len B := (hu.add hu).add (Rate.const len 1)
  have w (i) : m i ≤ B i ∧ (∀ j l, rational (A i j l) ≤ B i) ∧ (∀ j, rational (b i j) ≤ B i) := by
    have hx := hw i
    rw [hp i] at hx
    obtain ⟨hm,h⟩ := read_bound hx
    exact ⟨hm.trans ((Nat.le_add_right _ _).trans (Nat.le_succ _)),h⟩
  let L := fun i => len i+1
  have dl (i) : dim i+1 ≤ L i := Nat.succ_le_succ (hd i)
  have hr : Rate L (fun i => B i+3) := by
    obtain ⟨ρ,hρ⟩ := hB.add (Rate.const len 3)
    exact ⟨ρ,fun i => (hρ i).trans (poly_mono ρ (Nat.le_succ _))⟩
  have width (i) := lift_width (w i).2.1 (w i).2.2
  let T := fun i => sectionBody (A i) (b i)
  let S := fun i => rational_matrix_polyhedron (homogenize (A i) (b i)) 0
  have hS : IsWellDescribedFamily L (fun i => dim i+1) S := by
    obtain ⟨ρ,hρ⟩ := hr
    refine (isWellDescribedFamily_iff _ _ _).mpr ⟨ρ,fun i =>
      ⟨dl i,_,homogenize (A i) (b i),0,rfl,fun j k => (width i j k).trans (hρ i),fun _ => ?_⟩⟩
    exact (show rational 0 ≤ 3 by decide).trans ((Nat.le_add_left _ _).trans (hρ i))
  have hT : IsWellDescribedFamily L (fun i => dim i+1) T := region_family hS (Rate.const L 0)
  let q := fun i => sectionPlan (p i)
  have hq (i) : Slack.Scan (T i) (q i) := by
    simp only [q,hp,section_eq]
    exact ⟨_,_,_,region_eq _ _ _,clip_eq _ _ _⟩
  obtain ⟨u,hu'⟩ := test_rate dl (Rate.const L 0) hr
  have cost (i) (x) : ((q i).run x).2 ≤ u.eval (L i+rationalVector x) := by
    simp only [q,hp,section_eq]
    exact (test_le (b:=0) ((Nat.succ_le_succ (w i).1).trans (by omega)) (width i)
      (fun _ => (show rational 0 ≤ 2 by decide).trans (Nat.le_add_left _ _)) _ _).trans (hu' i x)
  obtain ⟨r,K,e,σ,hσ⟩ := Slack.scanned hT (fun _ => bounded _ _) (fun _ => section_ne _ _) q hq u cost
  obtain ⟨π,hπ⟩ := budget_rate hd hB σ
  refine ⟨⟨r,K,e⟩,π,fun i hi => ?_⟩
  obtain ⟨ok,hc⟩ := hσ i (Nat.succ_pos _) (Slack.high _)
  simp only [q,hp] at ok hc
  rw [hp i,eq i]
  obtain ⟨h1,h2⟩ := test_ok ⟨r,K,e⟩ (len i) (w i).1 (w i).2.1 (w i).2.2
    ⟨ok,hc.trans (poly_mono σ (Nat.add_le_add_left (high_size _) _))⟩
  exact ⟨h1,h2.trans (hπ i)⟩

end EllipsoidCut.Grid.Guard
