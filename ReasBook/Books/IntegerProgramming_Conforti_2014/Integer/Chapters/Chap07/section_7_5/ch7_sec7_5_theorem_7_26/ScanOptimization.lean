/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.SlackCost

/-! The forward reduction for the sequential separators of §7.5.
Only the separation plan is passed to the converter, even when its row
coefficients differ from those witnessing well-describedness. -/
namespace EllipsoidCut.Grid.Slack
open EncodingSize FixedQuery
open Homogeneous
open scoped Matrix
variable {n m : ℕ}

lemma scanned {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i))}
    (h : IsWellDescribedFamily len dim P) (hb : ∀ i, Bornology.IsBounded (P i))
    (hne : ∀ i, (P i).Nonempty) (s : ∀ i, Plan (dim i))
    (hs : ∀ i, Scan (P i) (s i)) (π : Polynomial ℕ)
    (speed : ∀ i x, ((s i).run x).2 ≤ π.eval (len i+rationalVector x)) :
    ∃ r : Parameters, ∃ K e : ℕ, ∃ p : Polynomial ℕ, ∀ i, 0 < dim i → ∀ c : Vec (dim i),
      Axis.Correct (P i) c (solve r K e (len i) (s i) c).1 ∧
      (solve r K e (len i) (s i) c).2 ≤ p.eval (len i+rationalVector c) := by
  obtain ⟨_,hd⟩ := (isWellDescribedFamily_iff _ _ _).mp h
  have dl (i) := (hd i).1
  obtain ⟨ρ,hρ⟩ := small_query h hb hne s π speed
  unfold Scan at hs
  choose m A b eq hp using hs
  have w (i) : m i ≤ ρ.eval (len i) ∧
      (∀ j l, rational (A i j l) ≤ ρ.eval (len i)) ∧ (∀ j, rational (b i j) ≤ ρ.eval (len i)) := by
    obtain ⟨x,hx,hc⟩ := hρ i
    rw [eq i] at hx
    rw [hp i] at hc
    exact width _ _ hx hc
  let T := fun i => body (A i) (b i)
  have ht : IsWellDescribedFamily (fun i => len i+1) (fun i => dim i+1) T := by
    refine (isWellDescribedFamily_iff _ _ _).mpr ⟨ρ+3,fun i => ?_⟩
    have hl := poly_mono ρ (Nat.le_add_right (len i) 1)
    have he := lifted_bits (fun j l => ((w i).2.1 j l).trans hl)
      (fun j => ((w i).2.2 j).trans hl)
    refine ⟨Nat.succ_le_succ (dl i),m i+2,matrix (A i),right (b i),rfl,?_⟩
    rw [Polynomial.eval_add,Polynomial.eval_ofNat]
    exact he
  have ne (i) : (rational_matrix_polyhedron (A i) (b i)).Nonempty := (eq i) ▸ hne i
  have bound (i) : Bornology.IsBounded (T i) := bounded (ne i) ((eq i) ▸ hb i)
  let f := fun i => (convert (s i)).1
  have good (i) (q) : Separates (T i) q (oracle (.direct (f i)) q) := by
    simp only [f,hp,convert_eq]
    exact table_correct _ _ _
  obtain ⟨τ,hτ⟩ := scan_rate ρ dl
  have ht' (i) (q) : ((SeparationCode.direct (f i)).run q).2 ≤ τ.eval (len i+1+rationalVector q) := by
    simp only [f,hp]
    exact (run_le (w i).1 (w i).2.1 (w i).2.2 q).trans (hτ i q)
  obtain ⟨r,σ,hσ⟩ := coded_optimization ht (fun i => .direct (f i)) good τ ht'
  obtain ⟨a,ha⟩ := family_generators ht
  let K := a.eval 1
  let e := a.natDegree
  obtain ⟨p,hp'⟩ := price_rate (ι:=Σ i, Vec (dim i)) (L:=fun z => len z.1)
    (d:=fun z => dim z.1) (C:=fun z => rationalVector z.2) ρ σ K e (fun z => dl z.1)
  refine ⟨r,K,e,p,fun i hi c => ?_⟩
  obtain ⟨k,v,hv,hw,_⟩ := ha i (bound i)
  have hw' (j) := (hw j).trans (major_le a _)
  obtain ⟨x,hx⟩ := hσ i (Nat.succ_lt_succ hi) (bound i) (full (ne i))
    (costVector c (major K e (len i+1)))
  simp only [f,hp] at hx
  rw [hp i,eq i]
  obtain ⟨ok,hc⟩ := solve_ok (r:=r) (ne i) hv hw' ρ σ (w i).1 (w i).2.1 (w i).2.2 c x hx
  exact ⟨ok,hc.trans (hp' ⟨i,c⟩)⟩

theorem family_scan {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i))}
    (h : IsWellDescribedFamily len dim P) (s : ∀ i, LinearSeparationSolver (P i))
    (π : Polynomial ℕ) (speed : ∀ i x, ((s i).program.run x).2 ≤ π.eval (len i+rationalVector x)) :
    ∃ r : Parameters, ∃ K e : ℕ, ∃ p : Polynomial ℕ, ∀ i, 0 < dim i →
      Bornology.IsBounded (P i) → (P i).Nonempty → Scan (P i) (s i).program → ∀ c : Vec (dim i),
      Axis.Correct (P i) c (solve r K e (len i) (s i).program c).1 ∧
      (solve r K e (len i) (s i).program c).2 ≤ p.eval (len i+rationalVector c) := by
  let J := {i : ι // Bornology.IsBounded (P i) ∧ (P i).Nonempty ∧ Scan (P i) (s i).program}
  obtain ⟨a,ha⟩ := (isWellDescribedFamily_iff _ _ _).mp h
  have hj : IsWellDescribedFamily (fun j : J => len j.val) (fun j => dim j.val)
      (fun j => P j.val) := (isWellDescribedFamily_iff _ _ _).mpr ⟨a,fun j => ha j.val⟩
  obtain ⟨r,K,e,p,hp⟩ := scanned hj (fun j => j.property.1) (fun j => j.property.2.1)
    (fun j => (s j.val).program) (fun j => j.property.2.2) π (fun j => speed j.val)
  exact ⟨r,K,e,p,fun i hi hb hn hs => hp ⟨i,hb,hn,hs⟩ hi⟩

/-- The repository's original separator is exactly a sequential scan. -/
lemma original {L : ℕ} {P : Set (V n)} (w : WellDescribedPolyhedron P L) :
    Scan P (FixedQuery.separate w) := ⟨w.rows,w.matrix,w.rhs,w.eq_polyhedron,rfl⟩

end EllipsoidCut.Grid.Slack
