/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.LineAnswer

/-! Once a line has been obtained, solve on it with bisection and
lift the answer. No relative-interior hypothesis on the slice. -/
namespace EllipsoidCut.Grid.Eliminate
open EncodingSize FixedQuery Opaque
open scoped Matrix

lemma bounded_no_ray {P : Set (V 1)} (hb : Bornology.IsBounded P) {c x d : Vec 1}
    (hr : Axis.Correct P c (.ray x d)) : False := by
  have f : Continuous (fun y : V 1 => realVec c ⬝ᵥ y) := by
    simp only [dotProduct,Fin.sum_univ_one]
    fun_prop
  obtain ⟨B,hB⟩ := (hb.isCompact_closure.image f).bddAbove
  obtain ⟨m,hm⟩ := exists_nat_gt B
  obtain ⟨z,hz,he⟩ := hr.implies_optimizes m
  exact hm.not_ge ((show (m:ℝ) ≤ realVec c ⬝ᵥ z by exact_mod_cast he).trans
    (hB ⟨z,subset_closure hz,rfl⟩))

def onLine (K e L : ℕ) (p : Source 2) (h : Chart 1) (c : Vec 2) : Axis.Result 2 × ℕ :=
  let u := objective h c
  let z := LineQuery.run K e L (compile h p) u.1.1
  let w := u.2+z.2+3
  match z.1 with
  | .finite x _ =>
    let v := restore h c x
    (v.1,w+v.2)
  | _ => (.empty,w)

lemma line_size {K e L : ℕ} {p : Source 1} {c : Vec 1} {x : Vec 1} {v : ℚ}
    (h : (LineQuery.run K e L p c).1 = .finite x v) :
    rationalVector x ≤ (LineQuery.run K e L p c).2 := by
  simp only [LineQuery.run] at h ⊢
  exact (LineQuery.writes _ _ _ h).trans (Nat.le_add_left _ _)

lemma onLine_ok (K e L : ℕ) (p : Source 2) (h : Chart 1) (c : Vec 2)
    {P : Set (V 2)} (hv : h.Valid P) (hb : Bornology.IsBounded P) (σ : Polynomial ℕ)
    (ha : let g := (objective h c).1.1
          let z := LineQuery.run K e L (compile h p) g
          Axis.Correct (reduced h P) g z.1 ∧ z.2 ≤ σ.eval (L+rationalVector g)) :
    Axis.Correct P c (onLine K e L p h c).1 ∧
    (onLine K e L p h c).2 ≤ totalCost σ L 1 (size h) (rationalVector c) := by
  obtain ⟨ho,hc⟩ := ha
  have hu := row_le h (g:=c) (b:=0) (Nat.add_le_add_left (show rational 0 ≤ 2 by decide)
    (rationalVector c))
  have hg := (Nat.le_add_right _ _).trans ((written h c 0).trans hu)
  have hw := hc.trans (poly_mono σ (Nat.add_le_add_left hg _))
  simp only [onLine,totalCost]
  cases he : (LineQuery.run K e L (compile h p) (objective h c).1.1).1 with
  | empty =>
    rw [he] at ho
    exact ⟨(empty_ok hv).mp ho,(Nat.add_le_add_right (Nat.add_le_add hu hw) _).trans
      (Nat.le_add_right _ _)⟩
  | «ray» x d =>
    rw [he] at ho
    exact (bounded_no_ray (reduced_bounded h hb) ho).elim
  | finite x v =>
    rw [he] at ho
    have hx := (line_size he).trans hw
    have ht := (restore_le h c x).trans (back_mono 1 (size h) (rationalVector c) hx)
    have hz := Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hu hw) 3) ht
    dsimp only
    exact ⟨restore_ok hv c ho.1,hz⟩

theorem line_uniform {ι : Type*} {len : ι → ℕ} {P : ι → Set (V 2)}
    (h : IsWellDescribedFamily len (fun _ => 2) P) (s : ι → Chart 1)
    (hs : Rate len (fun i => size (s i))) (hv : ∀ i, (s i).Valid (P i))
    (p : ι → Source 2) (ok : ∀ i q, Separates (P i) q ((p i).ask q).1)
    (π : Polynomial ℕ) (speed : ∀ i q, ((p i).ask q).2 ≤ π.eval (len i+rationalVector q)) :
    ∃ K e : ℕ, ∃ σ : Polynomial ℕ, ∀ i, Bornology.IsBounded (P i) → ∀ c : Vec 2,
      Axis.Correct (P i) c (onLine K e (len i) (p i) (s i) c).1 ∧
      (onLine K e (len i) (p i) (s i) c).2 ≤ σ.eval (len i+rationalVector c) := by
  have ht := reduced_family (dim:=fun _ => 1) h s hs
  obtain ⟨_,hw⟩ := (isWellDescribedFamily_iff _ _ _).mp ht
  have hd (i) := (hw i).1
  obtain ⟨u,hu⟩ := compiled_rate (dim:=fun _ => 1) hd s hs p π speed
  obtain ⟨K,e,v,hv'⟩ := LineQuery.uniform ht (fun i => compile (s i) (p i))
    (fun i => compile_ok _ _ (ok i)) u hu
  let I := ι × Vec 2
  have hS : Rate (fun z : I => len z.1) (fun z => size (s z.1)) := by
    obtain ⟨g,hg⟩ := hs
    exact ⟨g,fun z => hg z.1⟩
  obtain ⟨σ,hσ⟩ := total_rate (C:=fun z : I => rationalVector z.2)
    (d:=fun _ => 1) (fun z => hd z.1) hS v
  refine ⟨K,e,σ,fun i hb c => ?_⟩
  obtain ⟨he,hc⟩ := onLine_ok K e _ _ _ c (hv i) hb v (hv' i _)
  exact ⟨he,hc.trans (hσ (i,c))⟩

end EllipsoidCut.Grid.Eliminate
