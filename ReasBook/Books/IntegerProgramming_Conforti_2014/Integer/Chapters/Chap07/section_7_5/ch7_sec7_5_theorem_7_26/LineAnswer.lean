/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.LineQuery

/-! Certification of the line solver with a costed callback, including
singleton and empty sets. The finite witness is paid for before returning. -/
namespace EllipsoidCut.Grid.LineQuery
open EncodingSize FixedQuery Axis
open Opaque (Source)
open scoped Matrix

lemma inside_iff {P : Set (V 1)} (s : Verified P) (x : Vec 1) :
    inside (s.program.ask x).1 = true ↔ realVec x ∈ P := by
  have h := s.execution x
  cases e : (s.program.ask x).1 <;> rw [e] at h
  case inside => exact iff_of_true rfl h
  case cut a b => exact iff_of_false (by simp [inside]) (fun hx => h.2.not_ge (h.1 _ hx))
  all_goals contradiction

def check (p : Source 1) (c : Vec 1) (D : ℕ) : Option ℚ → Axis.Result 1 × ℕ
  | none => (.empty,1)
  | some x =>
    let d := Axis.direction c
    let y := Axis.point d x
    let q := p.ask y
    let w := 3+put ((Cell.read d).mul (Cell.read x))+q.2
    if inside q.1 then
      let cost := w+rational x+(D+4)+rationalVector c+rationalVector y+3
      if x = radius D ∧ c 0 ≠ 0 then (.ray y (fun _ => d),cost+3)
      else
        let v := QueryBits.dot c y
        (.finite y v.1,cost+v.2+rational v.1)
    else (.empty,w)

lemma check_ok {P : Set (V 1)} (s : Verified P) (c : Vec 1) {x : ℚ} {D : ℕ}
    (h : Target P (Axis.direction c) D x) :
    Axis.Correct P c (check s.program c D (some x)).1 := by
  simp only [check,inside_iff,h.mem,if_true]
  split
  · rename_i ht
    refine ⟨h.mem,?_,h.recession ht.1⟩
    simpa [dotProduct,realVec] using (Axis.product c).2 ht.2
  · exact ⟨finite_opt h (by assumption),QueryBits.dot_eq _ _⟩

def one (p : Source 1) (c : Vec 1) (D : ℕ) :=
  let r := locate p (Axis.direction c) D
  let v := check p c D r.1
  (v.1,rationalVector c+3+r.2+v.2)

theorem one_ok {P : Set (V 1)} {m L : ℕ} {A : Matrix (Fin m) (Fin 1) ℚ} {b : Fin m → ℚ}
    (e : P = rational_matrix_polyhedron A b)
    (ha : ∀ i j, rational (A i j) ≤ L) (hb : ∀ i, rational (b i) ≤ L)
    (s : Verified P) (π : Polynomial ℕ) (B : ℕ)
    (speed : ∀ q, (s.program.ask q).2 ≤ π.eval (B+rationalVector q)) (c : Vec 1) :
    Axis.Correct P c (one s.program c (Axis.bits L)).1 := by
  by_cases he : P.Nonempty
  · obtain ⟨x,hx⟩ := target ha hb (e ▸ he) (oriented c)
    rw [← e] at hx
    obtain ⟨hr,_⟩ := locate_spec s.program (oriented c) (Axis.bits L)
      (fun q hq => (speed q).trans (poly_mono π (Nat.add_le_add_left hq B)))
    have hu := hr.trans (near hx s)
    simp only [one,hu]
    exact check_ok s c hx
  · have h0 := Set.not_nonempty_iff_eq_empty.mp he
    simp only [one]
    cases (locate s.program (Axis.direction c) (Axis.bits L)).1 with
    | none => exact h0
    | some x =>
      have hn : ¬ inside (s.program.ask (Axis.point (Axis.direction c) x)).1 = true :=
        fun ha => he ⟨_,(inside_iff s _).mp ha⟩
      simp only [check,if_neg hn]
      exact h0

lemma check_cost (p : Source 1) (c : Vec 1) (D : ℕ) {W U : ℕ} {r : Option ℚ}
    (hw : SizeQ W r) (hu : ∀ q, rationalVector q ≤ pointBits W → (p.ask q).2 ≤ U) :
    (check p c D r).2 ≤ Axis.checkCost D (rationalVector c) W U := by
  cases r with
  | none => simp only [check,Axis.checkCost]; omega
  | some x =>
    have hh := hw x rfl
    obtain ⟨hy,hc⟩ := point_size (oriented c) hh
    have ht := hu _ hy
    have ha := Nat.add_le_add_left hy (rationalVector c)
    have hd := (QueryBits.dot_cost_le c (Axis.point (Axis.direction c) x)).trans (QueryBits.bound_mono ha)
    have hs := (QueryBits.dot_size_le c (Axis.point (Axis.direction c) x)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 ha) 3)
    simp only [check,Axis.checkCost]
    split
    · split <;> dsimp only <;> omega
    · dsimp only; omega

lemma one_le {L : ℕ} (π : Polynomial ℕ) (p : Source 1)
    (speed : ∀ q, (p.ask q).2 ≤ π.eval (L+rationalVector q)) (c : Vec 1) (D : ℕ) :
    (one p c D).2 ≤ Axis.oneCost π L (rationalVector c) D := by
  have all (W : ℕ) (q : Vec 1) (hq : rationalVector q ≤ W) :=
    (speed q).trans (poly_mono π (Nat.add_le_add_left hq L))
  obtain ⟨_,hw,hl⟩ := locate_spec p (oriented c) D (all _)
  exact Nat.add_le_add (Nat.add_le_add_left hl _) (check_cost p c D hw (all _))

lemma writes (p : Source 1) (c : Vec 1) (D : ℕ) {x : Vec 1} {v : ℚ}
    (e : (one p c D).1 = .finite x v) : rationalVector x ≤ (one p c D).2 := by
  simp only [one] at e ⊢
  cases h : (locate p (Axis.direction c) D).1 <;> rw [h] at e
  · contradiction
  simp only [check] at e ⊢
  split at e <;> rename_i h₁
  · rw [if_pos h₁]
    split at e <;> rename_i h₂
    · contradiction
    rw [if_neg h₂]
    obtain ⟨rfl,rfl⟩ := Axis.Result.finite.inj e
    dsimp only
    omega
  · contradiction

def run (K e L : ℕ) (p : Source 1) (c : Vec 1) :=
  let B := major K e L
  let z := one p c (Axis.bits B)
  (z.1,L+(e+32)*(K+e+L+Axis.bits B+8)^2+z.2)

theorem uniform {ι : Type*} {len : ι → ℕ} {P : ι → Set (V 1)}
    (h : IsWellDescribedFamily len (fun _ => 1) P) (p : ι → Source 1)
    (ok : ∀ i q, Separates (P i) q ((p i).ask q).1)
    (π : Polynomial ℕ) (speed : ∀ i q, ((p i).ask q).2 ≤ π.eval (len i+rationalVector q)) :
    ∃ K e : ℕ, ∃ σ : Polynomial ℕ, ∀ i, ∀ c : Vec 1,
      Axis.Correct (P i) c (run K e (len i) (p i) c).1 ∧
      (run K e (len i) (p i) c).2 ≤ σ.eval (len i+rationalVector c) := by
  obtain ⟨a,ha⟩ := (isWellDescribedFamily_iff _ _ _).mp h
  let I := ι × Vec 1
  let S := fun z : I => len z.1 + rationalVector z.2
  have hl : Rate S (fun z => len z.1) := Rate.small fun _ => Nat.le_add_right _ _
  have hq : Rate S (fun z => rationalVector z.2) := Rate.small fun _ => Nat.le_add_left _ _
  obtain ⟨σ,hσ⟩ := low_rate π (a.eval 1) a.natDegree hl hq
  refine ⟨a.eval 1,a.natDegree,σ,fun i c => ?_⟩
  obtain ⟨_,m,A,b,e,hw,hv⟩ := ha i
  have hg := major_le a (len i)
  refine ⟨one_ok e (fun j k => (hw j k).trans hg) (fun j => (hv j).trans hg)
    ⟨p i,ok i⟩ π (len i) (speed i) c,?_⟩
  exact (Nat.add_le_add_left (one_le π _ (speed i) c
    (Axis.bits (major (a.eval 1) a.natDegree (len i)))) _).trans
      ((Nat.le_add_left _ _).trans (hσ (i,c)))

end EllipsoidCut.Grid.LineQuery
