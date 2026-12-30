/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.ObjectiveWrites

/-! Fix the running-time polynomial of the input callback. Uniformize
over all eligible callbacks, not just the members of one chosen family
of programs. This also handles families mixing zero and positive dimensions. -/
namespace EllipsoidCut.Grid.Objective
open EncodingSize FixedQuery Opaque
variable {n : ℕ} {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i))}

def SepBound (L : ℕ) (T : Set (V n)) (π : Polynomial ℕ) (p : Source n) :=
  ∀ q, Separates T q (p.ask q).1 ∧ (p.ask q).2 ≤ π.eval (L+rationalVector q)

def OptBound (L : ℕ) (T : Set (V n)) (π : Polynomial ℕ) (p : Support.Solver n) :=
  ∀ q, Support.Valid T q (p.ask q).1 ∧ p.cost q ≤ π.eval (L+rationalVector q)

theorem uniform_forward (h : IsWellDescribedFamily len dim P) (π : Polynomial ℕ) :
    ∃ a b : Phase, ∃ ρ : Polynomial ℕ, ∀ i (p : Source (dim i)), SepBound (len i) (P i) π p →
      (∀ c, Axis.Correct (P i) c (optimize a b (len i) p c).1 ∧
        (optimize a b (len i) p c).2 ≤ ρ.eval (len i+rationalVector c)) ∧
      OptBound (len i) (P i) (2*ρ+2) (asOptimizer a b (len i) p) := by
  let J := {z : Σ i, Source (dim i) // SepBound (len z.1) (P z.1) π z.2}
  obtain ⟨w,hw⟩ := (isWellDescribedFamily_iff _ _ _).mp h
  have ht : IsWellDescribedFamily (fun j : J => len j.val.1) (fun j => dim j.val.1)
      (fun j => P j.val.1) := (isWellDescribedFamily_iff _ _ _).mpr ⟨w,fun j => hw j.val.1⟩
  obtain ⟨a,b,ρ,hρ⟩ := forward ht (fun j => j.val.2) (fun j q => (j.property q).1)
    π (fun j q => (j.property q).2)
  refine ⟨a,b,ρ,fun i p hp => ?_⟩
  have hz := hρ ⟨⟨i,p⟩,hp⟩
  refine ⟨hz,fun c => ⟨Support.of_axis (hz c).1,?_⟩⟩
  rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat]
  exact (optimizer_cost _ _ _ _ _).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hz c).2) _)

def zeroSource (p : Support.Solver 0) : Source 0 where
  ask _ :=
    let z := p.ask 0
    (if z.1.isEmpty then .cut 0 (-1) else .inside,z.2+z.1.size+6)
  writes := by
    intro q a b h
    simp only at h ⊢
    split at h
    · cases h
      have hz : rationalVector (0:Vec 0)+rational (-1) ≤ 6 := by
        rw [rationalVector_eq_sum]; simp
      exact hz.trans (Nat.le_add_left _ _)
    · contradiction

lemma zero_reverse {L : ℕ} {T : Set (V 0)} {π : Polynomial ℕ} {p : Support.Solver 0}
    (hp : OptBound L T π p) (q : Vec 0) :
    Separates T q ((zeroSource p).ask q).1 ∧
    ((zeroSource p).ask q).2 ≤ π.eval (L+rationalVector q)+6 := by
  have eq : q = 0 := Subsingleton.elim _ _
  subst q
  refine ⟨?_,Nat.add_le_add_right (hp 0).2 6⟩
  simp only [zeroSource,Support.empty_iff p (fun q => (hp q).1)]
  split
  · rename_i h
    simp [Separates,h,realVec,dotProduct]
  · rename_i h
    obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr h
    exact (show realVec 0 ∈ T by rwa [show realVec (n:=0) 0 = x from Subsingleton.elim _ _])

structure Reverse where
  r : Parameters
  k : ℕ
  e : ℕ
  K : ℕ
  d : ℕ

def branch (a : Reverse) (L : ℕ) : {n : ℕ} → Support.Solver n → Source n
  | 0,p => zeroSource p
  | _+1,p => positive a.r a.k a.e a.K a.d L p

def asSeparator (a : Reverse) (L : ℕ) (p : Support.Solver n) : Source n where
  ask q :=
    let z := (branch a L p).ask q
    (z.1,n+3+z.2)
  writes q _ _ e := ((branch a L p).writes q e).trans (Nat.le_add_left _ _)

def relabel {m : ℕ} (T : Set (V m)) (e : m = n) : Set (V n) := e ▸ T

structure PositiveInput (len dim : ι → ℕ) (P : ∀ i, Set (V (dim i))) (π : Polynomial ℕ) where
  i : ι
  d : ℕ
  eq : dim i = d+1
  p : Support.Solver (d+1)
  valid : OptBound (len i) (relabel (P i) eq) π p

lemma positive_data (h : IsWellDescribedFamily len dim P) (π : Polynomial ℕ) :
    IsWellDescribedFamily (fun j : PositiveInput len dim P π => len j.i) (fun j => j.d+1)
      (fun j => relabel (P j.i) j.eq) := by
  obtain ⟨a,ha⟩ := (isWellDescribedFamily_iff _ _ _).mp h
  refine (isWellDescribedFamily_iff _ _ _).mpr ⟨a,fun j => ?_⟩
  have aux (i : ι) (m : ℕ) (e : dim i = m) :
      m ≤ len i ∧ ∃ k : ℕ, ∃ A : Matrix (Fin k) (Fin m) ℚ, ∃ b : Fin k → ℚ,
      relabel (P i) e = rational_matrix_polyhedron A b ∧
      (∀ r l, rational (A r l) ≤ a.eval (len i)) ∧ (∀ r, rational (b r) ≤ a.eval (len i)) := by
    subst m; exact ha i
  exact aux j.i _ j.eq

end EllipsoidCut.Grid.Objective
