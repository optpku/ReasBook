/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.RecessionOptimization

/-! Bound the input read even on empty instances. On the binary representation
of a natural number, pop at most U low bits and check the end delimiter.
Dividing by two here advances the cursor by one binary digit. -/
namespace EllipsoidCut.Grid.Guard
open EncodingSize FixedQuery Homogeneous Truncate
open scoped Matrix
variable {n m : ℕ}

def fits : ℕ → ℕ → Bool
  | 0,x => decide (x = 0)
  | k+1,x => fits k (x/2)

lemma fits_iff (U x : ℕ) : fits U x = true ↔ x.size ≤ U := by
  rw [Nat.size_le]
  induction U generalizing x with
  | zero => simp [fits]
  | succ k ih => rw [fits,ih,pow_succ]; omega

def short (U : ℕ) (q : ℚ) := fits U q.num.natAbs && fits U q.den

lemma short_of {U : ℕ} {q : ℚ} (h : rational q ≤ U) : short U q = true := by
  rw [rational_eq] at h
  rw [short,Bool.and_eq_true,fits_iff,fits_iff]
  omega

lemma of_short {U : ℕ} {q : ℚ} (h : short U q = true) : rational q ≤ U+U+1 := by
  rw [rational_eq]
  rw [short,Bool.and_eq_true,fits_iff,fits_iff] at h
  omega

/-- Only the no-branches can encode further rows. The last tag is checked
before reading any of the next row's payload. -/
def walk (U : ℕ) : ℕ → Plan n → Bool
  | _, .emit _ => true
  | 0, .test .. => false
  | k+1, .test a b _ p =>
    short U b && (List.finRange n).all (fun j => short U (a j)) && walk U k p

lemma walk_iff (U k : ℕ) (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (l : List (Fin m)) :
    walk U k (rows A b l) = true ↔ l.length ≤ k ∧
      ∀ i ∈ l, short U (b i) = true ∧ ∀ j, short U (A i j) = true := by
  induction l generalizing k with
  | nil => simp [rows,walk]
  | cons i l ih =>
    cases k with
    | zero => simp [rows,walk]
    | succ k =>
      simp only [rows,walk,Bool.and_eq_true,List.all_eq_true,List.mem_finRange,
        forall_const,ih,List.length_cons,Nat.succ_le_succ_iff,List.forall_mem_cons]
      tauto

lemma allow {U : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    (hm : m ≤ U) (ha : ∀ i j, rational (A i j) ≤ U) (hb : ∀ i, rational (b i) ≤ U) :
    walk U U (table A b) = true := by
  rw [table,walk_iff,List.length_finRange]
  exact ⟨hm,fun i _ => ⟨short_of (hb i),fun j => short_of (ha i j)⟩⟩

lemma read_bound {U : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    (h : walk U U (table A b) = true) :
    m ≤ U ∧ (∀ i j, rational (A i j) ≤ U+U+1) ∧ ∀ i, rational (b i) ≤ U+U+1 := by
  rw [table,walk_iff,List.length_finRange] at h
  exact ⟨h.1,fun i j => of_short ((h.2 i (by simp)).2 j),
    fun i => of_short (h.2 i (by simp)).1⟩

/-- Padded scan, including the tag, sign, two binary digit traversals
and end markers for each of the n+1 entries. -/
def readCost (n U : ℕ) := 2+U*(2+(n+1)*(2*(U+1)+4))

lemma enough {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i))}
    (h : IsWellDescribedFamily len dim P) (p : ∀ i, Plan (dim i))
    (π : Polynomial ℕ) (speed : ∀ i x, ((p i).run x).2 ≤ π.eval (len i+rationalVector x)) :
    ∃ K e : ℕ, ∀ i, (P i).Nonempty → Slack.Scan (P i) (p i) →
      let U := major K e (len i)
      walk U U (p i) = true := by
  let J := {i : ι // (P i).Nonempty}
  obtain ⟨a,ha⟩ := (isWellDescribedFamily_iff _ _ _).mp h
  have hj : IsWellDescribedFamily (fun j : J => len j.val) (fun j => dim j.val)
      (fun j => P j.val) := (isWellDescribedFamily_iff _ _ _).mpr ⟨a,fun j => ha j.val⟩
  obtain ⟨K,e,hr⟩ := family_radius hj
  have hl : Rate (fun j : J => len j.val) (fun j => len j.val) := Rate.small fun _ => le_rfl
  obtain ⟨ρ,hρ⟩ := Slack.small_query (region_family hj (hl.maj K e)) (fun _ => bounded _ _)
    (fun j => (hr j).nonempty j.property) (fun j => p j.val) π (fun j => speed j.val)
  refine ⟨ρ.eval 1,ρ.natDegree,fun i hn hs => ?_⟩
  obtain ⟨x,hx,hc⟩ := hρ ⟨i,hn⟩
  have hq : realVec x ∈ P i := hx.1
  have hu : ((p i).run x).2 ≤ major (ρ.eval 1) ρ.natDegree (len i) := hc.trans (major_le ρ _)
  obtain ⟨m,A,b,eq,hp⟩ := hs
  rw [hp] at hu ⊢
  obtain ⟨hm,ha,hb⟩ := Slack.width A b (eq ▸ hq) hu
  exact allow hm ha hb

end EllipsoidCut.Grid.Guard
