/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_3.ch1_sec1_3_3_definition_1_20.NP
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_3.ch1_sec1_3_3_definition_1_21.ClassCoNP
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.Cost

/-! Exercise 1.11. Each check returns its Boolean result and its bit cost.
The classical Boolean in the decision problem specifies the mathematical
question. The verification code does not evaluate that Boolean. -/
namespace ChapterOneCheck
open Polynomial EncodingSize
open scoped Matrix

abbrev Test := Bool × ℕ

/-- Eager conjunction over the encoded indices. Each visit also scans the
index counter and combines one answer bit. -/
def scan {n : ℕ} (p : Fin n → Test) (l : List (Fin n)) : Test :=
  l.foldr (fun i z => let v := p i; (v.1 && z.1, v.2 + n.size + 2 + z.2)) (true,1)

def every {n : ℕ} (p : Fin n → Test) : Test := scan p (List.finRange n)

lemma every_spec {n : ℕ} (p : Fin n → Test) :
    (every p).1 = true ↔ ∀ i, (p i).1 = true := by
  have aux (l : List (Fin n)) : (scan p l).1 = true ↔ ∀ i ∈ l, (p i).1 = true := by
    induction l with
    | nil => simp [scan]
    | cons a l ih =>
      change ((p a).1 && (scan p l).1) = true ↔ _
      simp [ih]
  simpa [every] using aux (List.finRange n)

lemma every_cost {n t : ℕ} {p : Fin n → Test} (h : ∀ i, (p i).2 ≤ t) :
    (every p).2 ≤ n*(t+n.size+2)+1 := by
  have aux (l : List (Fin n)) : (scan p l).2 ≤ l.length*(t+n.size+2)+1 := by
    induction l with
    | nil => simp [scan]
    | cons a l ih =>
      change (p a).2 + n.size + 2 + (scan p l).2 ≤ _
      rw [List.length_cons, add_mul, one_mul]
      have := h a
      omega
  simpa [every] using aux (List.finRange n)

lemma size_le (n : ℕ) : n.size ≤ n :=
  Nat.size_le.mpr (Nat.lt_two_pow_self)

noncomputable def problem {I : Type} (bits : I → ℕ) (P : I → Prop) : DecisionProblem := by
  classical
  exact ⟨I, bits, fun i => decide (P i)⟩

lemma answer_true {I : Type} (bits : I → ℕ) (P : I → Prop) (i : I) :
    (problem bits P).answer i = true ↔ P i := by
  classical
  simp [problem]

lemma answer_false {I : Type} (bits : I → ℕ) (P : I → Prop) (i : I) :
    (problem bits P).answer i = false ↔ ¬ P i := by
  classical
  simp [problem]

section
variable {I : Type} {bits : I → ℕ} {P : I → Prop}

noncomputable def machine {C : I → Type} (len : ∀ i, C i → ℕ) (test : ∀ i, C i → Test)
    (poly : Polynomial ℕ)
    (time : ∀ i w, (test i w).2 ≤ poly.eval (bits i + len i w)) :
    PolynomialTimeMap (Sigma C) Bool (fun z => bits z.1 + len z.1 z.2) (fun _ => 1) where
  toFun z := (test z.1 z.2).1
  runtime z := (test z.1 z.2).2
  timeBound := poly
  runtime_le z := time z.1 z.2
  outputSizeBound := 1
  outputSize_le _ := by simp

theorem np {C : I → Type} (len : ∀ i, C i → ℕ) (test : ∀ i, C i → Test)
    (p q : Polynomial ℕ) (sz : ∀ i w, len i w ≤ p.eval (bits i))
    (time : ∀ i w, (test i w).2 ≤ q.eval (bits i + len i w))
    (spec : ∀ i, P i ↔ ∃ w, (test i w).1 = true) :
    (problem bits P).inNP := by
  refine ⟨NPWitnessSystem.ofVerifier C len (machine len test q time) p sz ?_⟩
  intro i
  exact (answer_true bits P i).trans (spec i)

theorem co {C : I → Type} (len : ∀ i, C i → ℕ) (test : ∀ i, C i → Test)
    (p q : Polynomial ℕ) (sz : ∀ i w, len i w ≤ p.eval (bits i))
    (time : ∀ i w, (test i w).2 ≤ q.eval (bits i + len i w))
    (spec : ∀ i, ¬ P i ↔ ∃ w, (test i w).1 = true) :
    (problem bits P).inCoNP := by
  refine ⟨CoNPWitnessSystem.ofVerifier C len (machine len test q time) p sz ?_⟩
  intro i
  exact (answer_false bits P i).trans (spec i)

lemma both (test : I → Test) (q : Polynomial ℕ) (time : ∀ i, (test i).2 ≤ q.eval (bits i))
    (spec : ∀ i, (test i).1 = true ↔ P i) :
    (problem bits P).inNP ∧ (problem bits P).inCoNP := by
  constructor
  · refine np (C := fun _ => Unit) (fun _ _ => 0) (fun i _ => test i) 0 q
      (by simp) (by simpa using time) ?_
    intro i
    simp [spec]
  · refine co (C := fun _ => Unit) (fun _ _ => 0)
      (fun i _ => (!(test i).1, (test i).2+1)) 0 (q+1)
      (by simp) (by intro i _; simpa using time i) ?_
    intro i
    rw [← spec]
    simp

end
/-- A rational inequality, verified by exact accumulation, normalization
and cross multiplication. Input vectors are fixed contiguous rows. -/
def leRow {n : ℕ} (a x : Fin n → ℚ) (b : ℚ) : Test :=
  let v := QueryBits.dot a x
  let r := QueryBits.lt b v.1
  (!r.1, v.2+r.2+1)

lemma leRow_spec {n : ℕ} (a x : Fin n → ℚ) (b : ℚ) :
    (leRow a x b).1 = true ↔ ∑ i, a i * x i ≤ b := by
  simp only [leRow, Bool.not_eq_true', ← Bool.not_eq_true, QueryBits.lt_iff,
    QueryBits.dot_eq, not_lt]

lemma leRow_cost {n s : ℕ} (a x : Fin n → ℚ) (b : ℚ)
    (ha : rationalVector a ≤ s) (hx : rationalVector x ≤ s) (hb : rational b ≤ s) :
    (leRow a x b).2 ≤ 2 * QueryBits.bound (5*s+3) + 1 := by
  have hw := QueryBits.dot_size_le a x
  have d := (QueryBits.dot_cost_le a x).trans
    (QueryBits.bound_mono (show rationalVector a + rationalVector x ≤ 5*s+3 by omega))
  have e := (QueryBits.lt_cost_le b (QueryBits.dot a x).1).trans
    (QueryBits.bound_mono (show rational b + rational (QueryBits.dot a x).1 ≤ 5*s+3 by omega))
  change (QueryBits.dot a x).2 + (QueryBits.lt b (QueryBits.dot a x).1).2 + 1 ≤ _
  omega

lemma entry {n : ℕ} (v : Fin n → ℚ) (i : Fin n) : rational (v i) ≤ rationalVector v :=
  Finset.single_le_sum (f := fun j => rational (v j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

lemma row {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (i : Fin m) :
    rationalVector (A i) ≤ rationalMatrix A :=
  Finset.single_le_sum (f := fun j => rationalVector (A j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

lemma dimension {n : ℕ} (v : Fin n → ℚ) : n ≤ rationalVector v := by
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    using (Finset.sum_le_sum (s := Finset.univ) (f := fun _ => 1) (g := fun j => rational (v j))
      (fun j _ => by simp))

structure System (n : ℕ) where
  m : ℕ
  A : Matrix (Fin m) (Fin n) ℚ
  b : Fin m → ℚ

namespace System
variable {n : ℕ}

def bitsOf (s : System n) := s.m.size + rationalMatrix s.A + rationalVector s.b

def check (s : System n) (x : Fin n → ℚ) : Test :=
  every fun i => leRow (s.A i) x (s.b i)

lemma check_spec (s : System n) (x : Fin n → ℚ) :
    (check s x).1 = true ↔ s.A *ᵥ x ≤ s.b := by
  simp only [check, every_spec, leRow_spec, Pi.le_def, Matrix.mulVec, dotProduct]

def limit (t : ℕ) := t*(2*QueryBits.bound (5*t+3)+1+t+2)+1

lemma check_cost (s : System n) (x : Fin n → ℚ) {t : ℕ}
    (hs : s.bitsOf ≤ t) (hx : rationalVector x ≤ t) :
    (check s x).2 ≤ limit t := by
  unfold bitsOf at hs
  have hm : s.m ≤ t := by have := dimension s.b; omega
  have h := size_le s.m
  refine (every_cost (p := fun i => leRow (s.A i) x (s.b i))
    (t := 2 * QueryBits.bound (5*t+3)+1) ?_).trans
      (Nat.add_le_add_right (Nat.mul_le_mul hm (by omega)) _)
  intro i
  exact leRow_cost _ _ _ ((row s.A i).trans (by omega)) hx ((entry s.b i).trans (by omega))

end System

namespace BinaryComparison

structure Input where
  n : ℕ
  left : System n
  right : System n

def bits (i : Input) := i.n.size + i.left.bitsOf + i.right.bitsOf + 3

def binary {n : ℕ} (z : Fin n → Bool) : Fin n → ℚ := fun j => if z j then 1 else 0

def solutions {n : ℕ} (s : System n) : Set (Fin n → Bool) :=
  {z | s.A *ᵥ binary z ≤ s.b}

def Same (i : Input) := solutions i.left = solutions i.right

/-- No coordinates need to be presented when both systems have zero
rows. In particular a dimension header alone never forces a long witness. -/
def width (i : Input) := if i.left.m + i.right.m = 0 then 0 else i.n

abbrev Witness (i : Input) := Fin (width i) → Bool

def decode (i : Input) (w : Witness i) : Fin i.n → Bool :=
  if h : i.n = width i then fun j => w (Fin.cast h j) else fun _ => false

lemma length_le (i : Input) : width i ≤ bits i := by
  unfold width bits System.bitsOf
  split
  · omega
  next h =>
    by_cases k : 0 < i.left.m
    · have := (dimension _).trans (row i.left.A ⟨0,k⟩)
      omega
    · have := (dimension _).trans (row i.right.A ⟨0,by omega⟩)
      omega

/-- Check both memberships on the very same assignment, then XOR.
For each row scan, the binary coordinates are read as rationals 0 or 1. -/
def verify (i : Input) (w : Witness i) : Test :=
  let x := binary (decode i w)
  let u := i.left.check x
  let v := i.right.check x
  (u.1 != v.1, u.2 + v.2 + 3*width i*(i.left.m+i.right.m) + i.n.size + 2)

lemma spec (i : Input) : ¬ Same i ↔ ∃ w, (verify i w).1 = true := by
  have aux (w : Witness i) :
      (verify i w).1 = true ↔ ¬ (decode i w ∈ solutions i.left ↔ decode i w ∈ solutions i.right) := by
    simp only [verify, solutions, Set.mem_setOf_eq, ← System.check_spec]
    cases (i.left.check (binary (decode i w))).1 <;>
      cases (i.right.check (binary (decode i w))).1 <;> decide
  constructor
  · intro h
    have hn : i.left.m + i.right.m ≠ 0 := by
      intro he
      have hl : i.left.m = 0 := by omega
      have hr : i.right.m = 0 := by omega
      apply h
      ext z
      exact ⟨fun _ j => (show False by have := j.isLt; omega).elim, fun _ j => (show False by have := j.isLt; omega).elim⟩
    have he : i.n = width i := by unfold width; rw [if_neg hn]
    by_contra! hno
    apply h
    ext z
    let w : Witness i := fun j => z (Fin.cast he.symm j)
    have e : decode i w = z := by funext j; simp [decode, he, w]
    rw [← e]
    exact of_not_not fun hbad => hno w ((aux w).mpr hbad)
  · rintro ⟨w,hw⟩ h
    apply (aux w).mp hw
    rw [show solutions i.left = solutions i.right from h]

lemma binary_size {n : ℕ} (z : Fin n → Bool) : rationalVector (binary z) ≤ 3*n := by
  calc
    _ ≤ ∑ _ : Fin n, 3 := by
      apply Finset.sum_le_sum
      intro j _
      unfold binary
      split <;> decide
    _ = _ := by simp [mul_comm]

noncomputable def timePoly : Polynomial ℕ :=
  let t := 3*X
  2*(t*(2*(100*(5*t+3+3)^4)+1+t+2)+1) + 3*X*X + X + 2

lemma time (i : Input) (w : Witness i) :
    (verify i w).2 ≤ timePoly.eval (bits i + width i) := by
  let l := bits i + width i
  have m : i.left.m+i.right.m ≤ l := by
    have := dimension i.left.b
    have := dimension i.right.b
    unfold l bits System.bitsOf
    omega
  have hs : i.n.size ≤ l := by unfold l bits; omega
  have hleft : i.left.bitsOf ≤ 3*l := by unfold l bits; omega
  have hright : i.right.bitsOf ≤ 3*l := by unfold l bits; omega
  have hlen : width i ≤ l := by unfold l; omega
  have hprod := Nat.mul_le_mul (Nat.mul_le_mul_left 3 hlen) m
  have pair (s : System i.n) (h : s.bitsOf ≤ 3*l) (hrows : s.m ≤ i.left.m + i.right.m) :
      (s.check (binary (decode i w))).2 ≤ System.limit (3*l) := by
    by_cases he : i.left.m+i.right.m = 0
    · have h0 : s.m = 0 := by omega
      have z := every_cost (p := fun j => leRow (s.A j) (binary (decode i w)) (s.b j))
        (t := 0) (fun j => (show False by have := j.isLt; omega).elim)
      exact z.trans (by rw [h0,zero_mul]; unfold System.limit; omega)
    · refine System.check_cost _ _ h ((binary_size _).trans (Nat.mul_le_mul_left 3 ?_))
      rwa [← show width i = i.n from if_neg he]
  have hl := pair i.left hleft (by omega)
  have hr := pair i.right hright (by omega)
  change (i.left.check _).2 + (i.right.check _).2 + _ + _ + _ ≤ timePoly.eval l
  simp only [timePoly, eval_add, eval_mul, eval_pow, eval_ofNat, eval_one, eval_X]
  unfold System.limit QueryBits.bound at hl hr
  omega

theorem exercise_1_11_i : (problem bits Same).inCoNP := by
  exact co (C := Witness) (fun i _ => width i) verify X timePoly
    (fun i _ => by simpa using length_le i) time spec

end BinaryComparison

structure Graph where
  n : ℕ
  adj : Fin n → Fin n → Bool
  symm : ∀ i j, adj i j = adj j i
  loopless : ∀ i, adj i i = false

def Graph.simple (g : Graph) : SimpleGraph (Fin g.n) where
  Adj i j := g.adj i j = true
  symm := fun i j h => (g.symm j i).trans h
  loopless := ⟨fun i => by simp [g.loopless]⟩

def graphBits (n : ℕ) := n.size + n*n + 1

lemma vertices (n : ℕ) : n ≤ graphBits n := by
  unfold graphBits
  nlinarith [Nat.zero_le n.size]

/-- Nested counter scans over pairs of vertices. -/
lemma pair_cost {n s t : ℕ} (p : Fin n → Fin n → Test)
    (hn : n ≤ s) (hp : ∀ i j, (p i j).2 ≤ t) :
    (every (fun i => every (p i))).2 ≤ s*(s*(t+s+2)+1+s+2)+1 := by
  have hns := (size_le n).trans hn
  refine (every_cost (t := s*(t+s+2)+1) ?_).trans
    (Nat.add_le_add_right (Nat.mul_le_mul hn (by omega)) _)
  intro i
  exact (every_cost (hp i)).trans (Nat.add_le_add_right (Nat.mul_le_mul hn (by omega)) _)

namespace Coloring
structure Input where
  g : Graph
  k : ℕ
  pos : 0 < k

def bits (i : Input) := graphBits i.g.n + i.k.size + 1

def Above (i : Input) := (i.k : ℕ∞) < i.g.simple.chromaticNumber

abbrev Labels (i : Input) := Fin i.g.n → Fin i.k

def length (i : Input) := i.g.n * (i.k.size + 1)

/-- Scan one adjacency bit, the two padded color fields and compare the
labels. There is no loop of length k. -/
def verify (i : Input) (c : Labels i) : Test :=
  every fun u => every fun v =>
    (!i.g.adj u v || c u != c v, 3*(i.k.size+1)+3)

lemma spec (i : Input) : ¬ Above i ↔ ∃ c, (verify i c).1 = true := by
  rw [Above, not_lt, SimpleGraph.chromaticNumber_le_iff_colorable]
  have iff (c : Labels i) : (verify i c).1 = true ↔
      ∀ u v, i.g.simple.Adj u v → c u ≠ c v := by
    simp only [verify, every_spec, Graph.simple, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne]
    apply forall_congr'
    intro u
    apply forall_congr'
    intro v
    cases i.g.adj u v <;> simp
  constructor
  · rintro ⟨c⟩
    exact ⟨c, (iff c).mpr fun _ _ h => c.valid h⟩
  · rintro ⟨c,h⟩
    exact ⟨SimpleGraph.Coloring.mk c fun {u v} e => (iff c).mp h u v e⟩

theorem exercise_1_11_ii : (problem bits Above).inCoNP := by
  refine co (C := Labels) (fun i _ => length i) verify (X*X)
    (X*(X*(3*X+3+X+2)+1+X+2)+1) ?_ ?_ spec
  · intro i _
    simp only [length, eval_mul, eval_X]
    exact Nat.mul_le_mul ((vertices _).trans (by unfold bits; omega)) (by unfold bits; omega)
  · intro i c
    have h := vertices i.g.n
    simp only [eval_add, eval_mul, eval_X, eval_one, eval_ofNat]
    exact pair_cost (fun u v => (!i.g.adj u v || c u != c v, 3*(i.k.size+1)+3))
      (by unfold bits; omega) (by intro u v; dsimp; unfold bits; omega)

end Coloring
end ChapterOneCheck
