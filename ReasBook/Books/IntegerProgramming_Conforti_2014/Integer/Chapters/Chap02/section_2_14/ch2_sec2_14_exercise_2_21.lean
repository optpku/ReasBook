/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap02.section_2_14.ch2_sec2_14_exercise_2_27

namespace EdgeFamilyIP

open ExclusionIP
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- Use one binary variable for each unordered pair. A forbidden pattern
contributes a row with fixed signed coefficients. The family predicates
below are applied only to row indices, never to the unknown x. -/
def selected (x : Sym2 V → ℤ) : Finset (Sym2 V) := Finset.univ.filter fun e => x e = 1

def rows (P : Finset (Sym2 V) → Prop) (x : Sym2 V → ℤ) :=
  system (fun y => ¬ P (selected y)) x

omit [DecidableEq V] in
theorem rows_iff (P : Finset (Sym2 V) → Prop) (x : Sym2 V → ℤ) :
    rows P x ↔ Binary x ∧ P (selected x) := by
  simp [rows,system_iff]

def path (u v : V) (E : Finset (Sym2 V)) : Prop :=
  ∃ p : G.Walk u v, p.IsHamiltonian ∧ E = p.edges.toFinset

def triangle (E : Finset (Sym2 V)) : Prop :=
  ∃ u : V, ∃ p : G.Walk u u, p.IsCycle ∧ p.length = 3 ∧ E = p.edges.toFinset

def disjointTriangles (n : ℕ) (E : Finset (Sym2 V)) : Prop :=
  ∃ u : Fin n → V, ∃ p : ∀ i, G.Walk (u i) (u i),
    (∀ i, (p i).IsCycle ∧ (p i).length = 3) ∧
    (∀ i j, i ≠ j → Disjoint (p i).support.toFinset (p j).support.toFinset) ∧
    E = Finset.univ.biUnion (fun i => (p i).edges.toFinset)

def oddCycle (E : Finset (Sym2 V)) : Prop :=
  ∃ u : V, ∃ p : G.Walk u u, p.IsCycle ∧ Odd p.length ∧ E = p.edges.toFinset

/-- All five projections. The fourth family works even when |V| differs
from 3n. In the textbook case the n disjoint triangles use every vertex. -/
theorem exercise_2_21 (u v : V) (n : ℕ) (x : Sym2 V → ℤ) :
    (rows (path G u v) x ↔ Binary x ∧ path G u v (selected x)) ∧
    (rows (fun E => ∃ a b, path G a b E) x ↔ Binary x ∧ ∃ a b, path G a b (selected x)) ∧
    (rows (triangle G) x ↔ Binary x ∧ triangle G (selected x)) ∧
    (rows (disjointTriangles G n) x ↔ Binary x ∧ disjointTriangles G n (selected x)) ∧
    (rows (oddCycle G) x ↔ Binary x ∧ oddCycle G (selected x)) :=
  ⟨rows_iff _ _,rows_iff _ _,rows_iff _ _,rows_iff _ _,rows_iff _ _⟩

end EdgeFamilyIP
