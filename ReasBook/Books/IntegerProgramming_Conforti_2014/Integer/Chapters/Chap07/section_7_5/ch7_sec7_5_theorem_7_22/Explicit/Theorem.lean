/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_22.Explicit.Bounds

/-! The finite precision form of Theorem 7.22 on arbitrary explicit systems.
The negative tag refers to interior, even for lower-dimensional nonempty P. -/
namespace Explicit722
open EllipsoidCut EllipsoidCut.Grid
open Exact722 (Input)

lemma family : IsWellDescribedFamily size Input.n Input.P := by
  refine (isWellDescribedFamily_iff _ _ _).mpr ⟨Polynomial.X,fun i => ?_⟩
  obtain ⟨ha,hb,_⟩ := entries i.A i.b
  rw [Polynomial.eval_X]
  exact ⟨Nat.le_add_right _ _,i.m,i.A,i.b,rfl,fun j k => (ha j k).trans (Nat.le_add_left _ _),
    fun j => (hb j).trans (Nat.le_add_left _ _)⟩

lemma expanded_eq (c : Config) (i : Input) :
    rational_matrix_polyhedron (expanded c i).A (expanded c i).b =
      Truncate.region i.P (exponent c i) := by
  simp only [expanded,Rows.region,input,Rows.pack_A,Rows.pack_b,Input.P]

lemma original (c : Config) (i : Input)
    (hs : Truncate.Sufficient i.P (major c.a c.e (size i)))
    (hc : (interpret (call c i).1).IsCorrect (expanded c i).A (expanded c i).b) :
    (interpret (solve c i.A i.b).1).IsCorrect i.A i.b := by
  have e : (solve c i.A i.b).1 = (call c i).1 := by
    simp only [solve,execute_answer,Rows.pack_A,Rows.pack_b]
    rfl
  rw [e]
  cases he : (call c i).1 with
  | some x =>
    rw [he] at hc
    change FixedQuery.realVec x ∈ rational_matrix_polyhedron (expanded c i).A (expanded c i).b at hc
    rw [expanded_eq] at hc
    exact hc.1
  | none =>
    rw [he] at hc
    change interior (rational_matrix_polyhedron (expanded c i).A (expanded c i).b) = ∅ at hc
    rw [expanded_eq] at hc
    exact Set.not_nonempty_iff_eq_empty.mp fun hi => (i.preserve hs hi).ne_empty hc

/-- Uniform constants, then polynomial, then *all* explicit rational data.
Neither the original system nor its interior is assumed nonempty or bounded. -/
theorem theorem722 :
    ∃ c : Config, ∃ p : Polynomial ℕ,
      ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
      (interpret (solve c A b).1).IsCorrect A b ∧
      (solve c A b).2 ≤ p.eval (n + length A b) := by
  obtain ⟨a,e,hs⟩ := Truncate.family_radius family
  obtain ⟨K,d,q,hq⟩ := Grid.theorem722
  let c : Config := ⟨a,e,K,d⟩
  have call_spec (i : Input) := hq _ _ (bounded_call c i)
  have hw : Rate size (fun i => (call c i).2) :=
    Bound.down ((size_rates.2.1.add (enlarged c)).eval q) fun i => (call_spec i).2
  obtain ⟨p,hp⟩ := cost c hw
  refine ⟨c,p,?_⟩
  intro m n A b
  let i : Input := ⟨m,n,A,b⟩
  exact ⟨original c i (hs i) (call_spec i).1,hp i⟩

lemma Rows.repack {m n : ℕ} (u : Rows m n) : Rows.pack u.A u.b = u := by
  have he : Vector.ofFn (fun i => Vector.ofFn (u.A i)) = u.data := by
    ext i hi j hj
    simp [Rows.A,Vector.get]
  have hb : Vector.ofFn u.b = u.rhs := by
    ext i hi
    simp [Rows.b,Vector.get]
  rw [Rows.pack,he,hb]

/-- A physical vector table avoids any computational assumption about
function-valued matrix entries. The bit packet is part of the return value. -/
theorem stored :
    ∃ c : Config, ∃ p : Polynomial ℕ,
      ∀ {m n : ℕ} (u : Rows m n),
      let r := execute c u
      (interpret r.answer.1).IsCorrect u.A u.b ∧
      r.message = packet r.result ∧ r.message.length ≤ r.charges.total ∧
      r.charges.total ≤ p.eval (n + length u.A u.b) := by
  obtain ⟨c,p,h⟩ := theorem722
  refine ⟨c,p,?_⟩
  intro m n u
  have g := h u.A u.b
  rw [solve,Rows.repack] at g
  exact ⟨g.1,(execute_packet c u).1,(execute_packet c u).2,g.2⟩

end Explicit722
