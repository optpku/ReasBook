/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_7.ch7_sec7_7_exercise_7_22.Shortest

/-! Final entry for Exercise 7.22. Only the graph crosses the solver
boundary. In particular neither the private table nor a mixing oracle
is an argument of the solver. -/
namespace Mix722.Machine
open EllipsoidCut.Grid
variable {n : ℕ}

def conversionWork (L : ℕ) := 1 + replyBits L + 2*scan L + signWork L

lemma conversion_poly : Poly conversionWork := by
  have h := ((constP 4).mul (wide_poly.add wide_poly)).add (constP 15)
  have s := ((h.cap.add h.cap).add (h.add h).bits).add (constP 1)
  have r := (constP 1).add ((constP 2).mul ((constP 1).add ((constP 2).mul idx_poly)))
  exact (((constP 1).add r).add ((constP 2).mul scan_poly)).add s

lemma convert_bound (B : Vector ℚ n) (Y : Vector ℚ (n+1)) (wrap : Bool)
    (r : Option (List (Label n))) :
    (convert (build B Y wrap).1 wrap r).2 ≤ conversionWork (size B.get Y.get) := by
  cases wrap
  · cases r with
    | none =>
      change 1 ≤ _
      unfold conversionWork
      omega
    | some w =>
      simp only [convert,Bool.false_eq_true,if_false,conversionWork,(build_spec B Y false).2.1]
      exact Nat.add_le_add_left (sign_bound (build_spec B Y false).1 w) _
  · change 1 ≤ _
    unfold conversionWork
    omega

/-- Type one uses a shortest path or unreachable report. Type two
uses a negative circuit or an absence report. The second component
charges just the reduction, including both sides of the interface. -/
def separate (B : Vector ℚ n) (Y : Vector ℚ (n+1)) (wrap : Bool)
    (solver : Image n → Option (List (Label n))) : Option (List (Fin n)) × ℕ :=
  let p := build B Y wrap
  let r := solver p.1.image
  let w := convert p.1 wrap r
  let z := resume p.1 w.1
  (z.1,p.2+w.2+z.2)

theorem exercise_7_22_uniform_bit_reduction :
    ∃ π : Polynomial ℕ, ∀ {n : ℕ} (B : Vector ℚ n) (Y : Vector ℚ (n+1)) (wrap : Bool),
      let p := build B Y wrap
      let L := size B.get Y.get
      Exact B.get Y.get wrap p.1.image ∧ p.1.image.nodes = n+2 ∧
      Fintype.card (Label n) = n+n*n ∧
      ((∃ s, Violation B.get Y.get wrap s) ↔ ∃ w, p.1.image.Witness wrap w) ∧
      p.2 ≤ π.eval L ∧
      ∀ solver : Image n → Option (List (Label n)),
        (separate B Y wrap solver).2 ≤ π.eval L ∧
        (SolverReply p.1.image wrap (solver p.1.image) →
          Correct B.get Y.get wrap (separate B Y wrap solver).1) := by
  obtain ⟨π,hπ⟩ := (build_poly.add conversion_poly).add resume_poly
  refine ⟨π,?_⟩
  intro n B Y wrap
  have hg := (build_spec B Y wrap).1
  have ht := (build_spec B Y wrap).2.2.2.2
  have hp := hπ (size B.get Y.get)
  refine ⟨hg,hg.1,by simp [Label],reduction hg,
    ht.trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hp)),?_⟩
  intro solver
  exact ⟨(Nat.add_le_add (Nat.add_le_add ht (convert_bound B Y wrap _))
    (resume_bound B Y wrap _)).trans hp,fun h =>
      (resume_spec B Y wrap _ (convert_ok (p:=(build B Y wrap).1) hg h)).1⟩

end Mix722.Machine
