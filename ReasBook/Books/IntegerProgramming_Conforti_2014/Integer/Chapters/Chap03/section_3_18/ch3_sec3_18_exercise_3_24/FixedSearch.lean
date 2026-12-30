/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_18.ch3_sec3_18_exercise_3_24.ClipHeight

/-! The same quartic estimate supplies the vertex height for every
threshold and the bit bound used to recover the objective exactly.
Only the polynomials in the proof of the cost are existential. -/
namespace LPCalls.Dense.Fixed
open EncodingSize EllipsoidCut EllipsoidCut.Grid FixedQuery
open EllipsoidCut.Grid.Objective EllipsoidCut.Grid.Opaque

def params : Parameters := ⟨0,1,1,4⟩
def search : Search := ⟨params,1,4⟩
def primal : Phase := ⟨0,2,search⟩
def recession : Phase := ⟨0,1,search⟩

lemma height (n L : ℕ) : major 1 4 L ≤ params.vertex n L := by
  simp only [params,Parameters.vertex,Parameters.rows,major,pow_one,zero_add,one_mul]
  gcongr
  omega

variable {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (EllipsoidCut.V (dim i))}

theorem tests (small : ∀ i, Small (P i) (len i)) (p : ∀ i, Source (dim i))
    (ok : ∀ i q, Separates (P i) q ((p i).ask q).1) (π : Polynomial ℕ)
    (speed : ∀ i q, ((p i).ask q).2 ≤ π.eval (len i+rationalVector q)) :
    ∃ σ : Polynomial ℕ, ∀ i c t,
      let z := threshold params (len i) (p i) c t
      ShapePanel.Decides (above (P i) c t) z.1 ∧ (∀ x, z.1 = .yes x → rationalVector x ≤ z.2) ∧
      z.2 ≤ σ.eval (len i+rationalVector c+rational t) := by
  obtain ⟨u,hu⟩ := restricted_rate p π speed
  obtain ⟨α,hα⟩ := ShapePanel.geometry
  obtain ⟨β,hβ⟩ := ShapePanel.work
  obtain ⟨ρ,hρ⟩ := ShapePanel.arithmetic
  have hd (j : Task dim) : dim j.i ≤ j.length len := ((small j.i).above j.c j.t).dim
  obtain ⟨σ,hσ⟩ := ShapePanel.family_rate α β ρ u params hd
  refine ⟨σ,fun i c t => ?_⟩
  let j : Task dim := ⟨i,c,t⟩
  have hh := ((small i).above c t).hull (height (dim i) _)
  obtain ⟨ho,hc⟩ := ShapePanel.feasible_ok hα hβ hρ hh (restrict (p i) c t)
    (restrict_ok _ (ok i) c t) u (hu j)
  exact ⟨ho,fun _ e => ShapePanel.paid _ _ _ e,(Nat.add_le_add_left hc _).trans (hσ j)⟩

theorem optimize_box (small : ∀ i, Small (P i) (len i)) (p : ∀ i, Source (dim i))
    (ok : ∀ i q, Separates (P i) q ((p i).ask q).1) (π : Polynomial ℕ)
    (speed : ∀ i q, ((p i).ask q).2 ≤ π.eval (len i+rationalVector q)) :
    ∃ σ : Polynomial ℕ, ∀ i c,
      let v := Objective.bounded search (len i) (p i) c
      Solved (P i) c v.1 ∧ v.2 ≤ σ.eval (len i+rationalVector c) := by
  obtain ⟨b,hb⟩ := tests small p ok π speed
  obtain ⟨σ,hσ⟩ := bounded_rate (ι:=Σ i, Vec (dim i)) (L:=fun z => len z.1)
    (C:=fun z => rationalVector z.2) search b
  refine ⟨σ,fun i c => ?_⟩
  have hh : Reduce.Hull (P i) (major search.K search.e (len i)) := (small i).hull le_rfl
  have hz := hb i c
  obtain ⟨ho,hc⟩ := exact_ok (p:=threshold params (len i) (p i) c) (c:=c)
    (L:=len i+rationalVector c) hh (fun t => (hz t).1) b
    (fun t => (hz t).2.1) (fun t => (hz t).2.2)
  exact ⟨ho,(Nat.add_le_add_left hc _).trans (hσ ⟨i,c⟩)⟩

end LPCalls.Dense.Fixed
