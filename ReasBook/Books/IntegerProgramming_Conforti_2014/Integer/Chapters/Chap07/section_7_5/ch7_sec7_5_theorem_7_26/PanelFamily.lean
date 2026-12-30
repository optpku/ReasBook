/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.PanelFeasible

/-! Uniform feasibility for every bounded member, in the book's
well-described family interface and in the original query tree model. -/
namespace EllipsoidCut.Grid.ShapePanel
open EncodingSize FixedQuery Opaque
variable {n : ℕ} {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i))}

def decideSet (r : Parameters) (L : ℕ) (p : Source n) :=
  let z := feasible (r.vertex n L) p
  (z.1,r.setup n L+z.2)

lemma family_rate (α β ρ π : Polynomial ℕ) (r : Parameters) (hd : ∀ i, dim i ≤ len i) :
    Rate len (fun i => r.setup (dim i) (len i)+
      invoice α β ρ π (dim i) (len i) (r.vertex (dim i) (len i))) := by
  have n : Rate len dim := Rate.small hd
  have l : Rate len len := Rate.small fun _ => le_rfl
  have rows := l.maj r.a r.d
  have h := (n.add rows).maj r.K r.e
  have u := n.inner rows h
  have w := ((((((((n.add l).add (Rate.const len r.a)).add (Rate.const len r.d)).add
    (Rate.const len r.K)).add (Rate.const len r.e)).add rows).add h).add u).add (Rate.const len 8)
  have setup := l.add ((Rate.const len (r.d+r.e+32)).mul (w.pow 2))
  exact setup.add (invoice_rate α β ρ π n l h)

theorem uniform (h : IsWellDescribedFamily len dim P) (p : ∀ i, Source (dim i))
    (ok : ∀ i q, Separates (P i) q ((p i).ask q).1) (π : Polynomial ℕ)
    (speed : ∀ i q, ((p i).ask q).2 ≤ π.eval (len i+rationalVector q)) :
    ∃ r : Parameters, ∃ σ : Polynomial ℕ, ∀ i, Bornology.IsBounded (P i) →
      let v := decideSet r (len i) (p i)
      Decides (P i) v.1 ∧ v.2 ≤ σ.eval (len i) := by
  obtain ⟨a,ha⟩ := (isWellDescribedFamily_iff _ _ _).mp h
  obtain ⟨K,e,hv⟩ := uniform_vertices
  let r : Parameters := ⟨a.eval 1,a.natDegree,K,e⟩
  obtain ⟨α,hα⟩ := geometry
  obtain ⟨β,hβ⟩ := work
  obtain ⟨ρ,hρ⟩ := arithmetic
  obtain ⟨σ,hσ⟩ := family_rate α β ρ π r (fun i => (ha i).1)
  refine ⟨r,σ,fun i hb => ?_⟩
  obtain ⟨_,m,A,b,eq,hw,hh⟩ := ha i
  have hl := major_le a (len i)
  obtain ⟨k,v,he,hs,_⟩ := hv A b _ (fun j l => (hw j l).trans hl)
    (fun j => (hh j).trans hl) (eq ▸ hb)
  have hp : Reduce.Hull (P i) (r.vertex (dim i) (len i)) := ⟨k,v,eq.trans he,hs⟩
  obtain ⟨ho,hc⟩ := feasible_ok hα hβ hρ hp (p i) (ok i) π (speed i)
  exact ⟨ho,(Nat.add_le_add_left hc _).trans (hσ i)⟩

theorem tree (h : IsWellDescribedFamily len dim P) (p : ∀ i, LinearSeparationSolver (P i))
    (π : Polynomial ℕ)
    (speed : ∀ i q, ((p i).program.run q).2 ≤ π.eval (len i+rationalVector q)) :
    ∃ r : Parameters, ∃ σ : Polynomial ℕ, ∀ i, Bornology.IsBounded (P i) →
      let z := decideSet r (len i) (source (p i).program)
      Decides (P i) z.1 ∧ z.2 ≤ σ.eval (len i) :=
  uniform h (fun i => source (p i).program) (fun i q => ((p i).execution q).1) π speed

end EllipsoidCut.Grid.ShapePanel
