/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.ObjectiveUniform

/-! Theorem 7.26 for the page 320 interface. Both reductions are
uniform in the choice of legal callback. The programs above execute
the reductions and supply the cost bounds in both implications. -/
namespace EllipsoidCut.Grid.Objective
open EncodingSize FixedQuery Opaque
variable {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i))}

theorem uniform_reverse (h : IsWellDescribedFamily len dim P) (π : Polynomial ℕ) :
    ∃ a : Reverse, ∃ σ : Polynomial ℕ, ∀ i (p : Support.Solver (dim i)),
      OptBound (len i) (P i) π p → SepBound (len i) (P i) σ (asSeparator a (len i) p) := by
  obtain ⟨_,ha⟩ := (isWellDescribedFamily_iff _ _ _).mp h
  obtain ⟨k,e,K,d,r,u,hu⟩ := ShapePanel.reverse (positive_data h π)
    (fun j => j.p) (fun j q => (j.valid q).1) π (fun j q => (j.valid q).2)
  let a : Reverse := ⟨r,k,e,K,d⟩
  let σ := Polynomial.X+3+(π+6)+u
  have aux (i : ι) (n : ℕ) (eq : dim i = n) (p : Support.Solver n)
      (hp : OptBound (len i) (relabel (P i) eq) π p) :
      SepBound (len i) (relabel (P i) eq) σ (asSeparator a (len i) p) := by
    intro q
    have hd : n ≤ len i := eq ▸ (ha i).1
    simp only [asSeparator,σ,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_ofNat]
    cases n with
    | zero =>
      obtain ⟨ho,hc⟩ := zero_reverse hp q
      rw [branch]
      exact ⟨ho,by omega⟩
    | succ n =>
      let j : PositiveInput len dim P π := ⟨i,n,eq,p,hp⟩
      obtain ⟨ho,hc⟩ := hu j q
      change ((branch a (len i) p).ask q).2 ≤ u.eval (len i+rationalVector q) at hc
      exact ⟨ho,by omega⟩
  exact ⟨a,σ,fun i => aux i (dim i) rfl⟩

/-- One fixed pair of conversions for each input time bound. The first
also retains the objective value and the anchor in the unbounded case. -/
theorem conversions (h : IsWellDescribedFamily len dim P) (π : Polynomial ℕ) :
    ∃ a b : Phase, ∃ r : Reverse, ∃ ρ σ : Polynomial ℕ, ∀ i,
      (∀ p, SepBound (len i) (P i) π p →
        (∀ c, Axis.Correct (P i) c (optimize a b (len i) p c).1 ∧
          (optimize a b (len i) p c).2 ≤ ρ.eval (len i+rationalVector c)) ∧
        OptBound (len i) (P i) (2*ρ+2) (asOptimizer a b (len i) p)) ∧
      (∀ p, OptBound (len i) (P i) π p →
        SepBound (len i) (P i) σ (asSeparator r (len i) p)) := by
  obtain ⟨a,b,ρ,hρ⟩ := uniform_forward h π
  obtain ⟨r,σ,hσ⟩ := uniform_reverse h π
  exact ⟨a,b,r,ρ,σ,fun i => ⟨hρ i,hσ i⟩⟩

/-- A family program starts from the book's paid query trees. Each
conversion stores one common set of numerical parameters for the family.
The code has no field for an answer function or a declared runtime. -/
inductive Kind
  | separation
  | optimization

inductive Program (dim : ι → ℕ) : Kind → Type _ where
  | tests (p : ∀ i, Plan (dim i)) : Program dim .separation
  | objectives (p : ∀ i, Support.Tree (dim i)) : Program dim .optimization
  | toOpt (a b : Phase) (p : Program dim .separation) : Program dim .optimization
  | toSep (r : Reverse) (p : Program dim .optimization) : Program dim .separation

def Interface (n : ℕ) : Kind → Type
  | .separation => Source n
  | .optimization => Support.Solver n

/-- Compile by composing the already costed programs. No query traverses
or inspects the previous program's tree as a data structure. -/
def compile (len : ι → ℕ) : {k : Kind} → Program dim k → ∀ i, Interface (dim i) k
  | _,.tests p,i => source (p i)
  | _,.objectives p,i => (p i).solver
  | _,.toOpt a b p,i => asOptimizer a b (len i) (compile len p i)
  | _,.toSep r p,i => asSeparator r (len i) (compile len p i)

def Separation (len dim : ι → ℕ) (P : ∀ i, Set (V (dim i))) :=
  ∃ p : Program dim .separation, ∃ π : Polynomial ℕ,
    ∀ i, SepBound (len i) (P i) π (compile len p i)

def Optimization (len dim : ι → ℕ) (P : ∀ i, Set (V (dim i))) :=
  ∃ p : Program dim .optimization, ∃ π : Polynomial ℕ,
    ∀ i, OptBound (len i) (P i) π (compile len p i)

lemma separation_of_plans (p : ∀ i, LinearSeparationSolver (P i)) (π : Polynomial ℕ)
    (speed : ∀ i q, ((p i).program.run q).2 ≤ π.eval (len i+rationalVector q)) :
    Separation len dim P :=
  ⟨.tests (fun i => (p i).program),π,fun i q => ⟨((p i).execution q).1,speed i q⟩⟩

lemma optimization_of_trees (p : ∀ i, Support.Tree (dim i))
    (ok : ∀ i q, Support.Valid (P i) q ((p i).eval q)) (π : Polynomial ℕ)
    (speed : ∀ i q, (p i).solver.cost q ≤ π.eval (len i+rationalVector q)) :
    Optimization len dim P := by
  refine ⟨.objectives p,π,fun i q => ⟨?_,speed i q⟩⟩
  change Support.Valid (P i) q ((p i).run q).1
  rw [Support.Tree.correct]
  exact ok i q

theorem theorem_7_26 (h : IsWellDescribedFamily len dim P) :
    Separation len dim P ↔ Optimization len dim P := by
  constructor
  · rintro ⟨p,π,hp⟩
    obtain ⟨a,b,ρ,hρ⟩ := uniform_forward h π
    exact ⟨.toOpt a b p,2*ρ+2,fun i => (hρ i _ (hp i)).2⟩
  · rintro ⟨p,π,hp⟩
    obtain ⟨r,σ,hσ⟩ := uniform_reverse h π
    exact ⟨.toSep r p,σ,fun i => hσ i _ (hp i)⟩

end EllipsoidCut.Grid.Objective
