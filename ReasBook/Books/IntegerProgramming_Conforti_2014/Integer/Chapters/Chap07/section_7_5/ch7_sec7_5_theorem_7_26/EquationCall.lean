/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.EquationMap

/-! Restrict an opaque callback to the reduced coordinates. Restore the
primal optimizer and the exact original objective. Projection preserves
the vertex length bound even after repeated coordinate deletions. -/
namespace EllipsoidCut.Grid.Eliminate
open EncodingSize FixedQuery Opaque
open scoped Matrix
variable {n m : ℕ}

lemma drop_size (i : Fin (n+1)) (x : Vec (n+1)) :
    rationalVector (drop i x) ≤ rationalVector x := by
  rw [rationalVector_eq_sum,rationalVector_eq_sum,← Fin.add_sum_removeNth i]
  exact Nat.le_add_left _ _

lemma hull {P : Set (V (n+1))} {H : ℕ} {h : Chart n} (hv : h.Valid P)
    (hp : Reduce.Hull P H) : Reduce.Hull (reduced h P) H := by
  obtain ⟨k,v,eq,hw⟩ := hp
  let f : V (n+1) →ₗ[ℝ] V n := ⟨⟨drop h.i,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  refine ⟨k,fun j => drop h.i (v j),?_,fun j => (drop_size _ _).trans (hw j)⟩
  rw [reduced_eq hv,eq]
  change f '' _ = _
  rw [f.image_convexHull,← Set.range_comp]
  rfl

def call (h : Chart n) (p : Source (n+1)) (q : Vec n) : Action n × ℕ :=
  let y := extend h q
  let z := p.ask y.1
  let b := y.2+z.2+3
  match z.1 with
  | .cut g v =>
    let u := changeRow h g v
    (.cut u.1.1 u.1.2,b+u.2)
  | _ => (.inside,b)

lemma written (h : Chart n) (g : Vec (n+1)) (b : ℚ) :
    rationalVector (changeRow h g b).1.1+rational (changeRow h g b).1.2 ≤
      (changeRow h g b).2 := by
  simp only [changeRow,rationalVector_eq_sum]
  exact (Nat.add_le_add (Finset.sum_le_sum (fun _ _ => Nat.le_add_left _ _))
    (Nat.le_add_left _ _)).trans (Nat.le_add_right _ _)

def compile (h : Chart n) (p : Source (n+1)) : Source n where
  ask := call h p
  writes := by
    intro q a b e
    simp only [call] at e ⊢
    cases he : (p.ask (extend h q).1).1 <;> rw [he] at e <;> try contradiction
    case cut g v =>
      cases e
      exact (written h g v).trans (Nat.le_add_left _ _)

lemma compile_ok (h : Chart n) {P : Set (V (n+1))} (p : Source (n+1))
    (ok : ∀ q, Separates P q (p.ask q).1) (q : Vec n) :
    Separates (reduced h P) q ((compile h p).ask q).1 := by
  have ho := ok (extend h q).1
  simp only [compile,call]
  cases e : (p.ask (extend h q).1).1 <;> rw [e] at ho
  case inside => exact (show embed h (realVec q) ∈ P by rw [← extend_eq]; exact ho)
  case cut g b =>
    refine ⟨fun z hz => (transfer h g b z).mpr (ho.1 _ hz),?_⟩
    rw [← not_le,transfer,← extend_eq]
    exact ho.2.not_ge
  all_goals contradiction

def objective (h : Chart n) (c : Vec (n+1)) := changeRow h c 0

def restore (h : Chart n) (c : Vec (n+1)) (y : Vec n) : Axis.Result (n+1) × ℕ :=
  let x := extend h y
  let z := QueryBits.dot c x.1
  (.finite x.1 z.1,x.2+z.2+rationalVector x.1+rational z.1+2)

lemma restore_ok {P : Set (V (n+1))} {h : Chart n} (hv : h.Valid P)
    (c : Vec (n+1)) {y : Vec n} (hy : Optimizes (reduced h P) (objective h c).1.1 (.vertex y)) :
    Axis.Correct P c (restore h c y).1 := by
  refine ⟨⟨?_,fun z hz => ?_⟩,QueryBits.dot_eq _ _⟩
  · change realVec (extend h y).1 ∈ P
    rw [extend_eq]
    exact hy.1
  · have hl := hy.2 (drop h.i z) (show embed h _ ∈ P by rwa [cover hv hz])
    have h1 := identity h c 0 (drop h.i z)
    have h2 := identity h c 0 (realVec y)
    rw [cover hv hz] at h1
    change _ ≤ realVec c ⬝ᵥ realVec (extend h y).1
    rw [extend_eq]
    unfold objective at hl
    linarith only [h1,h2,hl]

lemma empty_ok {P : Set (V (n+1))} {h : Chart n} (hv : h.Valid P) :
    reduced h P = ∅ ↔ P = ∅ := by rw [reduced_eq hv,Set.image_eq_empty]

lemma axis_chart {P : Set (V (n+1))} {E : State (n+1)} {H : ℕ} {i : Fin (n+1)} {b : ℚ}
    (ht : Reduce.Inspected P E H (List.finRange (n+1)) (some (i,some b))) :
    Chart.Valid ⟨i,Reduce.axis i,b⟩ P :=
  ⟨by simp [Reduce.axis],fun x hx => (Reduce.axis_dot i x).trans (ht.2.2 x hx)⟩

end EllipsoidCut.Grid.Eliminate
