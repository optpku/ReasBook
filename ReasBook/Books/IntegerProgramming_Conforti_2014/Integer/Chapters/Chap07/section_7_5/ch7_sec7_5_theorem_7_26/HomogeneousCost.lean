/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.HomogeneousCall

/-! Bounds for the signed box scan, the optimizer call and the lifted cut. -/
namespace EllipsoidCut.Grid.Homogeneous
open EncodingSize FixedQuery
open scoped Matrix
variable {n m : ℕ}

def boxCost (n Q : ℕ) := (n+n)*rowOverhead (Q+n*25+rational 1)+1

lemma box_le (u : Vec n) : ((boxPlan n).run u).2 ≤ boxCost n (rationalVector u) := by
  let W := rowOverhead (rationalVector u+n*25+rational 1)
  have aux (l : List (Fin (n+n))) :
      ((rows (signs n) (fun _ => 1) l).run u).2 ≤ l.length*W+1 := by
    induction l with
    | nil => simp [rows,Plan.run,Action.write]
    | cons i is ih =>
      have h := addRow_cost (rows (signs n) (fun _ => 1) is) (signs n i) 1 u
      have hb := vec_le (sign_bits i)
      have hw : rowOverhead (rationalVector u+rationalVector (signs n i)+rational 1) ≤ W := by
        unfold W rowOverhead QueryBits.bound
        gcongr
      rw [List.length_cons,Nat.succ_mul]
      exact h.trans ((Nat.add_le_add hw ih).trans (by omega))
  simpa only [List.length_finRange] using aux (List.finRange (n+n))

def pointCost (Q U : ℕ) :=
  let Y := rational 1+U
  let W := Q+Y
  Q+U+2+Y+QueryBits.bound W+
    (QueryBits.bound (rational 1+(2*W+3))+2+Y+rational 1)

lemma point_le (p : Plan n) (u : Vec (n+1)) {U : ℕ} (hu : (p.run (tail u)).2 ≤ U) :
    (pointTest p u).2 ≤ pointCost (rationalVector u) U := by
  simp only [pointTest,polarPost,pointCost]
  cases e : (p.run (tail u)).1.1 with
  | vertex x =>
    have hx := (Nat.le_add_right _ _).trans ((vertex_size_le p _ x e).trans hu)
    have hy := (lift_bits x).trans_le (Nat.add_le_add_left hx _)
    have hq := Nat.add_le_add_left hy (rationalVector u)
    have hd := (QueryBits.dot_cost_le u (lift x)).trans (QueryBits.bound_mono hq)
    have hw := (QueryBits.dot_size_le u (lift x)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hq) 3)
    have ht := (QueryBits.lt_cost_le 1 (QueryBits.dot u (lift x)).1).trans
      (QueryBits.bound_mono (Nat.add_le_add_left hw (rational 1)))
    dsimp only
    split <;> dsimp only <;> omega
  | _ => dsimp only; omega

lemma code_le (p : Plan n) (u : Vec (n+1)) {U : ℕ} (hu : (p.run (tail u)).2 ≤ U) :
    ((code p).run u).2 ≤ setup (n+1)+boxCost (n+1) (rationalVector u)+
      pointCost (rationalVector u) U := by
  simp only [code,execute]
  split
  · exact Nat.add_le_add (Nat.add_le_add_left (box_le _) _) (point_le p u hu)
  · exact (Nat.add_le_add_left (box_le _) _).trans (Nat.le_add_right _ _)

theorem code_uniform {ι : Type*} {len dim : ι → ℕ} (hd : ∀ i, dim i ≤ len i)
    (p : ∀ i, Plan (dim i)) (π : Polynomial ℕ)
    (speed : ∀ i q, ((p i).run q).2 ≤ π.eval (len i+rationalVector q)) :
    ∃ σ : Polynomial ℕ, ∀ i u, ((code (p i)).run u).2 ≤ σ.eval (len i+1+rationalVector u) := by
  let I := Σ i, Vec (dim i+1)
  let S := fun z : I => len z.1+1+rationalVector z.2
  have d : Rate S (fun z => dim z.1+1) := Rate.small fun z =>
    (Nat.add_le_add_right (hd z.1) 1).trans (Nat.le_add_right _ _)
  have q : Rate S (fun z => rationalVector z.2) := Rate.small fun _ => Nat.le_add_left _ _
  have hs : Rate S S := Rate.small fun _ => le_rfl
  have a := Rate.const S 1
  have b := Rate.const S 2
  have c := Rate.const S 3
  have t := Rate.const S (rational 1)
  have w := Rate.const S 25
  have u := hs.eval π
  have init := ((d.add d).mul (((d.mul (d.add w)).add d).add (Rate.const S 8))).add a
  have h := (q.add (d.mul w)).add t
  have row := ((h.bits.add (h.add ((b.mul h).add c)).bits).add a).add (a.add h)
  have bx := ((d.add d).mul row).add a
  have y := t.add u
  have z := q.add y
  have cmp := ((((t.add ((b.mul z).add c)).bits).add b).add y).add t
  have pt := (((((q.add u).add b).add y).add z.bits)).add cmp
  obtain ⟨σ,hσ⟩ := (init.add bx).add pt
  refine ⟨σ,fun i x => ?_⟩
  have hle := (speed i (tail x)).trans (poly_mono π
    (Nat.add_le_add (Nat.le_succ _) (tail_bits _)))
  exact (code_le _ _ hle).trans (hσ ⟨i,x⟩)

end EllipsoidCut.Grid.Homogeneous
