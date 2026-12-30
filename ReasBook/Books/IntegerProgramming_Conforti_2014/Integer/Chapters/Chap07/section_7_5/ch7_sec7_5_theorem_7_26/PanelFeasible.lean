/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.PanelDescent

/-! Bounded feasibility in all dimensions. The length H is the uniform
vertex bound proved from well-description. It is not a description of
the affine hull, nor does the execution receive a witness. -/
namespace EllipsoidCut.Grid.ShapePanel
open EncodingSize FixedQuery Opaque
variable {n H L U : ℕ}

def feasible (H : ℕ) : {n : ℕ} → Source n → Answer n × ℕ
  | 0,p =>
    let z := p.ask 0
    (if Axis.inside z.1 then .yes 0 else .no,z.2+4)
  | n+1,p => descend H n p

def Decides (P : Set (V n)) : Answer n → Prop
  | .yes x => realVec x ∈ P
  | .no => P = ∅
  | .stuck => False

lemma Sound.decides {P : Set (V n)} {z : Answer n} (h : Sound P H z) : Decides P z := by
  cases z
  · exact h.1
  · exact h
  · exact h

lemma zero_spec {P : Set (V 0)} (p : Source 0) (ok : ∀ q, Separates P q (p.ask q).1) :
    Decides P (feasible H p).1 := by
  have ho := ok 0
  simp only [feasible]
  cases e : (p.ask 0).1 <;> rw [e] at ho
  case inside => exact ho
  case cut a b =>
    exact Set.eq_empty_of_forall_notMem fun x hx =>
      ho.2.not_ge (ho.1 _ ((show x = realVec 0 by ext i; exact Fin.elim0 i) ▸ hx))
  all_goals contradiction

noncomputable def invoice (α β ρ π : Polynomial ℕ) (n L H : ℕ) :=
  let S := α.eval (n+H)
  let K := growth n S
  let U := π.eval (L+n*unitsCost (S+n*K))
  let W := β.eval (n+H+(U+n*perCall ρ n S S U K))
  U+4+n*layer ρ n S W K

theorem feasible_ok {α β ρ : Polynomial ℕ} (ha : Geometry α) (hb : Work β) (hc : Arithmetic ρ)
    {P : Set (V n)} (hh : Reduce.Hull P H) (p : Source n)
    (ok : ∀ q, Separates P q (p.ask q).1) (π : Polynomial ℕ)
    (speed : ∀ q, (p.ask q).2 ≤ π.eval (L+rationalVector q)) :
    Decides P (feasible H p).1 ∧ (feasible H p).2 ≤ invoice α β ρ π n L H := by
  cases n with
  | zero =>
    refine ⟨zero_spec p ok,?_⟩
    simpa [invoice,feasible,rationalVector_eq_sum] using Nat.add_le_add_right (speed 0) 4
  | succ n =>
    let S := α.eval (n+1+H)
    let K := growth (n+1) S
    let U := π.eval (L+(n+1)*unitsCost (S+(n+1)*K))
    have hu : Limited (S+(n+1)*K) U U p := by
      intro q hq
      have h := (speed q).trans (poly_mono π (Nat.add_le_add_left hq.bits.1 _))
      exact ⟨h,fun a b e => row_height ((p.writes q e).trans h)⟩
    obtain ⟨hz,ht⟩ := descend_ok ha hb hc (S:=S) (K:=K) (U:=U) (N:=n+1) le_rfl le_rfl
      le_rfl n (j:=0) rfl hh p ok (by simpa only [zero_mul,add_zero] using hu)
    exact ⟨hz.decides,ht.trans (Nat.le_add_left _ _)⟩

lemma units_rate {ι : Type*} {L q : ι → ℕ} (h : Rate L q) :
    Rate L (fun i => unitsCost (q i)) :=
  (h.add ((Rate.const L 2).mul (h.add (Rate.const L 1)))).add (Rate.const L 1)

lemma invoice_rate {ι : Type*} {len d m h : ι → ℕ}
    (α β ρ π : Polynomial ℕ) (a : Rate len d) (b : Rate len m) (c : Rate len h) :
    Rate len (fun i => invoice α β ρ π (d i) (m i) (h i)) := by
  have f := Rate.const len 1
  have g := Rate.const len 2
  have j := Rate.const len 3
  have s := (a.add c).eval α
  have k := (((a.add f).mul ((g.mul ((s.add s).add g)).add j)).add a).add f
  have x := a.mul k
  have q := a.mul (units_rate (s.add x))
  have u := (b.add q).eval π
  have v := units_rate (u.add x)
  have r := a.add s
  have m := (((r.add q).eval ρ).add j).add ((r.add ((a.mul v).add v)).eval ρ)
  have w := ((a.add c).add (u.add (a.mul m))).eval β
  have y := ((r.add (a.mul (units_rate (w.add x)))).eval ρ).add g
  exact (u.add (Rate.const len 4)).add (a.mul (((w.add s).add g).add y))

end EllipsoidCut.Grid.ShapePanel
