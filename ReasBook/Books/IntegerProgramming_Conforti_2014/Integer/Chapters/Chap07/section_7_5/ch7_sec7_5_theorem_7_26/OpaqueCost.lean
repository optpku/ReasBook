/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.OpaqueCall

/-! All charges for the separation callbacks, including the coordinate
scan, the finite recession probe and the returned inequality. -/
namespace EllipsoidCut.Grid.Opaque
open EncodingSize FixedQuery Homogeneous Truncate
open scoped Matrix
variable {n m : ℕ}

def cellSize (n L X Q : ℕ) :=
  4*(X+(2*(power n L X Q+3+Q)+3))+15+(2*(Q+Q+2)+3)

def probeCost (n L X Q : ℕ) :=
  let W := cellSize n L X Q
  n*(Cell.cap W+W)

lemma probe_safe (L : ℕ) (x : Vec n) (u : Vec (n+1)) (i : Fin n) :
    Cell.Safe (probeCell L x u i) (cellSize n L (rationalVector x) (rationalVector u)) := by
  have h := Cell.read_safe (coord_bits u i.succ)
  let E := power n L (rationalVector x) (rationalVector u)
  have ht := Cell.nat_safe (m:=2^E) (s:=E+3) (by rw [Nat.size_pow])
  unfold probeCell
  split
  · exact ((Cell.read_safe (coord_bits x i)).add (ht.mul h)).weaken (Nat.le_add_right _ _)
  · exact (h.div (Cell.read_safe (coord_bits u 0))).weaken (Nat.le_add_left _ _)

lemma probe_le (L : ℕ) (x : Vec n) (u : Vec (n+1)) :
    rationalVector (probe L x u).1 ≤ (probe L x u).2 ∧
    (probe L x u).2 ≤ probeCost n L (rationalVector x) (rationalVector u) := by
  simp only [probe,rationalVector_eq_sum,Vector.get_ofFn]
  exact ⟨Finset.sum_le_sum fun _ _ => Nat.le_add_left _ _,
    Frame.sum_le fun i => Frame.put_le (probe_safe L x u i)⟩

def price (n L X Q V : ℕ) :=
  prepare n L X Q+(n+1)*3+3+probeCost n L X Q+V+3+2*V+2

lemma query_le (p : Source n) (L : ℕ) (x : Vec n) (u : Vec (n+1)) {V : ℕ}
    (hv : (p.ask (probe L x u).1).2 ≤ V) :
    (query p L x u).2 ≤ price n L (rationalVector x) (rationalVector u) V := by
  have hw := (probe_le L x u).2
  simp only [query,price]
  split
  · have h : rationalVector (Slack.low n) ≤ (n+1)*3 := by
      apply vec_le
      simp only [Slack.low,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ,Pi.zero_apply]
      exact ⟨by decide,fun _ => by decide⟩
    dsimp only
    omega
  · cases he : (p.ask (probe L x u).1).1
    case cut a b =>
      have h := (p.writes _ he).trans hv
      have ht : rationalVector (normal a b) ≤ V := by
        rw [split_bits,show tail (normal a b) = a by ext; simp [normal,tail]]
        simp only [normal,Fin.cons_zero,Cell.neg_size]
        omega
      dsimp only
      omega
    all_goals dsimp only; omega

lemma wrap_rate {ι : Type*} {L d H : ι → ℕ} (hd : ∀ i, d i ≤ L i) (hh : Rate L H)
    (p : ∀ i, Callback.Code (d i)) (π : Polynomial ℕ)
    (speed : ∀ i q, ((p i).run q).2 ≤ π.eval (L i+rationalVector q)) :
    ∃ σ : Polynomial ℕ, ∀ i q,
      ((wrap (H i) (p i)).run q).2 ≤ σ.eval (L i+rationalVector q) := by
  let I := Σ i, Vec (d i)
  let S := fun z : I => L z.1+rationalVector z.2
  have n : Rate S (fun z => d z.1) := Rate.small fun z => (hd z.1).trans (Nat.le_add_right _ _)
  have h : Rate S (fun z => H z.1) := by
    obtain ⟨v,hv⟩ := hh
    exact ⟨v,fun z => (hv z.1).trans (poly_mono v (Nat.le_add_right _ _))⟩
  have q : Rate S (fun z => rationalVector z.2) := Rate.small fun _ => Nat.le_add_left _ _
  have u : Rate S S := Rate.small fun _ => le_rfl
  have a := Rate.const S 1
  have b := Rate.const S 2
  have t := Rate.const S 3
  have f := Rate.const S 25
  have w := (q.add (n.mul f)).add (h.add t)
  have row := ((w.bits.add (w.add ((b.mul w).add t)).bits).add a).add (a.add w)
  have init := ((n.add n).mul (((n.mul (n.add f)).add h).add (Rate.const S 8))).add b
  obtain ⟨σ,hσ⟩ := (init.add (((n.add n).mul row).add a)).add (u.eval π)
  exact ⟨σ,fun i y => (wrap_le _ _ _).trans
    ((Nat.add_le_add_left (speed i y) _).trans (hσ ⟨i,y⟩))⟩

lemma lift_rate {ι : Type*} {L d W : ι → ℕ} (hd : ∀ i, d i ≤ L i) (hw : Rate L W)
    (p : ∀ i, Source (d i)) (π : Polynomial ℕ)
    (speed : ∀ i q, ((p i).ask q).2 ≤ π.eval (L i+rationalVector q))
    (x : ∀ i, Vec (d i)) (hx : Rate L (fun i => rationalVector (x i))) :
    ∃ σ : Polynomial ℕ, ∀ i q,
      ((liftCode (p i) (W i) (x i)).run q).2 ≤ σ.eval (L i+1+rationalVector q) := by
  let I := Σ i, Vec (d i+1)
  let S := fun z : I => L z.1+1+rationalVector z.2
  have up {f : ι → ℕ} (h : Rate L f) : Rate S (fun z => f z.1) := by
    obtain ⟨a,ha⟩ := h
    exact ⟨a,fun z => (ha z.1).trans (poly_mono a ((Nat.le_succ _).trans (Nat.le_add_right _ _)))⟩
  have n := up (Rate.small hd)
  have w := up hw
  have X := up hx
  have l := up (f:=L) (Rate.small fun _ => le_rfl)
  have q : Rate S (fun z => rationalVector z.2) := Rate.small fun _ => Nat.le_add_left _ _
  have a := Rate.const S 1
  have b := Rate.const S 2
  have t := Rate.const S 3
  have f := Rate.const S 4
  have D := (b.mul ((((n.mul w).add w).add X).add q)).add t
  have E := (D.add D).add b
  have m := (((((n.add w).add X).add q).add E).add (Rate.const S 8))
  have init := ((((Rate.const S 32).mul (m.pow 2)).add (b.mul q)).add X).add f
  have z := (b.mul ((E.add t).add q)).add t
  have y := ((f.mul (X.add z)).add (Rate.const S 15)).add ((b.mul ((q.add q).add b)).add t)
  have R := n.mul (y.cap.add y)
  have V := (l.add R).eval π
  obtain ⟨σ,hσ⟩ := ((((((init.add ((n.add a).mul t)).add t).add R).add V).add t).add (b.mul V)).add b
  refine ⟨σ,fun i u => ?_⟩
  obtain ⟨hr,hs⟩ := probe_le (W i) (x i) u
  have hv := (speed i _).trans (poly_mono π (Nat.add_le_add_left (hr.trans hs) _))
  exact (query_le _ _ _ _ hv).trans (hσ ⟨i,u⟩)

end EllipsoidCut.Grid.Opaque
