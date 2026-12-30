/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.ThinCost

/-! Test the coordinate directions without any external direction data.
The unsuccessful branch retains the enclosing ellipsoid, and asserts
only that all coordinate tests failed. -/
namespace EllipsoidCut.Grid.Reduce
open EncodingSize FixedQuery
open scoped Matrix
variable {n m k : ℕ}

def axis (i : Fin n) : Vec n := Pi.single i 1

lemma axis_small (i j : Fin n) : rational (axis i j) ≤ 3 := by
  simp only [axis,Pi.single_apply]
  split <;> decide

lemma axis_int (i : Fin n) : clears 1 (axis i) := by
  intro j
  refine ⟨if j = i then 1 else 0,?_⟩
  by_cases h : j = i <;> simp [axis,Pi.single_apply,h]

lemma axis_dot (i : Fin n) (x : V n) : realVec (axis i) ⬝ᵥ x = x i := by
  have he : realVec (axis i) = Pi.single i 1 := by
    ext j
    by_cases h : j = i <;> simp [realVec,axis,Pi.single_apply,h]
  simp [he,dotProduct,Pi.single_apply]

def sweep (E : State n) (H : ℕ) : List (Fin n) → Option (Fin n × Option ℚ) × ℕ
  | [] => (none,1)
  | i::l =>
    let z := check E H (axis i)
    let b := 8*(n+1)+z.2
    match z.1 with
    | some v => (some (i,v),b)
    | none =>
      let y := sweep E H l
      (y.1,b+y.2)

def Inspected (P : Set (V n)) (E : State n) (H : ℕ) (l : List (Fin n)) :
    Option (Fin n × Option ℚ) → Prop
  | none => ∀ i ∈ l, ¬ Narrow E H (axis i)
  | some (_,none) => P = ∅
  | some (i,some b) => i ∈ l ∧ Narrow E H (axis i) ∧ ∀ x ∈ P, x i = (b:ℝ)

def inspectCost (n s H : ℕ) := 8*(n+1)+checkCost n (s+3) H

lemma sweep_spec {P : Set (V n)} {E : State n} {H B t : ℕ}
    (hp : Hull P H) (hc : P ⊆ E.carrier) (hg : Good B t E) (l : List (Fin n)) :
    Inspected P E H l (sweep E H l).1 ∧
    (sweep E H l).2 ≤ l.length*inspectCost n (width n B t) H+1 := by
  induction l with
  | nil => simp [sweep,Inspected]
  | cons i l ih =>
    have he := check_ok hp hc (axis_int i)
    have hw := check_le (fun j => (hg.encoding.1 j).trans (Nat.le_add_right _ 3))
      (fun j k => (hg.encoding.2 j k).trans (Nat.le_add_right _ 3))
      (fun j => (axis_small i j).trans (Nat.le_add_left _ _)) H
    have hb : 8*(n+1)+(check E H (axis i)).2 ≤ inspectCost n (width n B t) H :=
      Nat.add_le_add_left hw _
    rw [sweep,List.length_cons,Nat.succ_mul l.length]
    cases e : (check E H (axis i)).1 <;> rw [e] at he
    case some a =>
      refine ⟨?_,by dsimp only; omega⟩
      cases a with
      | none => exact he.2
      | some b =>
        exact ⟨List.mem_cons_self,he.1,fun x hx => (axis_dot i x).symm.trans (he.2 _ hx)⟩
    case none =>
      obtain ⟨ho,ht⟩ := ih
      refine ⟨?_,by dsimp only; omega⟩
      dsimp only
      cases hy : (sweep E H l).1 <;> rw [hy] at ho
      case none =>
        intro j hj
        rcases List.mem_cons.mp hj with rfl|hj
        · exact he
        · exact ho j hj
      case some a =>
        obtain ⟨j,_|v⟩ := a
        · exact ho
        · exact ⟨List.mem_cons_of_mem _ ho.1,ho.2⟩

def inspect (r : Parameters) (L : ℕ) (p : Callback.Code n) :=
  let z := locate r L p
  match z.1 with
  | .thin E =>
    let y := sweep E (r.vertex n L) (List.finRange n)
    ((z.1,y.1),z.2+2+n*(n+1)+y.2)
  | _ => ((z.1,none),z.2+2)

def extra (r : Parameters) (n L : ℕ) :=
  let H := r.vertex n L
  let B := n+H
  let t := iterations n B (Precision r n L)
  2+n*(n+1)+(n*inspectCost n (width n B t) H+1)

lemma extra_rate {ι : Type*} {L d : ι → ℕ} (r : Parameters) (hd : ∀ i, d i ≤ L i) :
    Rate L (fun i => extra r (d i) (L i)) := by
  have n : Rate L d := Rate.small hd
  have l : Rate L L := Rate.small fun _ => le_rfl
  have rows := l.maj r.a r.d
  have h := (n.add rows).maj r.K r.e
  have B := n.add h
  have u := n.inner rows h
  have a := Rate.const L 1
  have f := Rate.const L 4
  have b := ((u.add ((Rate.const L 2).mul h)).add n).add f
  have t := (((f.mul n).mul (n.add a)).mul (B.add b)).add a
  have w := (n.store B t).add (Rate.const L 3)
  have c := ((Rate.const L 8).mul (n.add a)).add (rate n w h)
  exact ((Rate.const L 2).add (n.mul (n.add a))).add ((n.mul c).add a)

theorem family_inspect {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i))}
    (h : IsWellDescribedFamily len dim P) (p : ∀ i, LinearSeparationSolver (P i))
    (π : Polynomial ℕ) (speed : ∀ i q, ((p i).program.run q).2 ≤ π.eval (len i+rationalVector q)) :
    ∃ r : Parameters, ∃ σ : Polynomial ℕ, ∀ i, 1 < dim i → Bornology.IsBounded (P i) →
      let H := r.vertex (dim i) (len i)
      let z := inspect r (len i) (Opaque.direct (p i).program)
      Valid (P i) (dim i+H) (Precision r (dim i) (len i)) z.1.1 ∧
      (∀ E, z.1.1 = .thin E → interior (P i) = ∅ ∧
        Inspected (P i) E H (List.finRange (dim i)) z.1.2) ∧ z.2 ≤ σ.eval (len i) := by
  obtain ⟨_,hd⟩ := (isWellDescribedFamily_iff _ _ _).mp h
  obtain ⟨r,u,hu⟩ := uniform h (fun i => Opaque.direct (p i).program)
    (fun i q => ((p i).execution q).1) π speed
  obtain ⟨v,hv⟩ := extra_rate r (fun i => (hd i).1)
  refine ⟨r,u+v,fun i hn hb => ?_⟩
  obtain ⟨hp,hc,he,ht⟩ := hu i hn hb
  have hz := hv i
  dsimp only [extra] at hz
  simp only [inspect,Polynomial.eval_add]
  cases e : (locate r (len i) (Opaque.direct (p i).program)).1 <;> rw [e] at hc
  case thin E =>
    obtain ⟨ho,hw⟩ := sweep_spec hp hc.1 hc.2.1 (List.finRange (dim i))
    rw [List.length_finRange] at hw
    exact ⟨hc,fun F hf => by cases hf; exact ⟨he E e,ho⟩,by dsimp only; omega⟩
  all_goals exact ⟨hc,fun _ h => by contradiction,by dsimp only; omega⟩

end EllipsoidCut.Grid.Reduce
