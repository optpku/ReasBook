/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.SupportCost

/-! Uniform optimization-to-separation for pointed polyhedra using only
a callback with the book's unbounded answer. Handles emptiness and
dimension zero by asking for the zero objective. -/
namespace EllipsoidCut.Grid.Support
open EncodingSize FixedQuery Homogeneous Opaque
open Truncate (directions)
open scoped Matrix
variable {n m k : ℕ}

def separate (s : Parameters) (L : ℕ) (p : Solver n) (q : Vec n) : Action n × ℕ :=
  let z := Callback.convertPlan s (L+1) (callback p) (lift q)
  let w := L+2+rationalVector (lift q)+z.2
  match z.1 with
  | none => (.inside,w+1)
  | some (u,v) =>
    let b := extract u v
    (b.1,w+b.2)

theorem nonempty {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i))}
    (h : IsWellDescribedFamily len dim P) (hne : ∀ i, (P i).Nonempty)
    (p : ∀ i, Solver (dim i)) (ok : ∀ i q, Valid (P i) q ((p i).ask q).1)
    (π : Polynomial ℕ) (speed : ∀ i q, (p i).cost q ≤ π.eval (len i+rationalVector q)) :
    ∃ r : Parameters, ∃ σ : Polynomial ℕ, ∀ i, 0 < dim i → Pointed (P i) → ∀ q : Vec (dim i),
      Separates (P i) q (separate r (len i) (p i) q).1 ∧
      (separate r (len i) (p i) q).2 ≤ σ.eval (len i+rationalVector q) := by
  have ht := polar_description h hne
  have hy := Truncate.region_family (Opaque.cone_family h hne)
    (Rate.const (fun i => len i+1) 0)
  obtain ⟨_,hv⟩ := family_generators hy
  obtain ⟨_,hw⟩ := (isWellDescribedFamily_iff _ _ _).mp h
  obtain ⟨σ,hσ⟩ := callback_rate (fun i => (hw i).1) p π speed
  obtain ⟨r,ρ,hr⟩ := Callback.coded_optimization ht (fun i => callback (p i))
    (fun i => callback_ok _ (ok i)) σ hσ
  let I := Σ i, Vec (dim i)
  let S := fun z : I => len z.1+rationalVector z.2
  have hl : Rate S (fun z => len z.1) := Rate.small fun _ => Nat.le_add_right _ _
  have hq : Rate S (fun z => rationalVector z.2) := Rate.small fun _ => Nat.le_add_left _ _
  have a := Rate.const S 1
  have b := Rate.const S 2
  have c := Rate.const S (rational 1)
  have v := c.add hq
  have u := ((hl.add a).add v).eval ρ
  have w := ((Rate.const S 4).mul ((c.add u).add b)).add (Rate.const S 15)
  have cost := ((((c.add u).bits).add b).add u).add (w.cap.add w)
  obtain ⟨f,hf⟩ := (((hl.add b).add v).add u).add cost
  refine ⟨r,f,fun i hn hp q => ?_⟩
  obtain ⟨_,m,A,d,e,_⟩ := hw i
  obtain ⟨k,y,eq,_⟩ := hv i (Truncate.bounded _ _)
  obtain ⟨x,hx,ho,hc⟩ := hr i (Nat.succ_lt_succ hn) (Homogeneous.bounded _)
    (full e (hne i) hp eq) (lift q)
  have he := (Callback.conversion_size hx).trans hc
  have hb := extract_le he
  simp only [separate,hx]
  refine ⟨extract_ok e ho,?_⟩
  have hcost := Nat.add_le_add (Nat.add_le_add_left hc (len i+2+rationalVector (lift q))) hb
  rw [lift_bits] at hcost ⊢
  exact hcost.trans (hf ⟨i,q⟩)

def Reply.isEmpty : Reply n → Bool
  | .empty => true
  | _ => false

def dispatch (r : Parameters) (L : ℕ) (p : Solver n) (q : Vec n) : Action n × ℕ :=
  let z := p.ask 0
  let w := 6*n+10+(z.2+z.1.size)
  if z.1.isEmpty then (.cut 0 (-1),w)
  else if n = 0 then (.inside,w)
  else
    let b := separate r L p q
    (b.1,w+b.2)

lemma empty_iff {P : Set (V n)} (p : Solver n) (ok : ∀ q, Valid P q (p.ask q).1) :
    (p.ask 0).1.isEmpty = true ↔ P = ∅ := by
  have h := ok 0
  cases e : (p.ask 0).1 <;> rw [e] at h
  case empty => exact iff_of_true rfl h
  case point x => exact iff_of_false (by simp [Reply.isEmpty]) (Set.nonempty_iff_ne_empty.mp ⟨_,h.1⟩)
  case improve d => exact iff_of_false (by simp [Reply.isEmpty]) (Set.nonempty_iff_ne_empty.mp h.1)

theorem family_separation {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i))}
    (h : IsWellDescribedFamily len dim P) (p : ∀ i, Solver (dim i))
    (ok : ∀ i q, Valid (P i) q ((p i).ask q).1)
    (π : Polynomial ℕ) (speed : ∀ i q, (p i).cost q ≤ π.eval (len i+rationalVector q)) :
    ∃ r : Parameters, ∃ σ : Polynomial ℕ, ∀ i, P i = ∅ ∨ Pointed (P i) → ∀ q : Vec (dim i),
      Separates (P i) q (dispatch r (len i) (p i) q).1 ∧
      (dispatch r (len i) (p i) q).2 ≤ σ.eval (len i+rationalVector q) := by
  let J := {i : ι // (P i).Nonempty}
  obtain ⟨a,ha⟩ := (isWellDescribedFamily_iff _ _ _).mp h
  have hj : IsWellDescribedFamily (fun j : J => len j.val) (fun j => dim j.val)
      (fun j => P j.val) := (isWellDescribedFamily_iff _ _ _).mpr ⟨a,fun j => ha j.val⟩
  obtain ⟨r,u,hu⟩ := nonempty hj (fun j => j.property) (fun j => p j.val)
    (fun j => ok j.val) π (fun j => speed j.val)
  let X := (Polynomial.X : Polynomial ℕ)
  refine ⟨r,6*X+10+π.comp (X+2*X)+u,fun i hi q => ?_⟩
  have hd := (ha i).1
  have hz : rationalVector (0:Vec (dim i)) ≤ 2*dim i := by
    rw [Nat.mul_comm]
    exact vec_le fun _ => by change rational 0 ≤ 2; decide
  have hv := (speed i 0).trans (poly_mono π (show len i+rationalVector (0:Vec (dim i)) ≤
    len i+rationalVector q+2*(len i+rationalVector q) by omega))
  simp only [Solver.cost] at hv
  simp only [dispatch,empty_iff _ (ok i),X,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_comp,Polynomial.eval_X,Polynomial.eval_ofNat]
  split
  · rename_i he
    exact ⟨by simp [Separates,he,realVec,dotProduct],by omega⟩
  · rename_i he
    have hn := Set.nonempty_iff_ne_empty.mpr he
    split
    · rename_i h0
      obtain ⟨y,hy⟩ := hn
      have eq : realVec q = y := by funext j; have := j.isLt; omega
      exact ⟨show realVec q ∈ P i by rwa [eq],by omega⟩
    · rename_i h0
      obtain ⟨ha,hb⟩ := hu ⟨i,hn⟩ (Nat.pos_of_ne_zero h0) (hi.resolve_left he) q
      dsimp only at hb
      exact ⟨ha,by omega⟩

theorem tree_separation {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i))}
    (h : IsWellDescribedFamily len dim P) (p : ∀ i, Tree (dim i))
    (ok : ∀ i q, Valid (P i) q ((p i).eval q))
    (π : Polynomial ℕ) (speed : ∀ i q, (p i).solver.cost q ≤ π.eval (len i+rationalVector q)) :
    ∃ r : Parameters, ∃ σ : Polynomial ℕ, ∀ i, P i = ∅ ∨ Pointed (P i) → ∀ q : Vec (dim i),
      Separates (P i) q (dispatch r (len i) (p i).solver q).1 ∧
      (dispatch r (len i) (p i).solver q).2 ≤ σ.eval (len i+rationalVector q) :=
  family_separation h (fun i => (p i).solver)
    (fun i q => by change Valid (P i) q ((p i).run q).1; rw [Tree.correct]; exact ok i q) π speed

end EllipsoidCut.Grid.Support
