/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.ReturnCut

/-! Optimization to separation for bounded full-dimensional inputs.
The origin need not be feasible. All parameters are uniform in the family. -/
namespace EllipsoidCut.Grid.Frame
open EncodingSize FixedQuery
open scoped Matrix
variable {n : ℕ}

def bill (ρ σ : Polynomial ℕ) (n L Q : ℕ) :=
  let C := ρ.eval L
  let A := moveCost n Q C
  let U := σ.eval (L+A)
  C+A+U+finishCost n C U

lemma bill_rate {ι : Type*} {len dim bits : ι → ℕ} (ρ σ : Polynomial ℕ)
    (hd : ∀ i, dim i ≤ len i) :
    Rate (fun i => len i+bits i) (fun i => bill ρ σ (dim i) (len i) (bits i)) := by
  let S := fun i => len i+bits i
  have hn : Rate S dim := Rate.small fun i => (hd i).trans (Nat.le_add_right _ _)
  have hl : Rate S len := Rate.small fun _ => Nat.le_add_right _ _
  have hq : Rate S bits := Rate.small fun _ => Nat.le_add_left _ _
  have c := hl.eval ρ
  have a := move_rate hn hq c
  have u := (hl.add a).eval σ
  have t := Rate.const S (rational 1)
  have b := Rate.const S 2
  have w := ((Rate.const S 4).mul (t.add ((b.mul ((hn.mul u).add (hn.mul c))).add
    (Rate.const S 3)))).add (Rate.const S 15)
  exact ((c.add a).add u).add ((((t.add u).bits.add b).add u).add (w.cap.add w))

theorem translated_reverse {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i))}
    (h : IsWellDescribedFamily len dim P) (hb : ∀ i, Bornology.IsBounded (P i))
    (hi : ∀ i, (interior (P i)).Nonempty)
    (s : ∀ i, LinearOptimizationSolver (P i)) (π : Polynomial ℕ)
    (speed : ∀ i q, ((s i).program.run q).2 ≤ π.eval (len i+rationalVector q)) :
    ∃ r t : Parameters, ∃ p : Polynomial ℕ, ∀ i, 1 < dim i → ∀ q : Vec (dim i),
      Separates (P i) q (separate r t (len i) (s i).program q).1 ∧
      (separate r t (len i) (s i).program q).2 ≤ p.eval (len i+rationalVector q) := by
  obtain ⟨r,ρ,hr⟩ := claim_one h s π speed
  let c := fun i => (find r (len i) (s i).program).1
  let R := fun i => shifted (P i) (c i)
  have hz (i) : realVec (c i) ∈ interior (P i) := (hr i (hb i) (hi i)).2.2.2.1
  have hc (i) : rationalVector (c i) ≤ ρ.eval (len i) :=
    (hr i (hb i) (hi i)).2.2.2.2.1.trans (hr i (hb i) (hi i)).2.2.2.2.2
  have hR : IsWellDescribedFamily len dim R := shifted_family h c ρ hc
  obtain ⟨_,hw⟩ := (isWellDescribedFamily_iff len dim P).mp h
  have comp (i) : IsCompact (P i) := by
    obtain ⟨_,m,A,b,e,_⟩ := hw i
    rw [e]
    exact compact_matrix _ _ (e ▸ hb i)
  have hp (i) : is_polyhedron (R i) := by
    obtain ⟨_,m,A,b,e,_⟩ := ((isWellDescribedFamily_iff _ _ _).mp hR).choose_spec i
    exact is_polyhedron_iff.mpr ⟨m,A.map (Rat.castHom ℝ),fun j => (b j:ℝ),e⟩
  obtain ⟨hd,hi'⟩ := dual_family hR (fun i => (shifted_compact (c i) (comp i)).isBounded)
  obtain ⟨τ,ht⟩ := call_uniform c (fun i => (s i).program) (fun i => (hw i).1) ρ π hc speed
  obtain ⟨t,σ,hσ⟩ := Callback.coded_optimization hd (fun i => call (c i) (s i).program)
    (fun i => call_ok (comp i) ((hi i).mono interior_subset) (s i) (c i)) τ ht
  obtain ⟨p,hp'⟩ := bill_rate (ι:=Σ i, Vec (dim i)) (dim:=fun z => dim z.1)
    (len:=fun z => len z.1) (bits:=fun z => rationalVector z.2) ρ σ (fun z => (hw z.1).1)
  refine ⟨r,t,p,fun i hn q => ?_⟩
  have h0 := shifted_interior (hz i)
  obtain ⟨x,hx,ho,hu⟩ := hσ i hn (dual_bounded h0) ⟨0,hi' i⟩ (move q (c i)).1
  have hx' := Callback.conversion_size hx
  obtain ⟨hm,ha⟩ := move_le (x:=q) le_rfl (hc i)
  have hv := hu.trans (poly_mono σ (Nat.add_le_add_left (hm.trans ha) _))
  have hf := finish_le (hc i) (hx'.trans hv)
  have ht := (hr i (hb i) (hi i)).2.2.2.2.2
  have ok : Separates (P i) q (finish (c i) x ((move q (c i)).1 ⬝ᵥ x)).1 := by
    rw [move_val] at ho ⊢
    exact finish_ok (hp i) (interior_subset h0) ho
  unfold c at hx
  simp only [separate,hx]
  exact ⟨ok,(Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ht ha) hv) hf).trans (hp' ⟨i,q⟩)⟩

def dispatch (r t : Parameters) (L : ℕ) (p : Plan n) (q : Vec n) :=
  let a := if n ≤ 1 then line p q else separate r t L p q
  (a.1,n+2+a.2)

/-- No promise on other members of the family. Dimensions zero and one
also allow empty, unbounded and lower-dimensional inputs. -/
theorem family_reverse {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i))}
    (h : IsWellDescribedFamily len dim P)
    (s : ∀ i, LinearOptimizationSolver (P i)) (π : Polynomial ℕ)
    (speed : ∀ i q, ((s i).program.run q).2 ≤ π.eval (len i+rationalVector q)) :
    ∃ r t : Parameters, ∃ p : Polynomial ℕ, ∀ i,
      dim i ≤ 1 ∨ (Bornology.IsBounded (P i) ∧ (interior (P i)).Nonempty) →
      ∀ q : Vec (dim i),
      Separates (P i) q (dispatch r t (len i) (s i).program q).1 ∧
      (dispatch r t (len i) (s i).program q).2 ≤ p.eval (len i+rationalVector q) := by
  let J := {i : ι // Bornology.IsBounded (P i) ∧ (interior (P i)).Nonempty}
  obtain ⟨a,ha⟩ := (isWellDescribedFamily_iff _ _ _).mp h
  have hj : IsWellDescribedFamily (fun j : J => len j.val) (fun j => dim j.val)
      (fun j => P j.val) := (isWellDescribedFamily_iff _ _ _).mpr ⟨a,fun j => ha j.val⟩
  obtain ⟨r,t,u,hu⟩ := translated_reverse hj (fun j => j.property.1) (fun j => j.property.2)
    (fun j => s j.val) π (fun j => speed j.val)
  obtain ⟨v,hv⟩ := line_uniform h s π speed
  refine ⟨r,t,Polynomial.X+2+(v+u),fun i hi q => ?_⟩
  have hd := (ha i).1
  simp only [dispatch,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_ofNat]
  split
  · rename_i hn
    obtain ⟨ok,ht⟩ := hv i hn q
    exact ⟨ok,by omega⟩
  · rename_i hn
    obtain ⟨ok,ht⟩ := hu ⟨i,hi.resolve_left hn⟩ (lt_of_not_ge hn) q
    exact ⟨ok,Nat.add_le_add (by omega) (ht.trans (Nat.le_add_left _ _))⟩

end EllipsoidCut.Grid.Frame
