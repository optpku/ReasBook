/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.OpaqueDirection

/-! The first bounded call returns both the primal candidate and an
anchor for the recession oracle. Its cost bound holds on every input. -/
namespace EllipsoidCut.Grid.Opaque
open EncodingSize FixedQuery Homogeneous Truncate
open scoped Matrix
variable {n m : ℕ}

structure Primal where
  K : ℕ
  e : ℕ
  r : Parameters

def Primal.height (s : Primal) (L : ℕ) := major s.K s.e L+1

def primal (s : Primal) (L : ℕ) (p : Source n) (c : Vec n) :=
  let z := Callback.convertPlan s.r L (wrap (s.height L) p.code) c
  (z.1,directionCost s.K s.e L+z.2)

lemma primal_size {s : Primal} {L : ℕ} {p : Source n} {x c : Vec n} {v : ℚ}
    (h : (primal s L p c).1 = some (x,v)) :
    rationalVector x+rational v ≤ (primal s L p c).2 := by
  simp only [primal] at h ⊢
  exact (Callback.conversion_size h).trans (Nat.le_add_left _ _)

lemma raw (hn : 1 < n) (r : Parameters) (L : ℕ) (p : Callback.Code n)
    (π : Polynomial ℕ) (speed : ∀ q, (p.run q).2 ≤ π.eval (L+rationalVector q)) (c : Vec n) :
    ((Callback.convertPlan r L p c).2 ≤ fullCost r π n L (rationalVector c)) ∧
    ((∀ q, Separates ∅ q (Callback.oracle p q)) → (Callback.convertPlan r L p c).1 = none) := by
  let H := r.vertex n L
  let B := n+H
  let b := r.radius n L
  let Q := queryLimit n B b H (rationalVector c)
  obtain ⟨he,hc⟩ := Callback.batch_spec hn B b H p c (U:=π.eval (L+Q))
    (fun q hq => (speed q).trans (poly_mono π (Nat.add_le_add_left hq _)))
  exact ⟨Nat.add_le_add_left hc _,fun hs => he.trans (empty_opt hn _ _ _ _ hs _)⟩

theorem uniform_primal {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i))}
    (h : IsWellDescribedFamily len dim P) (p : ∀ i, Source (dim i))
    (ok : ∀ i q, Separates (P i) q ((p i).ask q).1)
    (π : Polynomial ℕ) (speed : ∀ i q, ((p i).ask q).2 ≤ π.eval (len i+rationalVector q)) :
    ∃ s : Primal, ∃ σ : Polynomial ℕ, ∀ i,
      Sufficient (P i) (s.height (len i)) ∧ ∀ c : Vec (dim i), 1 < dim i →
      let z := primal s (len i) (p i) c
      z.2 ≤ σ.eval (len i+rationalVector c) ∧ (P i = ∅ → z.1 = none) ∧
      ((interior (P i)).Nonempty → ∃ x, z.1 = some (x,c ⬝ᵥ x) ∧
        Optimizes (Truncate.region (P i) (s.height (len i))) c (.vertex x)) := by
  obtain ⟨K,e,hr⟩ := family_radius h
  obtain ⟨_,hw⟩ := (isWellDescribedFamily_iff _ _ _).mp h
  have hd (i) := (hw i).1
  have hl : Rate len len := Rate.small fun _ => le_rfl
  have hh := (hl.maj K e).add (Rate.const len 1)
  let H := fun i => major K e (len i)+1
  let f := fun i => wrap (H i) (p i).code
  obtain ⟨u,hu⟩ := wrap_rate hd hh (fun i => (p i).code) π speed
  have hs (i) (q) : Separates (Truncate.region (P i) (H i)) q (Callback.oracle (f i) q) :=
    wrap_ok _ _ (ok i) q
  obtain ⟨r,_,ha⟩ := Callback.coded_optimization (Truncate.region_family h hh) f hs u hu
  obtain ⟨v,hv⟩ := full_polynomial (ι:=Σ i, Vec (dim i)) r u (dim:=fun z => dim z.1)
    (len:=fun z => len z.1) (bits:=fun z => rationalVector z.2) (fun z => hd z.1)
  have w := (((Rate.const len (K+e)).add hl).add (hl.maj K e)).add (Rate.const len 8)
  obtain ⟨a,hb⟩ := (hl.add ((Rate.const len (e+32)).mul (w.pow 2))).add (Rate.const len 4)
  refine ⟨⟨K,e,r⟩,a+v,fun i => ⟨enlarge (hr i),fun c hn => ?_⟩⟩
  obtain ⟨hc,he⟩ := raw hn r _ (f i) u (hu i) c
  rw [Polynomial.eval_add]
  refine ⟨Nat.add_le_add ((hb i).trans (poly_mono a (Nat.le_add_right _ _)))
    (hc.trans (hv ⟨i,c⟩)),fun hp => ?_,fun hi => ?_⟩
  · apply he
    have hh' : Truncate.region (P i) (H i) = ∅ := by ext; simp [hp,Truncate.region]
    exact hh' ▸ hs i
  · obtain ⟨_,m,A,b,eq,_⟩ := hw i
    have hconv : Convex ℝ (P i) := by rw [eq]; exact convex_polyhedron_le_set_local _ _
    obtain ⟨x,hx,ho,_⟩ := ha i hn (Truncate.bounded _ _) (full_region (hr i) hconv hi) c
    exact ⟨x,hx,ho⟩

end EllipsoidCut.Grid.Opaque
