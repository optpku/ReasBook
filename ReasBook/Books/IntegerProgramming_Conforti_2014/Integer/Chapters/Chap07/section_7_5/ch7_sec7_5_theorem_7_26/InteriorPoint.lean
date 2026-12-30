/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.FindBasis

/-! Barycenter, output length and one uniform polynomial for Claim 1. -/
namespace EllipsoidCut.Grid.Frame
open EncodingSize FixedQuery
open scoped Matrix
variable {n : ℕ}

def average (v : Fin (n+1) → Vec n) (j : Fin n) :=
  Cell.dot (fun _ : Fin (n+1) => (Cell.natural (n+1)).recip) (fun i => Cell.read (v i j))

def mean (v : Fin (n+1) → Vec n) : Vec n × ℕ :=
  let a := Vector.ofFn (average v)
  (fun j => (a.get j).val,∑ j, put (a.get j))

lemma mean_eq (v : Fin (n+1) → Vec n) :
    realVec (mean v).1 = ((n+1:ℝ)⁻¹) • ∑ i, realVec (v i) := by
  ext j
  simp [realVec,mean,average,Cell.recip,Cell.natural,Cell.read,dotProduct,Finset.sum_apply,
    Finset.mul_sum]

lemma mean_mem {P : Set (V n)} (h : Convex ℝ P) {v : Fin (n+1) → Vec n}
    (hi : AffineIndependent ℝ (realVec ∘ v))
    (ht : affineSpan ℝ (Set.range (realVec ∘ v)) = ⊤)
    (hm : ∀ i, realVec (v i) ∈ P) : realVec (mean v).1 ∈ interior P := by
  let b : AffineBasis (Fin (n+1)) ℝ (V n) := ⟨_,hi,ht⟩
  have sub : Set.range b ⊆ P := by rintro _ ⟨i,rfl⟩; exact hm i
  have hc : Finset.univ.centroid ℝ b ∈ interior P :=
    interior_mono (convexHull_min sub h) b.centroid_mem_interior_convexHull
  rw [Finset.centroid_eq_centerMass _ Finset.univ_nonempty] at hc
  have hn : (n+1:ℝ) ≠ 0 := by positivity
  rw [mean_eq]
  simpa [Finset.centerMass,Finset.centroidWeights_eq_const,Finset.smul_sum,
    mul_inv_cancel₀ hn,b] using hc

def meanBits (n H : ℕ) := 2*((n+1)*(n+1+2+2)+(n+1)*H)+3

lemma mean_cost {v : Fin (n+1) → Vec n} {H : ℕ} (hv : ∀ i, rationalVector (v i) ≤ H) :
    rationalVector (mean v).1 ≤ (mean v).2 ∧
    (mean v).2 ≤ n*(Cell.cap (meanBits n H)+meanBits n H) := by
  simp only [mean,Vector.get_ofFn,rationalVector_eq_sum]
  refine ⟨Finset.sum_le_sum fun i _ => Nat.le_add_left _ _,sum_le fun j => put_le ?_⟩
  exact Cell.dot_safe (fun _ => (Cell.nat_safe (m:=n+1) (s:=n+1+2)
    (Nat.add_le_add_right (Nat.size_le.mpr Nat.lt_two_pow_self) _)).recip)
    (fun i => Cell.read_safe ((coord_bits _ j).trans (hv i)))

def find (r : Parameters) (L : ℕ) (p : Plan n) : Vec n × ℕ :=
  let b := basis (r.vertex n L) p
  let m := mean b.1
  (m.1,r.setup n L+b.2+m.2)

def findCost (π σ : Polynomial ℕ) (r : Parameters) (n L : ℕ) :=
  let H := r.vertex n L
  let C := σ.eval (systemBits n H)
  r.setup n L+basisCost π n L H C+n*(Cell.cap (meanBits n H)+meanBits n H)

lemma ask_rate {ι : Type*} {L d H C : ι → ℕ} (π : Polynomial ℕ)
    (hn : Rate L d) (hh : Rate L H) (hc : Rate L C) :
    Rate L (fun i => askCost π (d i) (L i) (H i) (C i)) := by
  have hl : Rate L L := Rate.small fun _ => le_rfl
  exact ((hn.batch (hn.add hh) (Rate.const L 0) hh hc (Rate.const L 0)).add
    ((hl.add (hn.weights hc (hn.add hh) hh)).eval π)).add hh

lemma find_rate {ι : Type*} {L d : ι → ℕ} (π σ : Polynomial ℕ) (r : Parameters)
    (h : ∀ i, d i ≤ L i) : Rate L (fun i => findCost π σ r (d i) (L i)) := by
  have hn : Rate L d := Rate.small h
  have hl : Rate L L := Rate.small fun _ => le_rfl
  have rows := hl.maj r.a r.d
  have hh := (hn.add rows).maj r.K r.e
  have hb := hn.inner rows hh
  have w := ((((((((hn.add hl).add (Rate.const L r.a)).add (Rate.const L r.d)).add
    (Rate.const L r.K)).add (Rate.const L r.e)).add rows).add hh).add hb).add (Rate.const L 8)
  have setup := hl.add ((Rate.const L (r.d+r.e+32)).mul (w.pow 2))
  have a := Rate.const L 1
  have b := Rate.const L 2
  have c := Rate.const L 3
  have e := Rate.const L 4
  have f := Rate.const L 15
  have hd := (e.mul ((hh.add hh).add b)).add f
  have hc := ((hn.mul (hn.mul (hd.add c))).add (hn.mul c)).eval σ
  have hp := (b.mul ((hn.mul hc).add (hn.mul hd))).add c
  have div := (b.mul ((hp.add hp).add b)).add c
  have entry := (e.mul ((hc.add ((b.mul (div.add hc)).add c)).add b)).add f
  have pivot := hn.mul ((((hn.add a).add hh)).add (hn.mul (entry.cap.add entry)))
  have ask := ask_rate π hn hh hc
  have sel := ((((ask.add ask).add hc).add (hp.cap.add hp)).add hh).add a
  have step := ((b.mul (hn.add a)).add sel).add pivot
  have initial := a.add (hn.mul (hh.add (hn.mul (hn.add e))))
  have base := (b.mul hn).add (ask_rate π hn hh (hn.mul b))
  have mb := (b.mul (((hn.add a).mul (((hn.add a).add b).add b)).add ((hn.add a).mul hh))).add c
  exact (setup.add (base.add (initial.add (hn.mul step)))).add (hn.mul (mb.cap.add mb))

theorem claim_one {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i))}
    (h : IsWellDescribedFamily len dim P)
    (s : ∀ i, LinearOptimizationSolver (P i)) (π : Polynomial ℕ)
    (speed : ∀ i q, ((s i).program.run q).2 ≤ π.eval (len i+rationalVector q)) :
    ∃ r : Parameters, ∃ p : Polynomial ℕ, ∀ i, Bornology.IsBounded (P i) →
      (interior (P i)).Nonempty →
      let z := find r (len i) (s i).program
      let v := (basis (r.vertex (dim i) (len i)) (s i).program).1
      AffineIndependent ℝ (realVec ∘ v) ∧ (∀ j, realVec (v j) ∈ P i) ∧
      realVec z.1 = ((dim i+1:ℝ)⁻¹) • ∑ j, realVec (v j) ∧
      realVec z.1 ∈ interior (P i) ∧ rationalVector z.1 ≤ z.2 ∧ z.2 ≤ p.eval (len i) := by
  obtain ⟨r,hr⟩ := family_parameters h
  obtain ⟨_,ht⟩ := (isWellDescribedFamily_iff len dim P).mp h
  obtain ⟨σ,hσ⟩ := row_bound
  obtain ⟨p,hp⟩ := find_rate π σ r (fun i => (ht i).1)
  refine ⟨r,p,fun i hb hi => ?_⟩
  let H := r.vertex (dim i) (len i)
  obtain ⟨ho,_,hg⟩ := hr i hb hi
  have hbody : Body (P i) H := by
    obtain ⟨_,m,A,b,eq,_⟩ := ht i
    refine ⟨?_,?_,hi,ho,hg⟩
    · rw [eq]; exact compact_matrix _ _ (eq ▸ hb)
    · rw [eq]; exact convex_polyhedron_le_set_local _ _
  have rows : RowsSmall (P i) H (σ.eval (systemBits (dim i) H)) :=
    fun hv hx => hσ hv hx
  obtain ⟨h1,h2,h3,h4⟩ := basis_spec hbody (s i) π (speed i) rows
  obtain ⟨hm,hw⟩ := mean_cost (fun j => (h3 j).2)
  exact ⟨h1,fun j => (h3 j).1,mean_eq _,mean_mem hbody.convex h1 h2 (fun j => (h3 j).1),
    hm.trans (Nat.le_add_left _ _),(Nat.add_le_add (Nat.add_le_add_left h4 _) hw).trans (hp i)⟩

end EllipsoidCut.Grid.Frame
