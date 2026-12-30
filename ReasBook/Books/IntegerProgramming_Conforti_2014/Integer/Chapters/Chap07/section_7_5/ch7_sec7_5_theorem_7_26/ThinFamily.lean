/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.ThinSearch

/-! Arbitrarily small terminal determinants at an explicit polynomial
bit cost. The same parameters control the short vertex description,
including on lower dimensional members. -/
namespace EllipsoidCut.Grid.Reduce
open EncodingSize FixedQuery
open scoped Matrix
variable {n m k : ℕ}

def Hull (P : Set (V n)) (H : ℕ) :=
  ∃ k : ℕ, ∃ v : Fin k → Vec n, P = convexHull ℝ (Set.range fun j => realVec (v j)) ∧
    ∀ j, rationalVector (v j) ≤ H

def Precision (r : Parameters) (n L : ℕ) :=
  r.radius n L+2*r.vertex n L+n+4

def locate (r : Parameters) (L : ℕ) (p : Callback.Code n) :=
  let B := n+r.vertex n L
  let b := Precision r n L
  let z := search B b p
  (z.1,r.setup n L+32*(B+b+n+8)^2+z.2)

def cost (r : Parameters) (π : Polynomial ℕ) (n L : ℕ) :=
  let B := n+r.vertex n L
  let b := Precision r n L
  let T := iterations n B b
  let Q := querySize n B T
  r.setup n L+32*(B+b+n+8)^2+(runCost n B T 0 (π.eval (L+Q))+(n+1)*Q)

lemma cost_rate {ι : Type*} {L d : ι → ℕ} (r : Parameters) (π : Polynomial ℕ)
    (hd : ∀ i, d i ≤ L i) : Rate L (fun i => cost r π (d i) (L i)) := by
  have n : Rate L d := Rate.small hd
  have l : Rate L L := Rate.small fun _ => le_rfl
  have rows := l.maj r.a r.d
  have h := (n.add rows).maj r.K r.e
  have B := n.add h
  have u := n.inner rows h
  have a := Rate.const L 1
  have f := Rate.const L 4
  have j := Rate.const L 8
  have b := ((u.add ((Rate.const L 2).mul h)).add n).add f
  have t := (((f.mul n).mul (n.add a)).mul (B.add b)).add a
  have q := n.mul (n.store B t)
  have w := ((((((((n.add l).add (Rate.const L r.a)).add (Rate.const L r.d)).add
    (Rate.const L r.K)).add (Rate.const L r.e)).add rows).add h).add u).add j
  have setup := l.add ((Rate.const L (r.d+r.e+32)).mul (w.pow 2))
  have z := (Rate.const L 32).mul ((((B.add b).add n).add j).pow 2)
  exact (setup.add z).add ((n.loop B t (Rate.const L 0) ((l.add q).eval π)).add ((n.add a).mul q))

lemma thin_not_full {E : State n} {P : Set (V n)} {B b r : ℕ}
    (hle : r ≤ b) (hv : Valid P B b (.thin E))
    (h : (interior P).Nonempty → ∃ z, ball z ((2^r)⁻¹) ⊆ P) : interior P = ∅ := by
  apply Set.not_nonempty_iff_eq_empty.mp
  intro hi
  obtain ⟨z,hz⟩ := h hi
  have he := det_lower hv.2.1.pos (hz.trans hv.1)
  apply hv.2.2.not_ge
  apply le_trans _ he
  have hi' : ((2:ℝ)^b)⁻¹ ≤ ((2:ℝ)^r)⁻¹ := by
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hle)
  exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (by positivity) hi' 2) n

theorem uniform {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i))}
    (h : IsWellDescribedFamily len dim P) (p : ∀ i, Callback.Code (dim i))
    (ok : ∀ i q, Separates (P i) q (Callback.oracle (p i) q)) (π : Polynomial ℕ)
    (speed : ∀ i q, ((p i).run q).2 ≤ π.eval (len i+rationalVector q)) :
    ∃ r : Parameters, ∃ σ : Polynomial ℕ, ∀ i, 1 < dim i → Bornology.IsBounded (P i) →
      let H := r.vertex (dim i) (len i)
      let z := locate r (len i) (p i)
      Hull (P i) H ∧ Valid (P i) (dim i+H) (Precision r (dim i) (len i)) z.1 ∧
      (∀ E, z.1 = .thin E → interior (P i) = ∅) ∧ z.2 ≤ σ.eval (len i) := by
  obtain ⟨a,ha⟩ := (isWellDescribedFamily_iff _ _ _).mp h
  obtain ⟨K,e,hv⟩ := uniform_vertices
  let r : Parameters := ⟨a.eval 1,a.natDegree,K,e⟩
  obtain ⟨σ,hσ⟩ := cost_rate r π (fun i => (ha i).1)
  refine ⟨r,σ,fun i hn hb => ?_⟩
  obtain ⟨_,m,A,b,hP,hw,hh⟩ := ha i
  have hl := major_le a (len i)
  have hA := fun j k => (hw j k).trans hl
  have hd := fun j => (hh j).trans hl
  obtain ⟨k,v,eq,w,hk⟩ := hv A b _ hA hd (hP ▸ hb)
  let H := r.vertex (dim i) (len i)
  let B := dim i+H
  let t := Precision r (dim i) (len i)
  let Q := querySize (dim i) B (iterations (dim i) B t)
  have he := hP.trans eq
  obtain ⟨hs,hc⟩ := search_spec hn (p i) (ok i) (B:=B) (b:=t) (U:=π.eval (len i+Q))
    (fun q hq => (speed i q).trans (poly_mono π (Nat.add_le_add_left hq _))) (outer he w)
  refine ⟨⟨k,v,he,w⟩,hs,fun E hE => ?_,(Nat.add_le_add_left hc _).trans (hσ i)⟩
  change (search B t (p i)).1 = .thin E at hE
  rw [hE] at hs
  apply thin_not_full (r:=r.radius (dim i) (len i)) (by unfold t Precision; omega) hs
  rw [hP]
  exact inner hA hd eq w hk

end EllipsoidCut.Grid.Reduce
