/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.BatchCost

/-! A uniform bit reduction from a separator on the bounded,
full-dimensional members of a well-described family. -/
namespace EllipsoidCut.Grid
open EncodingSize Polynomial
open scoped Matrix

def Rate {ι : Type*} (s f : ι → ℕ) := ∃ p : Polynomial ℕ, ∀ i, f i ≤ p.eval (s i)

namespace Rate
variable {ι : Type*} {s f g : ι → ℕ}

theorem add (h : Rate s f) (k : Rate s g) : Rate s (fun i => f i+g i) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨p+q,fun i => by rw [eval_add]; exact Nat.add_le_add (hp i) (hq i)⟩

theorem mul (h : Rate s f) (k : Rate s g) : Rate s (fun i => f i*g i) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨p*q,fun i => by rw [eval_mul]; exact Nat.mul_le_mul (hp i) (hq i)⟩

theorem pow (h : Rate s f) (d : ℕ) : Rate s (fun i => f i^d) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p^d,fun i => by rw [eval_pow]; exact Nat.pow_le_pow_left (hp i) d⟩

theorem const (s : ι → ℕ) (k : ℕ) : Rate s (fun _ => k) := ⟨C k,by simp⟩
theorem small (h : ∀ i, f i ≤ s i) : Rate s f := ⟨X,fun i => by rw [eval_X]; exact h i⟩

theorem eval (h : Rate s f) (p : Polynomial ℕ) : Rate s (fun i => p.eval (f i)) := by
  obtain ⟨q,hq⟩ := h
  exact ⟨p.comp q,fun i => by rw [eval_comp]; exact poly_mono p (hq i)⟩

lemma maj (h : Rate s f) (K d : ℕ) : Rate s (fun i => major K d (f i)) :=
  (const s (K+1)).mul ((h.add (const s 1)).pow d)
lemma bits (h : Rate s f) : Rate s (fun i => QueryBits.bound (f i)) :=
  (const s 100).mul ((h.add (const s 3)).pow 4)
lemma cap (h : Rate s f) : Rate s (fun i => Cell.cap (f i)) := h.mul h.bits

variable {n B b H L T W U c : ι → ℕ}

lemma inner (hn : Rate s n) (hl : Rate s L) (hh : Rate s H) :
    Rate s (fun i => insideBits (n i) (L i) (H i)) := by
  have hc := (((const s 1).add hh).add hh).mul hn
  have hg := ((const s 4).mul ((hl.add (((const s 2).mul ((hn.mul hl).add hh)).add
      (const s 3))).add (const s 2))).add (const s 15)
  exact (hn.add hl).add (hc.add hg)

lemma weights (hn : Rate s n) (hc : Rate s c) (hB : Rate s B) (hh : Rate s H) :
    Rate s (fun i => weightBits (n i) (c i) (B i) (H i)) := by
  have scale := ((((hc.add hh).add hh).add hB).add (const s 2)).add (const s 1)
  exact hn.mul (((const s 2).mul (hc.add (hn.mul scale))).add (const s 1))

lemma steps (hn : Rate s n) (hB : Rate s B) (hb : Rate s b) (hh : Rate s H) (hw : Rate s W) :
    Rate s (fun i => rounds (n i) (B i) (b i) (H i) (W i)) := by
  have hp := ((const s 4).mul hn).mul (hn.add (const s 1))
  have hd := ((const s 2).mul (hw.add hh)).add (const s 3)
  have norm := ((const s 2).mul (hw.add hw)).add (const s 3)
  exact (hp.mul (hB.add (hb.add (((hB.add norm).add ((const s 2).mul hd)).add (const s 2))))).add
    (const s 1)

lemma den (hn : Rate s n) (ht : Rate s T) :
    Rate s (fun i => denominatorBits (n i) (T i)) := by
  have hp := ((const s 4).mul hn).mul (hn.add (const s 1))
  exact ((((const s 4).mul hn).mul hp).add ((const s 2).mul ht)).add (const s 1)

lemma store (hn : Rate s n) (hB : Rate s B) (ht : Rate s T) :
    Rate s (fun i => width (n i) (B i) (T i)) :=
  ((((const s 2).mul hB).add ((const s 4).mul ht)).add
      ((const s 2).mul (hn.den ht))).add (const s 1)

lemma loop (hn : Rate s n) (hB : Rate s B) (ht : Rate s T) (hc : Rate s c) (hu : Rate s U) :
    Rate s (fun i => runCost (n i) (B i) (T i) (c i) (U i)) := by
  have hp := ((const s 4).mul hn).mul (hn.add (const s 1))
  have hw := hn.store hB ht
  have hQ := hn.mul hw
  have hT := hn.den (ht.add (const s 1))
  have v := ((((hw.add (hc.add hu)).add hn).add ((const s 4).mul hp)).add hT).add (const s 5)
  have u := ((const s 2).mul ((hn.mul v).add (hn.mul v))).add (const s 3)
  have q := ((const s 2).mul ((hn.mul v).add (hn.mul u))).add (const s 3)
  have w := (const s 100000).mul (((v.add u).add q).add (const s 1))
  have step := (((const s 2).mul (v.pow 2)).add ((const s 6).mul v)).add
    ((hn.add (const s 1)).mul (hn.mul (w.cap.add w)))
  have len := ((const s 2).mul (hc.add hQ)).add (const s 3)
  have cmp := ((((const s 2).mul (hc.add hQ).bits).add
    ((const s 2).mul len).bits).add (const s 1)).add hQ
  have one := ((((((((const s 4).mul (ht.add (const s 1))).add hQ).add hu).add
    ((const s 2).mul hc)).add hQ).add hu).add step).add cmp
  have init := ((hn.mul ((const s 2).add (hn.mul (((const s 2).mul hB).add
    (const s 4))))).add ((const s 2).mul hB)).add (const s 1)
  exact init.add ((const s 1).add (ht.mul one))

lemma post {Q D : ι → ℕ} (hw : Rate s W) (hq : Rate s Q) (hd : Rate s D) :
    Rate s (fun i => postCost (W i) (Q i) (D i)) ∧
    Rate s (fun i => restoreWidth (stopWidth (W i) (Q i) (D i)) (D i)) := by
  have c1 := const s 1
  have c2 := const s 2
  have c3 := const s 3
  have c4 := const s 4
  have c15 := const s 15
  have d := (c2.mul hd).add c2
  have len := (c2.mul (hw.add hq)).add c3
  have den := (((c2.mul hd).add c1).add c1).add c2
  have v := (c4.mul (len.add ((c2.mul ((c3.add den).add c2)).add c3))).add c15
  have w := (c4.mul ((v.add ((v.add c1).add c2)).add c2)).add c15
  have depth := c2.mul (hd.add c2)
  have pair := (depth.add c1).mul (w.add c3)
  have div := (c2.mul (((pair.add c2).add (pair.add c2)).add c2)).add c3
  have res := (c4.mul (div.add ((v.add c1).add c2))).add c15
  have sh := (((v.add c2).pow 2).add (c3.mul (v.add c2))).add (c2.mul w.cap)
  have a := (c4.mul w).add (const s 6)
  have fw := (c4.mul (a.pow 2)).add ((const s 13).mul a)
  have b := (((w.add c1).add pair).add pair).add c4
  have bw := (b.pow 2).add ((const s 5).mul b)
  have cost := (sh.add (c1.add (depth.mul (fw.add bw)))).add ((c1.add res.cap).add res)
  exact ⟨((((hw.add hq).bits).add d).add v.cap).add cost,res⟩

theorem batch (hn : Rate s n) (hB : Rate s B) (hb : Rate s b) (hh : Rate s H)
    (hc : Rate s c) (hu : Rate s U) :
    Rate s (fun i => batchCost (n i) (B i) (b i) (H i) (c i) (U i)) := by
  have c1 := const s 1
  have c2 := const s 2
  have c3 := const s 3
  have c4 := const s 4
  have hw := hn.weights hc hB hh
  have ht := hn.steps hB hb hh hw
  have hq := hn.mul (hn.store hB ht)
  have hd := (c2.mul (hw.add hh)).add c3
  obtain ⟨hpost,res⟩ := hw.post hq hd
  have score := (c1.add (hn.loop hB ht hw hu)).add hpost
  have m := ((((hc.add hh).add hh).add hB).add c2).add c2
  have v := (((((((hn.add hB).add hb).add hh).add hc).add hw).add m).add ht).add (const s 8)
  have setup := ((((hn.add c1).mul (const s 32)).mul (v.pow 2)).add (hn.mul (v.pow 2))).add
    ((const s 6).mul v)
  have bump := (c4.mul (((c2.mul (m.add hw)).add c3).add c3)).add (const s 15)
  have obj := hc.add (hn.mul (hn.mul ((hn.add c1).add (bump.cap.add bump))))
  have coord := (c4.mul ((res.add ((c2.mul (m.add res)).add c3)).add c2)).add (const s 15)
  have out := ((hn.add c1).add (hn.mul (coord.cap.add coord))).add res
  exact (setup.add ((hn.add c1).mul (obj.add score))).add out

end Rate
end EllipsoidCut.Grid

namespace EllipsoidCut.Grid
open EncodingSize
open scoped Matrix
variable {n : ℕ}

/-- a,d bound the bit size of row entries in terms of input length.
K,e are the constants for small vertices. These four constants apply to
the entire input family. No row or vertex is passed to this converter. -/
structure Parameters where
  a : ℕ
  d : ℕ
  K : ℕ
  e : ℕ

def Parameters.rows (r : Parameters) (L : ℕ) := major r.a r.d L
def Parameters.vertex (r : Parameters) (n L : ℕ) := major r.K r.e (n+r.rows L)
def Parameters.radius (r : Parameters) (n L : ℕ) := insideBits n (r.rows L) (r.vertex n L)

/-- Scan the input, evaluate the two fixed powers, and prepare B,b,H.
The counters are padded to the widths for all intermediate integers. -/
def Parameters.setup (r : Parameters) (n L : ℕ) :=
  let w := n+L+r.a+r.d+r.K+r.e+r.rows L+r.vertex n L+r.radius n L+8
  L+(r.d+r.e+32)*w^2

def convertPlan (r : Parameters) (L : ℕ) (p : SeparationCode n) (c : Vec n) :=
  let H := r.vertex n L
  let z := batch (n+H) (r.radius n L) H p c
  (z.1,r.setup n L+z.2)

def fullCost (r : Parameters) (π : Polynomial ℕ) (n L C : ℕ) :=
  let H := r.vertex n L
  let B := n+H
  let b := r.radius n L
  let u := π.eval (L+queryLimit n B b H C)
  r.setup n L + batchCost n B b H C u

lemma full_polynomial {ι : Type*} (r : Parameters) (π : Polynomial ℕ)
    {dim len bits : ι → ℕ} (h : ∀ i, dim i ≤ len i) :
    Rate (fun i => len i+bits i) (fun i => fullCost r π (dim i) (len i) (bits i)) := by
  let S := fun i => len i+bits i
  have hn : Rate S dim := Rate.small fun i => (h i).trans (Nat.le_add_right _ _)
  have hl : Rate S len := Rate.small fun i => Nat.le_add_right _ _
  have hc : Rate S bits := Rate.small fun i => Nat.le_add_left _ _
  have rows := hl.maj r.a r.d
  have hh := (hn.add rows).maj r.K r.e
  have hB := hn.add hh
  have hb := hn.inner rows hh
  have hw := hn.weights hc hB hh
  have ht := hn.steps hB hb hh hw
  have hQ := hn.mul (hn.store hB ht)
  have hu := (hl.add hQ).eval π
  have w := ((((((((hn.add hl).add (Rate.const S r.a)).add (Rate.const S r.d)).add
    (Rate.const S r.K)).add (Rate.const S r.e)).add rows).add hh).add hb).add (Rate.const S 8)
  have setup := hl.add ((Rate.const S (r.d+r.e+32)).mul (w.pow 2))
  exact setup.add (hn.batch hB hb hh hc hu)

/-- For a family the radii and point description can be obtained uniformly
in the proof from Definition 7.24 alone. -/
theorem family_parameters {ι : Type*} {len dim : ι → ℕ}
    {P : ∀ i, Set (V (dim i))} (h : IsWellDescribedFamily len dim P) :
    ∃ r : Parameters, ∀ i, Bornology.IsBounded (P i) → (interior (P i)).Nonempty →
      let H := r.vertex (dim i) (len i)
      P i ⊆ ball 0 (2^(dim i+H)) ∧
      (∃ z, ball z ((2^r.radius (dim i) (len i))⁻¹) ⊆ P i) ∧
      ∃ m : ℕ, ∃ v : Fin m → Vec (dim i),
        P i = convexHull ℝ (Set.range fun j => FixedQuery.realVec (v j)) ∧
        ∀ j, rationalVector (v j) ≤ H := by
  obtain ⟨π,hπ⟩ := (isWellDescribedFamily_iff len dim P).mp h
  obtain ⟨K,e,hv⟩ := uniform_vertices
  refine ⟨⟨π.eval 1,π.natDegree,K,e⟩,fun i hb hi => ?_⟩
  obtain ⟨_,m,A,b,hP,ha,hb'⟩ := hπ i
  rw [hP] at hb hi ⊢
  have hl := major_le π (len i)
  have ha' := fun j k => (ha j k).trans hl
  have hd := fun j => (hb' j).trans hl
  obtain ⟨k,v,eq,hw,hk⟩ := hv A b _ ha' hd hb
  exact ⟨outer eq hw,inner ha' hd eq hw hk hi,k,v,eq,hw⟩

/-- Separation to exact optimization for bounded full-dimensional inputs
in dimension at least two. The premise bills the *actual* input separation
program under a single family polynomial. Neither the polynomial nor the
descriptions witnessing well-describedness are queried at runtime. -/
theorem coded_optimization {ι : Type*} {len dim : ι → ℕ}
    {P : ∀ i, Set (V (dim i))} (h : IsWellDescribedFamily len dim P)
    (solver : ∀ i, SeparationCode (dim i))
    (ok : ∀ i q, FixedQuery.Separates (P i) q (oracle (solver i) q)) (π : Polynomial ℕ)
    (speed : ∀ i q, ((solver i).run q).2 ≤ π.eval (len i + rationalVector q)) :
    ∃ r : Parameters, ∃ p : Polynomial ℕ, ∀ i, 1 < dim i → Bornology.IsBounded (P i) →
      (interior (P i)).Nonempty → ∀ c : Vec (dim i),
        ∃ x : Vec (dim i),
          (convertPlan r (len i) (solver i) c).1 = some (x,c ⬝ᵥ x) ∧
          FixedQuery.Optimizes (P i) c (.vertex x) ∧
          (convertPlan r (len i) (solver i) c).2 ≤ p.eval (len i+rationalVector c) := by
  obtain ⟨r,hr⟩ := family_parameters h
  obtain ⟨_,hh⟩ := (isWellDescribedFamily_iff len dim P).mp h
  let I := Σ i, Vec (dim i)
  obtain ⟨p,hp⟩ := full_polynomial (ι:=I) r π (dim:=fun i => dim i.1) (len:=fun i => len i.1)
    (bits:=fun i => rationalVector i.2) (fun i => (hh i.1).1)
  refine ⟨r,p,fun i hn hb hi c => ?_⟩
  let H := r.vertex (dim i) (len i)
  let B := dim i+H
  let b := r.radius (dim i) (len i)
  let Q := queryLimit (dim i) B b H (rationalVector c)
  obtain ⟨hout,⟨z,hz⟩,m,v,eq,hw⟩ := hr i hb hi
  obtain ⟨he,hc⟩ := batch_spec hn B b H (solver i) c (U:=π.eval (len i+Q))
    (fun q hq => (speed i q).trans (poly_mono π (Nat.add_le_add_left hq _)))
  obtain ⟨x,hx,ho⟩ := optimize_spec hn hout hz eq hw (oracle:=oracle (solver i))
    (ok i) c
  exact ⟨x,he.trans hx,ho,(Nat.add_le_add_left hc (r.setup (dim i) (len i))).trans (hp ⟨i,c⟩)⟩

theorem family_optimization {ι : Type*} {len dim : ι → ℕ}
    {P : ∀ i, Set (V (dim i))} (h : IsWellDescribedFamily len dim P)
    (solver : ∀ i, LinearSeparationSolver (P i)) (π : Polynomial ℕ)
    (speed : ∀ i q, ((solver i).program.run q).2 ≤ π.eval (len i + rationalVector q)) :
    ∃ r : Parameters, ∃ p : Polynomial ℕ, ∀ i, 1 < dim i → Bornology.IsBounded (P i) →
      (interior (P i)).Nonempty → ∀ c : Vec (dim i),
        ∃ x : Vec (dim i),
          (convertPlan r (len i) (.direct (solver i).program) c).1 = some (x,c ⬝ᵥ x) ∧
          FixedQuery.Optimizes (P i) c (.vertex x) ∧
          (convertPlan r (len i) (.direct (solver i).program) c).2 ≤ p.eval (len i+rationalVector c) := by
  exact coded_optimization h (fun i => .direct (solver i).program)
    (fun i q => ((solver i).execution q).1) π speed

end EllipsoidCut.Grid
