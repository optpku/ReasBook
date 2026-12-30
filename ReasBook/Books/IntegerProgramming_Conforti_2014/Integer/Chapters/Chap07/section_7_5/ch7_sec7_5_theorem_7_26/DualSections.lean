/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.DualLevel

/-! Three affine sections suffice, even with lineality. A violated row is
used solely to prove existence. No row or subspace is passed to the caller. -/
namespace EllipsoidCut.Grid.DualLevel
open EncodingSize FixedQuery Homogeneous Eliminate
open scoped Matrix
variable {n m : ℕ}

theorem sections {P : Set (V (n+1))} {A : Matrix (Fin m) (Fin (n+1)) ℚ} {b : Fin m → ℚ}
    {L : ℕ} (e : P = rational_matrix_polyhedron A b)
    (ha : ∀ i j, rational (A i j) ≤ L) (hb : ∀ i, rational (b i) ≤ L) (q : Vec (n+1)) :
    realVec q ∉ P ↔ ∃ s, (slice P q (spanBits (n+1) L (rationalVector q)) s).Nonempty := by
  constructor
  · intro h
    rw [e,mem_rational_matrix_polyhedron] at h
    obtain ⟨i,hi⟩ := not_forall.mp h
    have hi := lt_of_not_ge hi
    have hg := gap (ha i) (hb i) q hi
    let G := gapBits (n+1) L (rationalVector q)
    obtain ⟨r,hr,s,hs⟩ := scale G L (realVec (A i) 0) (abs_le_pow (ha i 0))
    have hp : 0 < (2:ℝ)^G := by positivity
    have h0 := hp.trans_le hr
    refine ⟨s,place (a:=r • realVec (A i)) (mem.mpr ?_) hs⟩
    intro x hx
    have hu : realVec (A i) ⬝ᵥ x ≤ (b i:ℝ) :=
      (mem_rational_matrix_polyhedron _ _ _).mp (e ▸ hx) i
    have hw := mul_le_mul hr (hg.trans (sub_le_sub_left hu _))
      (inv_pos.mpr hp).le h0.le
    rw [mul_inv_cancel₀ hp.ne',mul_sub] at hw
    rw [smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
    linarith only [hw]
  · rintro ⟨s,y,hy⟩ h
    have hw := mem.mp (show embed (pin n _ s) y ∈ normals P q from hy) _ h
    linarith only [hw]

def answer (q a : Vec n) : Action n × ℕ :=
  let z := (Cell.dot (Cell.read ∘ a) (Cell.read ∘ q)).sub (Cell.read 1)
  (.cut a z.val,rationalVector a+put z+2)

lemma answer_ok {P : Set (V n)} {q a : Vec n} (ha : realVec a ∈ normals P q) :
    Separates P q (answer q a).1 := by
  simp only [answer,Separates,Cell.sub_val,Cell.dot_val]
  change (∀ x ∈ P, realVec a ⬝ᵥ x ≤ ((a ⬝ᵥ q - 1:ℚ):ℝ)) ∧
    ((a ⬝ᵥ q - 1:ℚ):ℝ) < realVec a ⬝ᵥ realVec q
  rw [Rat.cast_sub,cast_dot,Rat.cast_one]
  exact ⟨fun x hx => le_sub_iff_add_le.mpr (mem.mp ha x hx),by linarith⟩

def restoreCut (q : Vec (n+1)) (D : ℕ) (s : Side) (y : Vec n) :=
  let a := extend (pin n D s) y
  let z := answer q a.1
  (z.1,a.2+z.2)

lemma restore_ok {P : Set (V (n+1))} {q : Vec (n+1)} {D : ℕ} {s : Side} {y : Vec n}
    (hy : realVec y ∈ slice P q D s) : Separates P q (restoreCut q D s y).1 := by
  apply answer_ok
  rw [extend_eq]
  exact hy

lemma section_family {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i))}
    (h : IsWellDescribedFamily len dim P) (hne : ∀ i, (P i).Nonempty) :
    IsWellDescribedFamily (fun i => len i+1) (fun i => dim i+1)
      (fun i => Replay.support (P i)) := by
  have hs := Truncate.region_family (Opaque.cone_family h hne)
    (Rate.const (fun i => len i+1) 0)
  obtain ⟨a,ha⟩ := family_generators hs
  obtain ⟨_,hd⟩ := (isWellDescribedFamily_iff _ _ _).mp h
  refine (isWellDescribedFamily_iff _ _ _).mpr ⟨a,fun i => ?_⟩
  obtain ⟨hl,m,A,b,e,_⟩ := hd i
  obtain ⟨k,v,hv,w,_⟩ := ha i (Truncate.bounded _ _)
  exact ⟨Nat.succ_le_succ hl,k,Matrix.of v,fun j => v j 0,Support.support_eq e (hne i) hv,
    fun j t => (coord_bits (v j) t).trans (w j),fun j => (coord_bits _ 0).trans (w j)⟩

end EllipsoidCut.Grid.DualLevel
