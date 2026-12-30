/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.ObjectiveBounded

/-! Restrict the existing perspective separator to height zero. This
is a known coordinate of the homogeneous construction. No affine
equation about the input polyhedron is supplied. -/
namespace EllipsoidCut.Grid.Objective
open EncodingSize FixedQuery Opaque Truncate Eliminate
open scoped Matrix
variable {n : ℕ} {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i))}

def liftSource (p : Source n) (L : ℕ) (x : Vec n) : Source (n+1) where
  ask := (liftCode p L x).run
  writes := by
    intro u a b h
    simp only [liftCode,Opaque.query] at h ⊢
    split at h <;> rename_i he
    · rw [if_pos he]; cases h; dsimp only
      have h0 : rational 0 = 2 := by decide
      omega
    · rw [if_neg he]
      cases hg : (p.ask (probe L x u).1).1 <;> rw [hg] at h <;> try contradiction
      cases h
      dsimp only
      have h0 : rational 0 = 2 := by decide
      omega

def atZero (p : Source n) (L : ℕ) (x : Vec n) :=
  compile (DualLevel.pin n 0 .zero) (ShapePanel.clip 0 (liftSource p L x))

lemma zero_graph (x : V n) :
    embed (DualLevel.pin n 0 .zero) x = (Fin.cons 0 x : V (n+1)) := by
  let h := DualLevel.pin n 0 .zero
  let z : V (n+1) := Fin.cons 0 x
  have hv : h.Valid {z} := by
    refine ⟨by simp [h,DualLevel.pin,Reduce.axis],fun y hy => ?_⟩
    rw [Set.mem_singleton_iff] at hy
    subst y
    simpa [h,DualLevel.pin,DualLevel.mark,z] using Reduce.axis_dot 0 z
  have he : drop h.i z = x := by ext; simp [drop,h,DualLevel.pin,z]
  exact he ▸ (cover hv (x:=z) rfl)

lemma zero_region (P : Set (V n)) :
    reduced (DualLevel.pin n 0 .zero) (sectionP P) = Truncate.region (directions P) 0 := by
  ext z
  change embed _ z ∈ sectionP P ↔ _
  rw [zero_graph,zero_slice]

lemma directions_nonempty (P : Set (V n)) : (Truncate.region (directions P) 0).Nonempty :=
  ⟨0,fun z hz t _ => by simpa using hz,fun i => by simp⟩

theorem slice_family (h : IsWellDescribedFamily len dim P) (p : ∀ i, Source (dim i))
    (ok : ∀ i q, Separates (P i) q ((p i).ask q).1)
    (π : Polynomial ℕ) (speed : ∀ i q, ((p i).ask q).2 ≤ π.eval (len i+rationalVector q))
    (x : ∀ i, Vec (dim i)) (hx : ∀ i, realVec (x i) ∈ P i)
    (hX : Rate len (fun i => rationalVector (x i))) :
    ∃ A b : ℕ, ∃ s : Search, ∃ σ : Polynomial ℕ, ∀ i c,
      let z := bounded s (len i+1) (atZero (p i) (major A b (len i)) (x i)) c
      Solved (Truncate.region (directions (P i)) 0) c z.1 ∧
        z.2 ≤ σ.eval (len i+1+rationalVector c) := by
  obtain ⟨a,ha⟩ := (isWellDescribedFamily_iff _ _ _).mp h
  let A := a.eval 1
  let b := a.natDegree
  let L := fun i => len i+1
  let g := fun i => liftSource (p i) (major A b (len i)) (x i)
  have hd (i) := (ha i).1
  have hd' (i) : dim i ≤ L i := (hd i).trans (Nat.le_succ _)
  have hl : Rate len len := Rate.small fun _ => le_rfl
  obtain ⟨ρ,hρ⟩ := lift_rate hd (hl.maj A b) p π speed x hX
  obtain ⟨u,hu⟩ := wrap_rate (fun i => Nat.succ_le_succ (hd i)) (Rate.const L 0)
    (fun i => (g i).code) ρ hρ
  have ht := Truncate.region_family (Opaque.cone_family h (fun i => ⟨_,hx i⟩)) (Rate.const L 0)
  have hs (i) (q) : Separates (sectionP (P i)) q ((ShapePanel.clip 0 (g i)).ask q).1 := by
    obtain ⟨_,m,M,f,e,hM,hf⟩ := ha i
    rw [e]
    exact section_ok (fun j l => (hM j l).trans (major_le a _))
      (fun j => (hf j).trans (major_le a _)) (p i) (e ▸ ok i) (e ▸ hx i) q
  let f := fun i => DualLevel.pin (dim i) 0 .zero
  have hw := DualLevel.pin_rate (Rate.small hd') (Rate.const L 0) (fun _ => .zero)
  obtain ⟨v,hv⟩ := compiled_rate hd' f hw (fun i => ShapePanel.clip 0 (g i)) u hu
  have hj := reduced_family ht f hw
  have ho := fun i => compile_ok (f i) _ (hs i)
  obtain ⟨s,σ,hσ⟩ := bounded_family hj (fun i => atZero (p i) (major A b (len i)) (x i)) ho v hv
  refine ⟨A,b,s,σ,fun i c => ?_⟩
  rw [← zero_region]
  have hh : Bornology.IsBounded (reduced (f i) (sectionP (P i))) := by
    rw [show reduced (f i) _ = _ from zero_region (P i)]
    exact Truncate.bounded _ _
  exact hσ i hh c

end EllipsoidCut.Grid.Objective
