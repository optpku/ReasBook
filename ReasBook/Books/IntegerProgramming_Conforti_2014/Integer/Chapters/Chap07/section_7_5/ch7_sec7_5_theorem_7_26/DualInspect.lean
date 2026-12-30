/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.DualBounded

/-! Uniformly charged bounded search, retaining the actual terminal
ellipsoid together with the proof that it contains the entire section. -/
namespace EllipsoidCut.Grid.DualLevel
open EncodingSize FixedQuery
open scoped Matrix
variable {ι : Type*} {dim len : ι → ℕ} {T : ∀ i, Set (V (dim i))}

theorem inspections (h : IsWellDescribedFamily len dim T)
    (p : ∀ i, Opaque.Source (dim i)) (ok : ∀ i q, Separates (T i) q ((p i).ask q).1)
    (π : Polynomial ℕ) (speed : ∀ i q, ((p i).ask q).2 ≤ π.eval (len i+rationalVector q)) :
    ∃ K d : ℕ, ∃ r : Parameters, ∃ σ : Polynomial ℕ, ∀ i, 1 < dim i →
      let H := bound K d (len i)
      let t := inspect r K d (len i) (p i)
      Sound (T i) t.1 ∧ (∀ y, t.1 = .hit y → rationalVector y ≤ t.2) ∧
      t.2 ≤ σ.eval (len i) ∧ Detail (T i) r H (len i) t.1 ∧
      ((Truncate.region (T i) H).Nonempty ↔ (T i).Nonempty) := by
  obtain ⟨K,d,hs⟩ := Truncate.family_radius h
  obtain ⟨_,ha⟩ := (isWellDescribedFamily_iff _ _ _).mp h
  have l : Rate len len := Rate.small fun _ => le_rfl
  have H := l.maj K d
  have hr := Truncate.region_family h H
  let g := fun i => Opaque.wrap (bound K d (len i)) (p i).code
  obtain ⟨b,hb⟩ := Opaque.wrap_rate (fun i => (ha i).1) H (fun i => (p i).code) π speed
  obtain ⟨r,v,hv⟩ := Reduce.uniform hr g (fun i => Opaque.wrap_ok _ _ (ok i)) b hb
  have w := l.eval v
  have z := (((Rate.const len (K+d)).add l).add H).add (Rate.const len 4)
  obtain ⟨σ,hσ⟩ := ((((Rate.const len (d+16)).mul (z.pow 2)).add w).add (Rate.const len 3)).add w
  refine ⟨K,d,r,σ,fun i hn => ?_⟩
  obtain ⟨ht,hy,hd,hc⟩ := inspect_ok r K d (len i) (p i) (hs i)
    (hv i hn (Truncate.bounded _ _)).2
  exact ⟨ht,hy,hc.trans (hσ i),hd,fun ⟨x,hx⟩ => ⟨x,hx.1⟩,(hs i).nonempty⟩

def trial {n : ℕ} (r : Parameters) (k e K d L : ℕ)
    (p : Support.Solver (n+1)) (q : Vec (n+1)) (s : Side) :=
  inspect r K d (L+rationalVector q+1) (oracle q (exponent k e n L (rationalVector q)) s p)

def attempt {n : ℕ} (r : Parameters) (k e K d L : ℕ)
    (p : Support.Solver (n+1)) (q : Vec (n+1)) :=
  search k e L q (trial r k e K d L p q)

theorem reduction {P : ∀ i, Set (V (dim i+1))}
    (h : IsWellDescribedFamily len (fun i => dim i+1) P)
    (hn : ∀ i, 1 < dim i) (hne : ∀ i, (P i).Nonempty)
    (p : ∀ i, Support.Solver (dim i+1))
    (ok : ∀ i q, Support.Valid (P i) q ((p i).ask q).1)
    (π : Polynomial ℕ) (speed : ∀ i q, (p i).cost q ≤ π.eval (len i+rationalVector q)) :
    ∃ k e K d : ℕ, ∃ r : Parameters, ∃ σ : Polynomial ℕ, ∀ i q,
      let L := len i+rationalVector q+1
      let D := exponent k e (dim i) (len i) (rationalVector q)
      let B := fun s => Truncate.region (slice (P i) q D s) (bound K d L)
      let u := trial r k e K d (len i) (p i) q
      let z := attempt r k e K d (len i) (p i) q
      (realVec q ∉ P i ↔ ∃ s, (B s).Nonempty) ∧
      (∀ a, z.1 = some a → Separates (P i) q a) ∧
      ((∀ s, Closed (u s).1) → z.1 ≠ none) ∧ z.2 ≤ σ.eval (len i+rationalVector q) ∧
      ∀ s, Sound (slice (P i) q D s) (u s).1 ∧
        Detail (slice (P i) q D s) r (bound K d L) L (u s).1 := by
  obtain ⟨_,hw⟩ := (isWellDescribedFamily_iff _ _ _).mp h
  obtain ⟨k,e,b,hs,ht,hp⟩ := requests h hne p ok π speed
  obtain ⟨K,d,r,v,hv⟩ := inspections ht (fun j => j.program len k e p)
    (fun j q => (hp j q).1) b (fun j q => (hp j q).2)
  let t := fun j : Request dim => inspect r K d (j.base len+1) (j.program len k e p)
  have spec (j : Request dim) := hv j (hn j.i)
  obtain ⟨σ,hσ⟩ := combined (c:=0) (len:=len) (P:=P) (k:=k) (e:=e)
    (fun i => (hw i).1) hs t v (fun j => ⟨(spec j).1,(spec j).2.1,(spec j).2.2.1⟩)
  refine ⟨k,e,K,d,r,σ,fun i q => ?_⟩
  obtain ⟨ha,hb,hc⟩ := hσ i q
  exact ⟨(hs i q).trans (exists_congr fun s => (spec ⟨i,q,s⟩).2.2.2.2.symm),ha,hb,hc,
    fun s => ⟨(spec ⟨i,q,s⟩).1,(spec ⟨i,q,s⟩).2.2.2.1⟩⟩

end EllipsoidCut.Grid.DualLevel
