/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.DualFamily

/-! Uniform sections for an entire family. Side and q are program data,
not advice about the instance. The sizes include the query coordinates. -/
namespace EllipsoidCut.Grid.DualLevel
open EncodingSize FixedQuery Homogeneous Eliminate Support
open scoped Matrix
variable {ι : Type*} {dim len : ι → ℕ} {P : ∀ i, Set (V (dim i+1))}

structure Request (dim : ι → ℕ) where
  i : ι
  q : Vec (dim i+1)
  s : Side

def Request.base (r : Request dim) (len : ι → ℕ) := len r.i+rationalVector r.q

def Request.D (r : Request dim) (len : ι → ℕ) (k e : ℕ) :=
  exponent k e (dim r.i) (len r.i) (rationalVector r.q)

def Request.body (r : Request dim) (len : ι → ℕ) (k e : ℕ) (P : ∀ i, Set (V (dim i+1))) :=
  slice (P r.i) r.q (r.D len k e) r.s

def Request.program (r : Request dim) (len : ι → ℕ) (k e : ℕ) (p : ∀ i, Solver (dim i+1)) :=
  oracle r.q (r.D len k e) r.s (p r.i)

lemma request_rate (k e : ℕ) (hd : ∀ i, dim i+1 ≤ len i) :
    Rate (fun r : Request dim => r.base len) (fun r => r.D len k e) := by
  let S := fun r : Request dim => r.base len
  have hl : Rate S (fun r => len r.i) := Rate.small fun _ => Nat.le_add_right _ _
  have hq : Rate S (fun r => rationalVector r.q) := Rate.small fun _ => Nat.le_add_left _ _
  have hn : Rate S (fun r => dim r.i+1) :=
    Rate.small fun r => (hd r.i).trans (Nat.le_add_right _ _)
  exact span_rate hn (hl.maj k e) hq

theorem requests (h : IsWellDescribedFamily len (fun i => dim i+1) P)
    (hne : ∀ i, (P i).Nonempty) (p : ∀ i, Solver (dim i+1))
    (ok : ∀ i u, Valid (P i) u ((p i).ask u).1)
    (π : Polynomial ℕ) (speed : ∀ i u, (p i).cost u ≤ π.eval (len i+rationalVector u)) :
    ∃ k e : ℕ, ∃ σ : Polynomial ℕ,
    (∀ i q, realVec q ∉ P i ↔ ∃ s, ((Request.mk i q s : Request dim).body len k e P).Nonempty) ∧
    IsWellDescribedFamily (fun r : Request dim => r.base len+1) (fun r => dim r.i)
      (fun r => r.body len k e P) ∧
    ∀ (r : Request dim) u,
      Separates (r.body len k e P) u ((r.program len k e p).ask u).1 ∧
      ((r.program len k e p).ask u).2 ≤ σ.eval (r.base len+1+rationalVector u) := by
  obtain ⟨a,ha⟩ := (isWellDescribedFamily_iff _ _ _).mp h
  let k := a.eval 1
  let e := a.natDegree
  have hd (i) := (ha i).1
  have hw : IsWellDescribedFamily (fun r : Request dim => r.base len) (fun r => dim r.i+1)
      (fun r => P r.i) := by
    refine (isWellDescribedFamily_iff _ _ _).mpr ⟨a,fun r => ?_⟩
    obtain ⟨hl,m,A,b,he,ha,hb⟩ := ha r.i
    have hu := poly_mono a (Nat.le_add_right (len r.i) (rationalVector r.q))
    exact ⟨hl.trans (Nat.le_add_right _ _),m,A,b,he,fun j l => (ha j l).trans hu,
      fun j => (hb j).trans hu⟩
  obtain ⟨ht,hf,b,hb⟩ := reduced_data (ι:=Request dim) (dim:=fun r => dim r.i) hw (fun r => hne r.i)
    (fun r => r.q) (fun _ => Nat.le_add_left _ _) (request_rate k e hd)
    (fun r => r.s) (fun r => p r.i) (fun r => ok r.i) π
    (fun r u => (speed r.i u).trans (poly_mono π (Nat.add_le_add_right (Nat.le_add_right _ _) _)))
  refine ⟨k,e,b,fun i q => ?_,ht,fun r u => ⟨hf r u,hb r u⟩⟩
  obtain ⟨_,m,A,b,he,hw,hv⟩ := ha i
  have hu := major_le a (len i)
  exact sections he (fun j l => (hw j l).trans hu) (fun j => (hv j).trans hu) q

end EllipsoidCut.Grid.DualLevel
