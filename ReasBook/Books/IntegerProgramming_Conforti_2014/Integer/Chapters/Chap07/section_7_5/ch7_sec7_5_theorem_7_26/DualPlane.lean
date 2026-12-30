/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.DualCombine

/-! Exact separation in the plane via one-dimensional sections. A singleton
of valid normals is found by the same rational reconstruction as an interval. -/
namespace EllipsoidCut.Grid.DualLevel
open EncodingSize FixedQuery Support
open scoped Matrix
variable {ι : Type*} {len : ι → ℕ} {P : ι → Set (V 2)}

def planar (k e K d L : ℕ) (p : Solver 2) (q : Vec 2) : Action 2 × ℕ :=
  let X := L+rationalVector q
  let D := exponent k e 1 L (rationalVector q)
  let z := search k e L q (fun s => lineTrial K d (X+1) (oracle q D s p))
  (z.1.getD .inside,z.2+1)

lemma resolve {n : ℕ} {a : Option (Action n)} {T : Set (V n)} {q : Vec n}
    (ok : ∀ b, a = some b → Separates T q b) (hn : a ≠ none) :
    Separates T q (a.getD .inside) := by
  cases a with
  | none => contradiction
  | some b => exact ok b rfl

theorem planar_nonempty (h : IsWellDescribedFamily len (fun _ => 2) P)
    (hne : ∀ i, (P i).Nonempty) (p : ι → Solver 2)
    (ok : ∀ i q, Valid (P i) q ((p i).ask q).1)
    (π : Polynomial ℕ) (speed : ∀ i q, (p i).cost q ≤ π.eval (len i+rationalVector q)) :
    ∃ k e K d : ℕ, ∃ σ : Polynomial ℕ, ∀ i q,
      Separates (P i) q (planar k e K d (len i) (p i) q).1 ∧
      (planar k e K d (len i) (p i) q).2 ≤ σ.eval (len i+rationalVector q) := by
  obtain ⟨_,hw⟩ := (isWellDescribedFamily_iff _ _ _).mp h
  obtain ⟨k,e,b,hs,ht,hp⟩ := requests (dim:=fun _ => 1) h hne p ok π speed
  let J := Request (fun _ : ι => 1)
  let F := fun r : J => r.program len k e p
  obtain ⟨K,d,u,hu⟩ := LineQuery.uniform ht F (fun r x => (hp r x).1) b (fun r x => (hp r x).2)
  let t := fun r : J => lineTrial K d (r.base len+1) (F r)
  have spec (r : J) := lineTrial_ok K d (r.base len+1) (F r) (hu r 0).1 (hu r 0).2
  obtain ⟨v,hv⟩ := combined (dim:=fun _ => 1) (c:=rationalVector (0:Vec 1))
    (len:=len) (P:=P) (k:=k) (e:=e) (fun i => (hw i).1) hs t (u+3)
    (fun r => ⟨(spec r).1,(spec r).2.1,by
      rw [Polynomial.eval_add,Polynomial.eval_ofNat]
      exact (spec r).2.2.1⟩)
  refine ⟨k,e,K,d,v+1,fun i q => ?_⟩
  obtain ⟨ha,hb,hc⟩ := hv i q
  have hh := resolve ha (hb fun s => (spec ⟨i,q,s⟩).2.2.2)
  rw [Polynomial.eval_add,Polynomial.eval_one]
  exact ⟨hh,Nat.add_le_add_right hc 1⟩

end EllipsoidCut.Grid.DualLevel
