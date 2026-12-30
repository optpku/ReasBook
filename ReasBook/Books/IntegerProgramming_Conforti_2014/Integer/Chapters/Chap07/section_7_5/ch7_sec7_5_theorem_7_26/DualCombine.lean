/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.DualTrials

/-! Same-execution composition of the three slice searches. -/
namespace EllipsoidCut.Grid.DualLevel
open EncodingSize FixedQuery Support
open scoped Matrix
variable {ι : Type*} {dim len : ι → ℕ} {P : ∀ i, Set (V (dim i+1))} {n : ℕ}

def search (k e L : ℕ) (q : Vec (n+1)) (t : Side → Trial n × ℕ) :=
  collect k e L q (fun s => write q (exponent k e n L (rationalVector q)) s (t s))

set_option maxHeartbeats 550000 in
theorem combined {k e c : ℕ} (hd : ∀ i, dim i+1 ≤ len i)
    (hs : ∀ i q, realVec q ∉ P i ↔ ∃ s, ((Request.mk i q s : Request dim).body len k e P).Nonempty)
    (t : ∀ r : Request dim, Trial (dim r.i) × ℕ) (π : Polynomial ℕ)
    (ht : ∀ r, Sound (r.body len k e P) (t r).1 ∧
      (∀ y, (t r).1 = .hit y → rationalVector y ≤ (t r).2) ∧
      (t r).2 ≤ π.eval (r.base len+1+c)) :
    ∃ σ : Polynomial ℕ, ∀ i q,
      let u := fun s => t ⟨i,q,s⟩
      let z := search k e (len i) q u
      (∀ a, z.1 = some a → Separates (P i) q a) ∧
      ((∀ s, Closed (u s).1) → z.1 ≠ none) ∧
      z.2 ≤ σ.eval (len i+rationalVector q) := by
  obtain ⟨ρ,hρ⟩ := overhead hd k e π c
  let I := Σ i, Vec (dim i+1)
  obtain ⟨g,hg⟩ := charge_rate (Q:=fun z : I => rationalVector z.2) k e
    (dim:=fun z => dim z.1) (len:=fun z => len z.1) (fun z => hd z.1)
  refine ⟨g+ρ+ρ+ρ+6,fun i q => ?_⟩
  let D := exponent k e (dim i) (len i) (rationalVector q)
  let f := fun s => write q D s (t ⟨i,q,s⟩)
  have good (s) : Part (P i) q D s (f s).1 := write_ok (t:=t ⟨i,q,s⟩) (ht ⟨i,q,s⟩).1
  obtain ⟨ha,hb⟩ := collect_ok (D:=D) k e (len i) f (hs i q) good
  have hw (s) : (f s).2 ≤ ρ.eval (len i+rationalVector q) := by
    obtain ⟨_,hy,hc⟩ := ht ⟨i,q,s⟩
    exact (write_le (t:=t ⟨i,q,s⟩) (q:=q) (s:=s) (D:=D) hc hy).trans (hρ i q)
  refine ⟨ha,fun hl => hb fun s => finished (t:=t ⟨i,q,s⟩) q D s (hl s),?_⟩
  simp only [Polynomial.eval_add,Polynomial.eval_ofNat]
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (hg ⟨i,q⟩) (hw .zero)) (hw .plus)) (hw .minus)) _

def lineTrial (K e L : ℕ) (p : Opaque.Source 1) : Trial 1 × ℕ :=
  let z := LineQuery.run K e L p 0
  match z.1 with
  | .finite x _ => (.hit x,z.2+3)
  | _ => (.vacant,z.2+3)

lemma lineTrial_ok {T : Set (V 1)} (K e L : ℕ) (p : Opaque.Source 1) {W : ℕ}
    (h : Axis.Correct T 0 (LineQuery.run K e L p 0).1)
    (hw : (LineQuery.run K e L p 0).2 ≤ W) :
    let t := lineTrial K e L p
    Sound T t.1 ∧ (∀ y, t.1 = .hit y → rationalVector y ≤ t.2) ∧
      t.2 ≤ W+3 ∧ Closed t.1 := by
  simp only [lineTrial]
  cases he : (LineQuery.run K e L p 0).1 <;> rw [he] at h
  case empty => exact ⟨h,fun _ hy => by contradiction,Nat.add_le_add_right hw 3,trivial⟩
  case finite x v =>
    refine ⟨h.1.1,fun y hy => ?_,Nat.add_le_add_right hw 3,trivial⟩
    cases hy
    exact (Eliminate.line_size he).trans (Nat.le_add_right _ _)
  case «ray» x d =>
    have ht := h.2.1
    simp [realVec,dotProduct] at ht

end EllipsoidCut.Grid.DualLevel
