/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.ReplayFamily

/-! Reverse conversion for the optimizer at the original entry, including
empty, lower-dimensional and unbounded polyhedra. Neither a ray table nor
an unboundedness certificate is supplied to the converter. -/
namespace EllipsoidCut.Grid.Replay
open EncodingSize FixedQuery Homogeneous
open scoped Matrix Pointwise
variable {n m k t : ℕ}

def separate (s : Guard.Phase) (L : ℕ) (p : Plan n) (q : Vec n) : Action n × ℕ :=
  let z := decode p
  let a := lift q
  let y := Slack.solve s.r s.K s.e (L+1) (Truncate.clip 0 z.plan) a
  let w := L+2+rationalVector a+(z.work+clipCost n)+y.2
  match y.1 with
  | .finite u v =>
    let b := extract u v
    (b.1,w+b.2)
  | _ => (.inside,w+1)

lemma spec {P : Set (V n)} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    (e : P = rational_matrix_polyhedron A b) (s : Guard.Phase) (L : ℕ) (p : Plan n)
    (q : Vec n) {U : ℕ}
    (h : let y := Slack.solve s.r s.K s.e (L+1) (program p) (lift q)
         Axis.Correct (polar P) (lift q) y.1 ∧ y.2 ≤ U) :
    Separates P q (separate s L p q).1 ∧
    (separate s L p q).2 ≤ L+2+rationalVector (lift q)+compileCost p+U+extractCost U := by
  obtain ⟨ok,hc⟩ := h
  obtain ⟨x,v,hx,hw⟩ := Truncate.result (polar_ne P) ok
  rw [hx] at ok
  have he := extract_le (hw.trans hc)
  have hs : Separates P q (extract x v).1 := by rw [ok.2]; exact extract_ok e ok.1
  unfold program at hx hc
  simp only [separate,hx]
  exact ⟨hs,Nat.add_le_add (Nat.add_le_add_left hc _) he⟩

theorem family_separation {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i))}
    (h : IsWellDescribedFamily len dim P) (p : ∀ i, Plan (dim i))
    (ho : ∀ i, Original (P i) (p i)) (π : Polynomial ℕ)
    (speed : ∀ i q, ((p i).run q).2 ≤ π.eval (len i+rationalVector q)) :
    ∃ s : Guard.Phase, ∃ σ : Polynomial ℕ, ∀ i, ∀ q : Vec (dim i),
      Separates (P i) q (separate s (len i) (p i) q).1 ∧
      (separate s (len i) (p i) q).2 ≤ σ.eval (len i+rationalVector q) := by
  obtain ⟨_,hd⟩ := (isWellDescribedFamily_iff _ _ _).mp h
  obtain ⟨⟨u,hu⟩,ht,hs,v,hv⟩ := uniform (fun i => (hd i).1) p ho π (fun i => speed i 0)
  obtain ⟨r,K,e,ρ,hρ⟩ := Slack.scanned ht (fun _ => Homogeneous.bounded _) (fun _ => polar_ne _)
    (fun i => program (p i)) hs v hv
  let I := Σ i, Vec (dim i)
  let S := fun z : I => len z.1+rationalVector z.2
  have hl : Rate S (fun z => len z.1) := Rate.small fun _ => Nat.le_add_right _ _
  have hq : Rate S (fun z => rationalVector z.2) := Rate.small fun _ => Nat.le_add_left _ _
  have a := Rate.const S 1
  have b := Rate.const S 2
  have c := Rate.const S (rational 1)
  have x := c.add hq
  have w := ((hl.add a).add x).eval ρ
  have y := ((Rate.const S 4).mul ((c.add w).add b)).add (Rate.const S 15)
  have cost := ((((c.add w).bits).add b).add w).add (y.cap.add y)
  obtain ⟨σ,hσ⟩ := ((((hl.add b).add x).add (hl.eval u)).add w).add cost
  refine ⟨⟨r,K,e⟩,σ,fun i q => ?_⟩
  obtain ⟨_,m,A,d,eq,_⟩ := hd i
  obtain ⟨ok,hc⟩ := spec eq ⟨r,K,e⟩ (len i) (p i) q (hρ i (Nat.succ_pos _) (lift q))
  rw [lift_bits] at hc
  exact ⟨ok,hc.trans ((Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_left (hu i) _) _) _).trans (hσ ⟨i,q⟩))⟩

theorem original_separation {ι : Type*} {len dim k t : ι → ℕ} {P : ∀ i, Set (V (dim i))}
    (h : IsWellDescribedFamily len dim P) (v : ∀ i, Fin (k i) → Vec (dim i))
    (r : ∀ i, Fin (t i) → Vec (dim i))
    (he : ∀ i, P i = convexHull ℝ (Set.range fun j => realVec (v i j)) +
      finitely_generated_cone (fun j => realVec (r i j))) (π : Polynomial ℕ)
    (speed : ∀ i q, ((FixedQuery.optimize (v i) (r i)).run q).2 ≤ π.eval (len i+rationalVector q)) :
    ∃ s : Guard.Phase, ∃ σ : Polynomial ℕ, ∀ i, ∀ q : Vec (dim i),
      Separates (P i) q (separate s (len i) (FixedQuery.optimize (v i) (r i)) q).1 ∧
      (separate s (len i) (FixedQuery.optimize (v i) (r i)) q).2 ≤ σ.eval (len i+rationalVector q) :=
  family_separation h (fun i => FixedQuery.optimize (v i) (r i))
    (fun i => ⟨_,_,v i,r i,he i,rfl⟩) π speed

end EllipsoidCut.Grid.Replay
