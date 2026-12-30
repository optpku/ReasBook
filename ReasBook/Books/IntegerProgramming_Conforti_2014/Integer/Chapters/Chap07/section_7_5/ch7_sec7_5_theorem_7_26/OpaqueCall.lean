/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.OpaqueProbe

/-! Homogeneous separation from an oracle. The two fields are the call
and the fact that it pays for writing a returned inequality. -/
namespace EllipsoidCut.Grid.Opaque
open EncodingSize FixedQuery Homogeneous Truncate
open scoped Matrix
variable {n m : ℕ}

structure Source (n : ℕ) where
  ask : Vec n → Action n × ℕ
  writes : ∀ q {a b}, (ask q).1 = .cut a b → rationalVector a+rational b ≤ (ask q).2

lemma answer_length (p : Plan n) (x : Vec n) {a : Vec n} {b : ℚ}
    (he : (p.run x).1.1 = .cut a b) : rationalVector a+rational b ≤ (p.run x).2 := by
  induction p with
  | emit y =>
    cases y <;> simp [Plan.run,Action.write] at he
    obtain ⟨rfl,rfl⟩ := he
    simp only [Plan.run,Action.write]
    omega
  | test u r yes no ih jh =>
    simp only [Plan.run] at he ⊢
    split at he <;> rename_i hb
    · rw [if_pos hb]; exact (ih he).trans (Nat.le_add_left _ _)
    · rw [if_neg hb]; exact (jh he).trans (Nat.le_add_left _ _)

def source (p : Plan n) : Source n where
  ask q := ((p.run q).1.1,(p.run q).2)
  writes q _ _ e := answer_length p q e

def Source.code (p : Source n) : Callback.Code n where
  run := p.ask
  written q _ _ e := (Nat.le_add_right _ _).trans (p.writes q e)

def prepare (n L X Q : ℕ) :=
  let w := n+L+X+Q+power n L X Q+8
  32*w^2+2*Q+X+4

def query (p : Source n) (L : ℕ) (x : Vec n) (u : Vec (n+1)) : Action (n+1) × ℕ :=
  let w := prepare n L (rationalVector x) (rationalVector u)
  if u 0 < 0 then
    (.cut (Slack.low n) 0,w+rationalVector (Slack.low n)+3)
  else
    let y := probe L x u
    let z := p.ask y.1
    let bill := w+y.2+z.2+3
    match z.1 with
    | .cut a b => (.cut (normal a b) 0,bill+2*rationalVector (normal a b)+2)
    | _ => (.inside,bill)

def liftCode (p : Source n) (L : ℕ) (x : Vec n) : Callback.Code (n+1) where
  run := query p L x
  written := by
    intro u a b h
    simp only [query] at h ⊢
    split at h <;> rename_i he
    · rw [if_pos he]; cases h; dsimp only; omega
    · rw [if_neg he]
      cases hg : (p.ask (probe L x u).1).1 <;> rw [hg] at h <;> try contradiction
      cases h
      dsimp only
      omega

lemma lift_ok {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ} {L : ℕ}
    (ha : ∀ i j, rational (A i j) ≤ L) (hb : ∀ i, rational (b i) ≤ L)
    (p : Source n) (hs : ∀ q, Separates (rational_matrix_polyhedron A b) q (p.ask q).1)
    {x : Vec n} (hx : realVec x ∈ rational_matrix_polyhedron A b) (u : Vec (n+1)) :
    Separates (perspective (rational_matrix_polyhedron A b)) u (Callback.oracle (liftCode p L x) u) := by
  simp only [Callback.oracle,liftCode,query]
  split <;> rename_i hu
  · have he (z : V (n+1)) : realVec (Slack.low n) ⬝ᵥ z = -z 0 := by
      simp [Slack.low,realVec,dotProduct,Fin.sum_univ_succ]
    refine ⟨fun z hz => ?_,?_⟩
    · rw [he,Rat.cast_zero,neg_nonpos]; exact hz.1
    · rw [he,Rat.cast_zero,neg_pos]
      change (u 0:ℝ) < 0
      exact_mod_cast hu
  · have ht : 0 ≤ realVec u 0 := by
      change 0 ≤ (u 0:ℝ)
      exact_mod_cast le_of_not_gt hu
    have h := hs (probe L x u).1
    cases he : (p.ask (probe L x u).1).1 <;> rw [he] at h
    case inside => exact inside ha hb hx ht h
    case cut a b => exact ⟨valid hx h.1,violated ht (h.1 _ hx) h.2⟩
    all_goals contradiction

lemma section_ok {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ} {L : ℕ}
    (ha : ∀ i j, rational (A i j) ≤ L) (hb : ∀ i, rational (b i) ≤ L)
    (p : Source n) (hs : ∀ q, Separates (rational_matrix_polyhedron A b) q (p.ask q).1)
    {x : Vec n} (hx : realVec x ∈ rational_matrix_polyhedron A b) (u : Vec (n+1)) :
    Separates (sectionP (rational_matrix_polyhedron A b)) u
      (Callback.oracle (wrap 0 (liftCode p L x)) u) :=
  wrap_ok _ _ (lift_ok ha hb p hs hx) u

end EllipsoidCut.Grid.Opaque
