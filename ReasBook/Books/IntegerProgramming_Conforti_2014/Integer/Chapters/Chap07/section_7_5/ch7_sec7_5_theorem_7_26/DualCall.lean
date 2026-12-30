/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.DualSections

/-! Pull back the support callback twice. Its answer includes the offset,
so account for that field as well as the normal before substitution. -/
namespace EllipsoidCut.Grid.DualLevel
open EncodingSize FixedQuery Homogeneous Eliminate Support
open Opaque (Source)
open scoped Matrix
variable {n : ℕ}

def reader (p : Solver n) : Source (n+1) where
  ask := Support.run p
  writes := by
    intro u a b e
    simp only [Support.run,polarPost] at e ⊢
    cases h : (p.ask (tail u)).1 <;> rw [h] at e
    case empty => contradiction
    case improve =>
      cases e
      dsimp only
      have h0 : rational 0 = 2 := by decide
      omega
    case point =>
      dsimp only at e ⊢
      split at e <;> rename_i ht
      · rw [if_pos ht]
        cases e
        dsimp only
        omega
      · contradiction

def oracle (q : Vec (n+1)) (D : ℕ) (s : Side) (p : Solver (n+1)) : Source n :=
  compile (pin n D s) (compile (level q) (reader p))

theorem oracle_ok {P : Set (V (n+1))} (q : Vec (n+1)) (D : ℕ) (s : Side)
    (p : Solver (n+1)) (h : ∀ u, Valid P u (p.ask u).1) (x : Vec n) :
    Separates (slice P q D s) x ((oracle q D s p).ask x).1 :=
  compile_ok _ _ (compile_ok _ _ (support_ok p h)) x

theorem reader_rate {ι : Type*} {len dim : ι → ℕ}
    (p : ∀ i, Solver (dim i)) (π : Polynomial ℕ)
    (speed : ∀ i q, (p i).cost q ≤ π.eval (len i+rationalVector q)) :
    ∃ σ : Polynomial ℕ, ∀ i u, ((reader (p i)).ask u).2 ≤ σ.eval (len i+1+rationalVector u) := by
  let I := Σ i, Vec (dim i+1)
  let S := fun z : I => len z.1+1+rationalVector z.2
  have q : Rate S (fun z => rationalVector z.2) := Rate.small fun _ => Nat.le_add_left _ _
  have hs : Rate S S := Rate.small fun _ => le_rfl
  have b := Rate.const S 2
  have c := Rate.const S 3
  have t := Rate.const S (rational 1)
  have u := hs.eval π
  have y := t.add u
  have z := q.add y
  have cmp := ((((t.add ((b.mul z).add c)).bits).add b).add y).add t
  have pt := (((((q.add u).add b).add y).add z.bits)).add cmp
  obtain ⟨σ,hσ⟩ := pt.add b
  refine ⟨σ,fun i x => ?_⟩
  have hle := (speed i (tail x)).trans (poly_mono π
    (Nat.add_le_add (Nat.le_succ _) (tail_bits _)))
  exact (Support.run_le _ _ hle).trans (hσ ⟨i,x⟩)

lemma mark_size (D : ℕ) (s : Side) : rational (mark D s) ≤ D+3 := by
  have hh : rational ((2:ℚ)^D) ≤ D+3 := by
    have ht := (Cell.nat_safe (m:=2^D) (s:=D+3) (by rw [Nat.size_pow])).1
    simpa [Cell.natural,Cell.read] using ht
  cases s with
  | zero => exact (show rational 0 ≤ 3 by decide).trans (Nat.le_add_left _ _)
  | plus => exact hh
  | minus => rwa [mark,Cell.neg_size]

lemma pin_size (n D : ℕ) (s : Side) :
    size (pin n D s) ≤ n+1+(n+1)*3+(D+3) :=
  Nat.add_le_add (Nat.add_le_add_left (vec_le (Reduce.axis_small 0)) _) (mark_size _ _)

lemma pin_rate {ι : Type*} {len dim D : ι → ℕ} (hn : Rate len dim)
    (hd : Rate len D) (s : ι → Side) : Rate len (fun i => size (pin (dim i) (D i) (s i))) := by
  have a := hn.add (Rate.const len 1)
  have t := Rate.const len 3
  obtain ⟨g,hg⟩ := (a.add (a.mul t)).add (hd.add t)
  exact ⟨g,fun i => (pin_size _ _ _).trans (hg i)⟩

lemma span_rate {ι : Type*} {len dim L Q : ι → ℕ} (hn : Rate len dim)
    (hl : Rate len L) (hq : Rate len Q) :
    Rate len (fun i => spanBits (dim i) (L i) (Q i)) := by
  have b := Rate.const len 2
  have z := (b.mul ((hn.mul hl).add hq)).add (Rate.const len 3)
  exact hl.add (((Rate.const len 4).mul ((hl.add z).add b)).add (Rate.const len 15))

end EllipsoidCut.Grid.DualLevel
