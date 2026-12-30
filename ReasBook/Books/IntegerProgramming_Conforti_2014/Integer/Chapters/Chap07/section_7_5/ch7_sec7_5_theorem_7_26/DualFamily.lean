/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.DualCall

/-! The slice description, callback and costs are uniform in the original
instance, test point and choice of section. All three are charged against
the same input length. -/
namespace EllipsoidCut.Grid.DualLevel
open EncodingSize FixedQuery Homogeneous Eliminate Support
open scoped Matrix
variable {ι : Type*} {n : ℕ}

lemma level_rate {len dim : ι → ℕ} (hn : Rate len dim) (q : ∀ i, Vec (dim i))
    (hq : Rate len (fun i => rationalVector (q i))) :
    Rate len (fun i => size (level (q i))) := by
  simp only [level,size,lift_bits]
  exact ((hn.add (Rate.const len 1)).add ((Rate.const len (rational 1)).add hq)).add
    (Rate.const len (rational 2))

theorem reduced_data {len dim D : ι → ℕ} {P : ∀ i, Set (V (dim i+1))}
    (h : IsWellDescribedFamily len (fun i => dim i+1) P) (hne : ∀ i, (P i).Nonempty)
    (q : ∀ i, Vec (dim i+1)) (hq : ∀ i, rationalVector (q i) ≤ len i)
    (hd : Rate len D) (s : ι → Side) (p : ∀ i, Solver (dim i+1))
    (ok : ∀ i u, Valid (P i) u ((p i).ask u).1)
    (π : Polynomial ℕ) (speed : ∀ i u, (p i).cost u ≤ π.eval (len i+rationalVector u)) :
    IsWellDescribedFamily (fun i => len i+1) dim (fun i => slice (P i) (q i) (D i) (s i)) ∧
    (∀ i u, Separates (slice (P i) (q i) (D i) (s i)) u
      ((oracle (q i) (D i) (s i) (p i)).ask u).1) ∧
    ∃ σ : Polynomial ℕ, ∀ i u, ((oracle (q i) (D i) (s i) (p i)).ask u).2 ≤
      σ.eval (len i+1+rationalVector u) := by
  let L := fun i => len i+1
  obtain ⟨_,hw⟩ := (isWellDescribedFamily_iff _ _ _).mp h
  have hw' (i) : dim i+1 ≤ L i := (hw i).1.trans (Nat.le_succ _)
  have hn (i) : dim i ≤ L i := (Nat.le_succ _).trans (hw' i)
  have ht := level_rate (len:=L) (Rate.small hw') q
    (Rate.small fun i => (hq i).trans (Nat.le_succ _))
  have hr : Rate L D := by
    obtain ⟨p,hp⟩ := hd
    exact ⟨p,fun i => (hp i).trans (poly_mono p (Nat.le_succ _))⟩
  have hs := pin_rate (Rate.small hn) hr s
  have h1 := reduced_family (section_family h hne) (fun i => level (q i)) ht
  have h2 := reduced_family h1 (fun i => pin (dim i) (D i) (s i)) hs
  obtain ⟨b,hb⟩ := reader_rate p π speed
  obtain ⟨c,hc⟩ := compiled_rate hw' (fun i => level (q i)) ht (fun i => reader (p i)) b hb
  exact ⟨h2,fun i => oracle_ok _ _ _ _ (ok i),
    compiled_rate hn _ hs (fun i => compile (level (q i)) (reader (p i))) c hc⟩

def exponent (k e n l Q : ℕ) := spanBits (n+1) (major k e l) Q

def charge (k e n l Q : ℕ) :=
  let D := exponent k e n l Q
  let w := k+e+n+l+Q+D+16
  (e+64)*w^2+3*(n+1+(n+1)*3+(D+3))+(n+2+(rational 1+Q)+rational 2)

theorem charge_rate {len dim Q : ι → ℕ} (k e : ℕ) (hd : ∀ i, dim i+1 ≤ len i) :
    Rate (fun i => len i+Q i) (fun i => charge k e (dim i) (len i) (Q i)) := by
  let S := fun i => len i+Q i
  have l : Rate S len := Rate.small fun _ => Nat.le_add_right _ _
  have n : Rate S dim := Rate.small fun i => ((Nat.le_succ _).trans (hd i)).trans (Nat.le_add_right _ _)
  have q : Rate S Q := Rate.small fun _ => Nat.le_add_left _ _
  have a := n.add (Rate.const S 1)
  have d := span_rate a (l.maj k e) q
  have w := (((((Rate.const S (k+e)).add n).add l).add q).add d).add (Rate.const S 16)
  have t := Rate.const S 3
  have u := (a.add (a.mul t)).add (d.add t)
  have v := ((n.add (Rate.const S 2)).add ((Rate.const S (rational 1)).add q)).add
    (Rate.const S (rational 2))
  exact (((Rate.const S (e+64)).mul (w.pow 2)).add (t.mul u)).add v

end EllipsoidCut.Grid.DualLevel
