/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.Feasibility

/-! Uniformity of the finite precision cost polynomials. The two arguments
stand for dimension and total input length. -/
namespace EllipsoidCut.Grid
open Polynomial

def Poly (f : ℕ → ℕ → ℕ) := ∃ p : Polynomial ℕ, ∀ n L, f n L ≤ p.eval (n+L)

namespace Poly
variable {f g : ℕ → ℕ → ℕ}

theorem add (h : Poly f) (k : Poly g) : Poly (fun n L => f n L + g n L) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨p+q,fun n L => by rw [eval_add]; exact Nat.add_le_add (hp n L) (hq n L)⟩

theorem mul (h : Poly f) (k : Poly g) : Poly (fun n L => f n L * g n L) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨p*q,fun n L => by rw [eval_mul]; exact Nat.mul_le_mul (hp n L) (hq n L)⟩

theorem pow (d : ℕ) (h : Poly f) : Poly (fun n L => f n L ^ d) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p^d,fun n L => by rw [eval_pow]; exact Nat.pow_le_pow_left (hp n L) d⟩

theorem const (k : ℕ) : Poly (fun _ _ => k) := ⟨C k,by simp⟩
theorem left : Poly (fun n _ => n) := ⟨X,by simp⟩
theorem right : Poly (fun _ L => L) := ⟨X,by simp⟩

lemma queryBits (h : Poly f) : Poly (fun n L => QueryBits.bound (f n L)) :=
  (const 100).mul ((h.add (const 3)).pow 4)

lemma cap (h : Poly f) : Poly (fun n L => Cell.cap (f n L)) := h.mul h.queryBits

lemma scalar {n s : ℕ → ℕ → ℕ} (hn : Poly n) (hs : Poly s) :
    Poly (fun i j => scalarCap (n i j) (s i j)) := by
  have hu : Poly (fun i j => imageCap (n i j) (s i j)) :=
    ((const 2).mul ((hn.mul hs).add (hn.mul hs))).add (const 3)
  have hq : Poly (fun i j => quadCap (n i j) (s i j)) :=
    ((const 2).mul ((hn.mul hs).add (hn.mul hu))).add (const 3)
  exact (const 100000).mul (((hs.add hu).add hq).add (const 1))

end Poly

lemma system_polynomial (K d : ℕ) : Poly (fun n L => systemCost n L K d) := by
  have hn := Poly.left
  have hl := Poly.right
  have hh : Poly (fun n L => major K d (n+L)) :=
    (Poly.const (K+1)).mul (((hn.add hl).add (Poly.const 1)).pow d)
  have hB := hn.add hh
  have hc : Poly (fun n L => countBits n (major K d (n+L))) :=
    (((Poly.const 1).add hh).add hh).mul hn
  have hg : Poly (fun n L => gapBits n L (major K d (n+L))) :=
    ((Poly.const 4).mul ((hl.add (((Poly.const 2).mul ((hn.mul hl).add hh)).add
      (Poly.const 3))).add (Poly.const 2))).add (Poly.const 15)
  have hb : Poly (fun n L => insideBits n L (major K d (n+L))) :=
    (hn.add hl).add (hc.add hg)
  have hp : Poly (fun n _ => precision n) :=
    ((Poly.const 4).mul hn).mul (hn.add (Poly.const 1))
  have ht : Poly (fun n L => cuts n L (major K d (n+L))) :=
    (hp.mul (hB.add hb)).add (Poly.const 1)
  have hpre := ((((((hn.add hl).add (Poly.const K)).add (Poly.const d)).add hh).add hb).add ht).add
    (Poly.const 8)
  have prep : Poly (fun n L => prepare n L K d) :=
    (((((Poly.const 6).mul hl).add ((Poly.const 4).mul hn)).add (Poly.const d)).add
      (Poly.const 48)).mul (hpre.pow 2)
  have hden {f : ℕ → ℕ → ℕ} (hf : Poly f) :
      Poly (fun n L => denominatorBits n (f n L)) :=
    ((((Poly.const 4).mul hn).mul hp).add ((Poly.const 2).mul hf)).add (Poly.const 1)
  have hw : Poly (fun n L => width n (n+major K d (n+L)) (cuts n L (major K d (n+L)))) :=
    ((((Poly.const 2).mul hB).add ((Poly.const 4).mul ht)).add
      ((Poly.const 2).mul (hden ht))).add (Poly.const 1)
  have hQ := hn.mul hw
  have table {f : ℕ → ℕ → ℕ} (hf : Poly f) : Poly (fun n L => tableCost n L (f n L)) := by
    have s := (hf.add (hn.mul hl)).add hl
    have r := ((s.queryBits.add (s.add (((Poly.const 2).mul s).add (Poly.const 3))).queryBits).add
      (Poly.const 1)).add ((Poly.const 1).add s)
    exact (hl.mul r).add (Poly.const 1)
  have hU := table hQ
  have hT := hden (ht.add (Poly.const 1))
  have hC := (Poly.const 2).mul hn
  have he : Poly (fun _ L => endpointSize L) :=
    ((Poly.const 2).mul ((hl.add hl).add (Poly.const 2))).add (Poly.const 3)
  have he' : Poly (fun n L => endCost n L) :=
    ((hn.mul (he.cap.add he)).add (table (hn.mul he))).add (Poly.const 1)
  have s := ((((hw.add (hC.add hU)).add hn).add ((Poly.const 4).mul hp)).add hT).add
    (Poly.const 5)
  have w := hn.scalar s
  have step := (((Poly.const 2).mul (s.pow 2)).add ((Poly.const 6).mul s)).add
    ((hn.add (Poly.const 1)).mul (hn.mul (w.cap.add w)))
  have len := ((Poly.const 2).mul (hC.add hQ)).add (Poly.const 3)
  have cmp := ((((Poly.const 2).mul (hC.add hQ).queryBits).add
    ((Poly.const 2).mul len).queryBits).add (Poly.const 1)).add hQ
  have one := ((((((((Poly.const 4).mul (ht.add (Poly.const 1))).add hQ).add hU).add
    ((Poly.const 2).mul hC)).add hQ).add hU).add step).add cmp
  have init := ((hn.mul ((Poly.const 2).add (hn.mul (((Poly.const 2).mul hB).add
    (Poly.const 4))))).add ((Poly.const 2).mul hB)).add (Poly.const 1)
  have run := init.add ((Poly.const 1).add (ht.mul one))
  exact prep.add (run.add (((hl.add (Poly.const 1)).mul he').add (Poly.const 1)))

/-- One polynomial for all bounded rational systems, including the
zero-row and zero-variable cases. No geometric certificate is an input. -/
theorem theorem722 :
    ∃ K d : ℕ, ∃ p : Polynomial ℕ,
      ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
      Bornology.IsBounded (rational_matrix_polyhedron A b) →
      (interpret (decideSystem K d A b).1).IsCorrect A b ∧
      (decideSystem K d A b).2 ≤ p.eval (n + length A b) := by
  obtain ⟨K,d,h⟩ := bounded_feasibility
  obtain ⟨p,hp⟩ := system_polynomial K d
  exact ⟨K,d,p,fun A b hb => ⟨(h A b hb).1, (h A b hb).2.trans (hp _ _)⟩⟩

end EllipsoidCut.Grid
