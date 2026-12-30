/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PrintedBitTrace

namespace FlatnessBits.PrintedFuel
open Binary BitRoutine Conforti96 PrintedRun SharpState PrintedBitTrace Polynomial
open PrintedTransition (body)
open RestoreSize (matrixSize)
attribute [local irreducible] body
variable {n : ℕ}

/-- Exactly the size property supplied by PrintedLength.polynomial. -/
def Sized (p : Polynomial ℕ) : Prop :=
  ∀ {d : ℕ} (B : RationalBasis d) (V : Change d) (hv : IsUnit V.det),
    phi B V ≤ phi B 1 → basis_reduction_condition_i (B.basisAfterUnimodular V hv) →
    matrixSize V ≤ p.eval B.encodingSize

theorem exists_size : ∃ p, Sized p := PrintedLength.polynomial

def capacity (p : Polynomial ℕ) (l : ℕ) := p.eval l + 2*l*l
def count (n l : ℕ) := 3 * (((n + (n + 4*l))*n)*n + 1)
def amount (n : ℕ) (p : Polynomial ℕ) (l : ℕ) :=
  count n l * (body n).fuel (width n (capacity p l) l)

theorem poly (n : ℕ) (p : Polynomial ℕ) : ∃ q : Polynomial ℕ, ∀ l, q.eval l = amount n p l := by
  obtain ⟨q,hq⟩ := (body n).polynomial
  let w := 16 * (p + 2*X*X) + C (4*(n*n)) + C (2*n) + 1 + X
  let r : Polynomial ℕ := 3 * (((C n + (C n + 4*X))*C n)*C n + 1)
  exact ⟨r * q.comp w, fun l => by
    simp only [r,w,amount,count,width,capacity,eval_add,eval_mul,eval_ofNat,eval_C,eval_one,
      eval_X,eval_comp,hq]⟩

def repeatCode (n : ℕ) (p : Polynomial ℕ) :=
  Iterate.routine (body n).code (amount n p) (poly n p)

def routine (n : ℕ) (p : Polynomial ℕ) := (start n).seq (repeatCode n p)

theorem emitted {p : Polynomial ℕ} (hp : Sized p) (B : RationalBasis n)
    (a : Fin n → ℚ) {V : Change n} {s : ℕ} (he : PrintedRun.run B = some (V, s)) :
    (routine n p).Emits (system B.basisMatrix a) (state V B.basisMatrix a) := by
  let l := (state 1 B.basisMatrix a).length
  have hl : (system B.basisMatrix a).length ≤ l := by
    unfold l state
    rw [List.length_append]
    omega
  have hs : B.encodingSize ≤ l :=
    le_trans (Nat.le_add_right _ (EncodingSize.rationalVector a))
      ((size_bounds B.basisMatrix a).1.trans hl)
  have hw : matrixSize (1 : Change n) ≤ capacity p l := by
    apply (PrintedUniform.identity B).trans
    exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hs) hs) (Nat.le_add_left _ _)
  have hm : limit B ≤ count n l := by unfold limit count; gcongr
  obtain ⟨t,ht,hb⟩ := PrintedBitTrace.trace B a (capacity p l) l hl
    (fun W hv hphi hsmall => (hp B W hv hphi hsmall).trans
      ((evalMono p hs).trans (Nat.le_add_right _ _)))
    (limit B) 1 (by simp) le_rfl hw he
  exact chain (started B.basisMatrix a)
    (Iterate.emits _ (poly n p) ht (hb.trans (Nat.mul_le_mul_right _ hm)))

end FlatnessBits.PrintedFuel
