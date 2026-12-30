/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FieldsBuild

/-! Decode the two projection arguments directly from the output tape. -/
namespace FlatnessBits.FieldsPair
open Conforti96 RationalOrthogonal FieldReader Polynomial WordTableLimit RawCanonical
variable {n : ℕ}

def retrieve (B : RationalBasis n) (U : Change n) (j k : Fin n) (cap : ℕ) := do
  let (xs,t) ← FieldsBuild.prepare B U cap
  let (ys,u) ← IndexedCode.evalCode (TableSlice.pair j k) xs (10*xs.length+3)
  return (ys,t+u)

theorem retrieved : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (B : RationalBasis d) (U : Change d)
    (j k : Fin d) (cap : ℕ), ∃ t, retrieve B U j k cap =
      some (rationals (columns B U j) ++ rationals (orth B U k),t) ∧
      t ≤ p.eval (B.encodingSize + RestoreSize.matrixSize U) := by
  obtain ⟨a,ha⟩ := FieldsBuild.prepared
  obtain ⟨b,hb⟩ := TableWire.sizes
  refine ⟨a+10*(2*TableWire.memory).comp b+3,?_⟩
  intro d B U j k cap
  obtain ⟨t,ht,bt⟩ := ha B U cap
  obtain ⟨u,hu,bu⟩ := TableSlice.pair_spec (columns B U) (orth B U) j k []
  rw [List.append_nil] at hu bu
  refine ⟨t+u,?_,?_⟩
  · simp only [retrieve,ht,Option.bind_eq_bind,Option.bind_some,IndexedCode.exact_run,
      hu,Option.pure_def]
  · have hl := (TableWire.pair_length (columns B U) (orth B U)).trans (evalMono _ (hb B U))
    rw [eval_add,eval_add,eval_mul,eval_comp,eval_ofNat,eval_ofNat]
    omega

theorem ready (B : RationalBasis n) (U : Change n) (j k : Fin n) (cap : ℕ) :
    Two n (retrieve B U j k cap) := by
  obtain ⟨_,h⟩ := retrieved
  obtain ⟨_,e,_⟩ := h B U j k cap
  exact ⟨_,_,_,e⟩

def finish (n : ℕ) (r : Option (Bits × ℕ)) (h : Two n r) : Option (ℚ × ℕ) := do
  let (x,y,t) := both n r h
  let (q,u) ← WordOrthogonalRatio.run x y
  return (q,t+u)

theorem finish_spec (v w : Vec n) (t : ℕ) (h : Two n (some (rationals v ++ rationals w,t))) :
    finish n (some (rationals v ++ rationals w,t)) h =
      some (ratio v w,t+rowCost v+rowCost w+WordOrthogonalRatio.cost v w) := by
  simp only [finish,both_spec,WordOrthogonalRatio.execution,Option.bind_eq_bind,
    Option.bind_some,Option.pure_def,ratio]

def coefficient (B : RationalBasis n) (U : Change n) (j k : Fin n) (cap : ℕ) :=
  finish n (retrieve B U j k cap) (ready B U j k cap)

theorem certified : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (B : RationalBasis d) (U : Change d)
    (j k : Fin d) (cap : ℕ), ∃ t,
      coefficient B U j k cap = some (RationalOrthogonal.coeff B U j k,t) ∧
      t + EncodingSize.rational (RationalOrthogonal.coeff B U j k) ≤
        p.eval (B.encodingSize + RestoreSize.matrixSize U) := by
  obtain ⟨a,ha⟩ := retrieved
  obtain ⟨b,hb⟩ := TableWire.sizes
  obtain ⟨p,hp⟩ := WordVectorLimit.projection
  refine ⟨a+42*b+p.comp b,?_⟩
  intro d B U j k cap
  obtain ⟨t,ht,bt⟩ := ha B U j k cap
  let v := columns B U j
  let w := orth B U k
  refine ⟨t+rowCost v+rowCost w+WordOrthogonalRatio.cost v w,?_,?_⟩
  · suffices ∀ h : Two d (retrieve B U j k cap), finish d (retrieve B U j k cap) h =
        some (ratio v w,t+rowCost v+rowCost w+WordOrthogonalRatio.cost v w) from
      this (ready B U j k cap)
    rw [ht]
    exact finish_spec v w t
  · have hv := vector_bound v
    have hw := vector_bound w
    have hl : EncodingSize.rationalVector v + EncodingSize.rationalVector w ≤
        b.eval (B.encodingSize+RestoreSize.matrixSize U) :=
      (Nat.add_le_add (entry (columns B U) j) (entry (orth B U) k)).trans (hb B U)
    have he := (hp v w).trans (evalMono _ hl)
    change _ + EncodingSize.rational (ratio v w) ≤ _
    rw [eval_add,eval_add,eval_mul,eval_ofNat,eval_comp]
    omega

variable (B : RationalBasis n) (U : Change n) (j k : Fin n) (cap : ℕ)

def cost :=
  ((coefficient B U j k cap).get (by
    obtain ⟨_,h⟩ := certified
    obtain ⟨_,he,_⟩ := h B U j k cap
    rw [he]; rfl)).2

theorem execution :
    coefficient B U j k cap = some (coeff B U j k,cost B U j k cap) := by
  obtain ⟨_,h⟩ := certified
  obtain ⟨_,he,_⟩ := h B U j k cap
  simp only [cost,he]
  rfl

theorem cost_bound : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (A : RationalBasis d) (V : Change d)
    (i j : Fin d) (m : ℕ), cost A V i j m ≤ p.eval (A.encodingSize+RestoreSize.matrixSize V) := by
  obtain ⟨p,h⟩ := certified
  refine ⟨p,?_⟩
  intro d A V i j m
  obtain ⟨t,ht,hu⟩ := h A V i j m
  rw [execution,Option.some.injEq,Prod.mk.injEq] at ht
  exact ht.2.le.trans ((Nat.le_add_right _ _).trans hu)

end FlatnessBits.FieldsPair
