/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.PanelScan

/-! Compose the rational conversion, the existing staged basis reduction,
and exact reconstruction. The procedure has no access to generators. -/
namespace EllipsoidCut.Grid.ShapePanel
open EncodingSize FixedQuery FlatnessBits.Columns
open FlatnessBits hiding rational
variable {n H s b : ℕ} {E : State (n+1)} {P : Set (V (n+1))}

set_option maxHeartbeats 1200000 in
lemma written {B : RationalBasis n} {U : ZMatrix n} {t : ℕ}
    (h : StagedReduction.run B = some (U,t)) (i j : Fin n) :
    rational (column U j i) ≤ t := by
  obtain ⟨_,hp⟩ := WriteLoop.certified
  obtain ⟨V,s,u,_,hv,_⟩ := hp B
  obtain ⟨hr,_⟩ := MatrixWrite.read_cost V
  have he : StagedReduction.run B = some (V,u+MatrixWrite.readCost V) := by
    simp [StagedReduction.run,hv,hr]
  rw [he] at h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
  have hw : rationalVector (WordUnimodularInverse.cast V i) ≤
      rational_matrix_encoding_size (WordUnimodularInverse.cast V) :=
    Finset.single_le_sum (f:=fun k => rationalVector (WordUnimodularInverse.cast V k))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  refine ((coord_bits (WordUnimodularInverse.cast V i) j).trans hw).trans ((WordUnimodularInverse.size V).trans ?_)
  rw [MatrixWrite.exact_read]
  omega

def testCost (n w : ℕ) := 2*w+8*(n+1)^3

def extract (E : State (n+1)) (H : ℕ) : Output n :=
  let a := build E.Q
  let w := a.2+testCost (n+1) (rational_matrix_encoding_size a.1)
  if h : allowed a.1 then
    match StagedReduction.run ⟨a.1,allowed_unit h⟩ with
    | none => (none,w)
    | some (V,t) =>
      let z := scan E H V (List.finRange (n+1))
      (z.1,w+t+z.2)
  else (none,w)

def bound (p : Polynomial ℕ) (n s H : ℕ) :=
  let W := n*(n*rowBits n s)
  let t := p.eval W
  buildCost n s + testCost n W + t + (n*scanCost n (s+t) H+1)

theorem extract_ok :
    ∃ p : Polynomial ℕ, ∀ {n H s b : ℕ} {E : State (n+1)} {P : Set (V (n+1))},
      Reduce.Hull P H → P ⊆ E.carrier → (realMat E.Q).PosDef → 2*H+(n+1)+4 ≤ b →
      (realMat E.Q).det < (((2:ℝ)^b)⁻¹^2)^(n+1) →
      (∀ i, rational (E.c i) ≤ s) → (∀ i j, rational (E.Q i j) ≤ s) →
      (∃ z, (extract E H).1 = some z ∧ Correct P (extract E H).2 z) ∧
      (extract E H).2 ≤ bound p (n+1) s H := by
  obtain ⟨p,hp⟩ := StagedReduction.certified
  refine ⟨p,?_⟩
  intro n H s b E P hh hc hq hb hd hw hm
  obtain ⟨ha,hbld⟩ := build_le hq hm
  have hu := allowed_build hq
  let B : RationalBasis (n+1) := ⟨(build E.Q).1,allowed_unit hu⟩
  obtain ⟨V,t,ht,hv,ht'⟩ := hp B
  obtain ⟨_,hv',hr⟩ := (Checked.admissible_iff _ _).mp hv
  obtain ⟨j,hj⟩ := narrow_column hq hb hd hv' hr
  obtain ⟨z,hz,hok⟩ := scan_ok hh hc hv' (List.finRange (n+1))
    ⟨j,List.mem_finRange _,hj⟩
  have he := ht'.trans (poly_mono p ha)
  have hs := scan_le (H:=H) (fun i => (hw i).trans (Nat.le_add_right _ _))
    (fun i j => (hm i j).trans (Nat.le_add_right _ _))
    (fun i j => (written ht i j).trans (he.trans (Nat.le_add_left _ s))) (List.finRange _)
  rw [List.length_finRange] at hs
  simp only [extract,dif_pos hu]
  unfold B at ht
  rw [ht]
  exact ⟨⟨z,hz,correct_mono hok (Nat.le_add_left _ _)⟩,Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add hbld (Nat.add_le_add_right (Nat.mul_le_mul_left 2 ha) _)) he) hs⟩

end EllipsoidCut.Grid.ShapePanel
