/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.ProjectiveCone

/-! A uniform truncation theorem for arbitrary well-described families,
including those with lineality. The two auxiliary regions are bounded. -/
namespace EllipsoidCut.Grid.Truncate
open EncodingSize FixedQuery Homogeneous
open scoped Matrix
variable {n m : ℕ}

def Sufficient (P : Set (V n)) (H : ℕ) :=
  ∀ (a : V n) (b : ℝ), (∀ z ∈ region P H, a ⬝ᵥ z ≤ b) →
    (∀ d ∈ region (directions P) 0, a ⬝ᵥ d ≤ 0) → ∀ z ∈ P, a ⬝ᵥ z ≤ b

lemma sufficient {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    {k H : ℕ} {v : Fin k → Vec (n+1)}
    (e : sectionBody A b = convexHull ℝ (Set.range fun j => realVec (v j)))
    (w : ∀ i, rationalVector (v i) ≤ H) : Sufficient (rational_matrix_polyhedron A b) H := by
  intro a β hf hr x hx
  obtain ⟨y,hy,hp,he⟩ := include_point hx
  have hu : a ⬝ᵥ rest y ≤ y 0 * β := by
    change y ∈ {z : V (n+1) | a ⬝ᵥ rest z ≤ z 0*β}
    rw [e] at hy
    refine convexHull_min ?_ ?_ hy
    · rintro _ ⟨i,rfl⟩
      have hi : realVec (v i) ∈ sectionBody A b := by
        rw [e]; exact subset_convexHull ℝ _ ⟨i,rfl⟩
      change a ⬝ᵥ rest (realVec (v i)) ≤ realVec (v i) 0*β
      rcases ((section_mem _ _ _).mp hi).1.1.eq_or_lt with h|h
      · rw [← h,zero_mul]
        exact hr _ (at_zero ⟨x,hx⟩ hi h.symm)
      · have hf' := hf _ (project hi (w i) h)
        rwa [dotProduct_smul,smul_eq_mul,inv_mul_le_iff₀ h] at hf'
    · intro u hu v hv r s hr hs _
      change a ⬝ᵥ (r • rest u+s • rest v) ≤ (r*u 0+s*v 0)*β
      rw [dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
        add_mul,mul_assoc,mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left hu hr) (mul_le_mul_of_nonneg_left hv hs)
  rwa [he,dotProduct_smul,smul_eq_mul,mul_le_mul_iff_right₀ hp] at hu

lemma Sufficient.nonempty {P : Set (V n)} {H : ℕ} (h : Sufficient P H) (hne : P.Nonempty) :
    (region P H).Nonempty := by
  by_contra he
  obtain ⟨x,hx⟩ := hne
  have := h 0 (-1) (fun z hz => False.elim (he ⟨z,hz⟩)) (fun _ _ => by simp) x hx
  norm_num at this

lemma cone_nonempty (P : Set (V n)) : (region (directions P) 0).Nonempty :=
  ⟨0,fun z hz _ _ => by simpa using hz,fun j => by simp⟩

lemma cone_family {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i))}
    (h : IsWellDescribedFamily len dim P) (hne : ∀ i, (P i).Nonempty) :
    IsWellDescribedFamily len dim (fun i => directions (P i)) := by
  obtain ⟨π,hπ⟩ := (isWellDescribedFamily_iff _ _ _).mp h
  refine (isWellDescribedFamily_iff _ _ _).mpr ⟨π+2,fun i => ?_⟩
  obtain ⟨hd,m,A,b,e,ha,_⟩ := hπ i
  rw [e]
  refine ⟨hd,m,A,0,directions_eq (e ▸ hne i),fun j k => ?_,fun _ => ?_⟩
  · rw [Polynomial.eval_add]; exact (ha j k).trans (Nat.le_add_right _ _)
  · rw [Polynomial.eval_add,Polynomial.eval_ofNat]
    exact (show rational 0 ≤ 2 by decide).trans (Nat.le_add_left _ _)

theorem family_radius {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i))}
    (h : IsWellDescribedFamily len dim P) :
    ∃ K e : ℕ, ∀ i, Sufficient (P i) (major K e (len i)) := by
  obtain ⟨π,hπ⟩ := short_section
  obtain ⟨a,ha⟩ := (isWellDescribedFamily_iff _ _ _).mp h
  have hn : Rate len dim := Rate.small fun i => (ha i).1
  have hl : Rate len len := Rate.small fun _ => le_rfl
  have hL := (((hl.eval a).add (Rate.const len 3)).add (Rate.const len 0)).add (Rate.const len 25)
  obtain ⟨p,hp⟩ := ((hn.add (Rate.const len 1)).add hL).eval π
  refine ⟨p.eval 1,p.natDegree,fun i => ?_⟩
  obtain ⟨_,m,A,b,e,ha,hb⟩ := ha i
  obtain ⟨k,v,hv,hw⟩ := hπ A b ha hb
  rw [e]
  exact sufficient hv (fun j => (hw j).trans ((hp i).trans (major_le p _)))

def combine (x d : Vec n) (v w : ℚ) : Axis.Result n × ℕ :=
  let test := QueryBits.lt 0 w
  let bill := test.2+2+rationalVector x
  if test.1 then (.ray x d,bill+rationalVector d)
  else (.finite x v,bill+rational v)

lemma combine_ok {P : Set (V n)} {H : ℕ} (h : Sufficient P H)
    {x d c : Vec n} {v w : ℚ}
    (hx : Axis.Correct (region P H) c (.finite x v))
    (hd : Axis.Correct (region (directions P) 0) c (.finite d w)) :
    Axis.Correct P c (combine x d v w).1 := by
  have he : (w:ℝ) = realVec c ⬝ᵥ realVec d := by rw [hd.2,cast_dot]
  simp only [combine,QueryBits.lt_iff]
  split
  · rename_i hw
    exact ⟨hx.1.1.1,by rw [← he]; exact_mod_cast hw,hd.1.1.1⟩
  · rename_i hw
    refine ⟨⟨hx.1.1.1,h _ _ hx.1.2 (fun y hy => (hd.1.2 y hy).trans ?_)⟩,hx.2⟩
    rw [← he]
    exact_mod_cast le_of_not_gt hw

end EllipsoidCut.Grid.Truncate
