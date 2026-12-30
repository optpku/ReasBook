/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Windows.Intervals

namespace CuttingStockProblem.Cells820.Windows
open Dense FlatnessBits

variable {m : ℕ} (p : CuttingStockProblem m) (a : Window p)

def coeff (i : Axis m) (j : Axis m) : ℤ := if j = i then 1 else 0

def bounds (i : Axis m) : List (Row (Axis m)) :=
  [(coeff i, upper (m+2) p.stockWidth (target p a i)),
   (fun j => -coeff i j, -(lower (m+2) p.stockWidth (target p a i) : ℤ))]

def rows : List (Row (Axis m)) :=
  (List.finRange (m+1)).flatMap (fun j => bounds p a (finSuccEquiv m j)) ++
  both (fun i => rate p i) p.stockWidth

theorem rows_length : (rows p a).length = 2*(m+1)+2 := by
  simp [rows,bounds,both,List.length_flatMap,List.map_const',List.sum_replicate,Nat.mul_comm]

theorem bounds_iff (i : Axis m) (x : Axis m → ℕ) :
    holds (bounds p a i) x ↔ x i ≤ p.stockWidth ∧ tag (m+2) (x i) = target p a i := by
  have ht : total (coeff i) x = (x i : ℤ) := by simp [total,coeff,ite_mul]
  have hn : total (fun j => -coeff i j) x = -(x i : ℤ) := by
    simpa [total,Finset.sum_neg_distrib] using congrArg Neg.neg ht
  rw [← interval_iff (by omega : 0 < m+2)]
  simp [bounds,holds,ht,hn,and_comm]

theorem rows_iff (x : Axis m → ℕ) :
    holds (rows p a) x ↔ ∃ s : p.Roll, vec p s = x ∧ label p s = target p a := by
  have hc : total (fun i => rate p i) x = ((∑ i, rate p i * x i : ℕ) : ℤ) := by
    simp [total]
  simp only [rows,holds_append,holds_many,bounds_iff,holds_both,hc,Int.ofNat_inj]
  constructor
  · rintro ⟨h,hx⟩
    obtain ⟨s,hs⟩ := realize p x hx
    refine ⟨s,hs,?_⟩
    funext i
    rw [label,hs]
    simpa only [Equiv.apply_symm_apply] using (h ((finSuccEquiv m).symm i)).2
  · rintro ⟨s,rfl,h⟩
    exact ⟨fun i => ⟨coord_bound p s _,congrFun h _⟩,balance p s⟩

def region := K (finSuccEquiv m).symm (rows p a)

theorem feasible_iff :
    contains_integral_point (region p a) ↔ ∃ s : p.Roll, label p s = target p a := by
  rw [region,feasible]
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨s,_,hl⟩ := (rows_iff p a x).mp h
    exact ⟨s,hl⟩
  · rintro ⟨s,h⟩
    exact ⟨_,(rows_iff p a _).mpr ⟨s,rfl,h⟩⟩

def payload :=
  system (mat (finSuccEquiv m).symm (rows p a)) (rhs (m+1) (rows p a))

/-- Recover the pattern by projecting out the slack coordinate. Check
all signed entries against the pattern including its slack, and the label. -/
def back (z : Fin (m+1) → ℤ) : Option p.Roll :=
  let y := fun i => (z ((finSuccEquiv m).symm (some i))).toNat
  if h : p.fits y then
    let s : p.Roll := ⟨y,(p.fits_iff _).mp h⟩
    if (∀ i, z ((finSuccEquiv m).symm i) = (vec p s i : ℤ)) ∧
        label p s = target p a then some s else none
  else none

theorem back_iff (z : Fin (m+1) → ℤ) (s : p.Roll) :
    back p a z = some s ↔
    (∀ i, z ((finSuccEquiv m).symm i) = (vec p s i : ℤ)) ∧ label p s = target p a := by
  constructor
  · unfold back
    dsimp only
    split
    · split
      · rename_i ht
        intro h
        exact Option.some.inj h ▸ ht
      · simp
    · simp
  · rintro ⟨h,hl⟩
    have hy : (fun i => (z ((finSuccEquiv m).symm (some i))).toNat) = s.val := by
      funext i
      rw [h]; rfl
    simp only [back,hy,dif_pos ((p.fits_iff _).mpr s.property)]
    exact if_pos ⟨h,hl⟩

theorem read_solution (z : Fin (m+1) → ℤ) (hz : Int.cast ∘ z ∈ region p a) :
    ∃ s, back p a z = some s ∧ label p s = target p a := by
  obtain ⟨hn,hh⟩ := (member (finSuccEquiv m).symm (rows p a) z).mp hz
  let x := fun i => (z ((finSuccEquiv m).symm i)).toNat
  have hx : holds (rows p a) x := by
    intro r hr
    simpa only [total,x,Int.toNat_of_nonneg (hn _)] using hh r hr
  obtain ⟨s,hs,hl⟩ := (rows_iff p a x).mp hx
  refine ⟨s,(back_iff p a z s).mpr ⟨?_,hl⟩,hl⟩
  intro i
  rw [hs]
  exact (Int.toNat_of_nonneg (hn _)).symm

end CuttingStockProblem.Cells820.Windows
