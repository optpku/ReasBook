/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RationalSweep

/-! The strict comparison from the printed condition, in index order.
Equality must not trigger an interchange. -/
namespace Conforti96.RationalAdjacent
open RationalOrthogonal InnerProductSpace
open scoped Matrix
variable {n : ℕ} (B : RationalBasis n) (V : Change n)

def left (n : ℕ) (i : Fin (n - 1)) : Fin n := ⟨i.val,by omega⟩
def right (n : ℕ) (i : Fin (n - 1)) : Fin n := ⟨i.val+1,by omega⟩

def probe (j k : Fin n) := orth B V j + coeff B V j k • orth B V k

def bad (i : Fin (n - 1)) : Bool :=
  let x := probe B V (right n i) (left n i)
  let y := orth B V (left n i)
  decide (4 * (x ⬝ᵥ x) < 3 * (y ⬝ᵥ y))

def scan : List (Fin (n - 1)) → Option (Fin (n - 1))
  | [] => none
  | i::is => if bad B V i then some i else scan is

def pick := scan B V (List.finRange (n - 1))

theorem contrast (hv : IsUnit V.det) (i : Fin (n - 1)) :
    bad B V i = true ↔ Violates (B.basisAfterUnimodular V hv) (left n i) (right n i) := by
  let j := right n i
  let k := left n i
  let x := probe B V j k
  let y := orth B V k
  have h : 4 * (x ⬝ᵥ x) < 3 * (y ⬝ᵥ y) ↔
      4 * ((x ⬝ᵥ x : ℚ) : ℝ) < 3 * ((y ⬝ᵥ y : ℚ) : ℝ) := by norm_cast
  unfold bad
  dsimp only
  rw [decide_eq_true_eq, h, squared, squared]
  simp only [x,y,j,k,probe,map_add,scaled,orth_real B V hv,coeff_real B V hv,Violates]

theorem scan_none (xs : List (Fin (n - 1))) :
    scan B V xs = none ↔ ∀ i ∈ xs, bad B V i = false := by
  induction xs with
  | nil => simp [scan]
  | cons i is ih => cases hi : bad B V i <;> simp [scan,hi,ih]

theorem selected {i : Fin (n - 1)} (h : pick B V = some i) : bad B V i = true := by
  unfold pick at h
  generalize List.finRange (n - 1) = xs at h
  induction xs with
  | nil => simp [scan] at h
  | cons j js ih =>
    rw [scan] at h
    split at h
    · exact Option.some.inj h ▸ (by assumption : bad B V j = true)
    · exact ih h

theorem stable (hv : IsUnit V.det) :
    pick B V = none ↔ Stable (B.basisAfterUnimodular V hv) := by
  rw [pick,scan_none]
  constructor
  · intro h k j hj
    let i : Fin (n - 1) := ⟨k.val,by omega⟩
    have e : right n i = j := Fin.ext hj.symm
    have he := contrast B V hv i
    rw [e,h i (by simp)] at he
    exact fun hh ↦ Bool.false_ne_true (he.mpr hh)
  · intro h i _
    exact Bool.eq_false_iff.mpr fun hb ↦ h _ _ rfl ((contrast B V hv i).mp hb)

end Conforti96.RationalAdjacent
