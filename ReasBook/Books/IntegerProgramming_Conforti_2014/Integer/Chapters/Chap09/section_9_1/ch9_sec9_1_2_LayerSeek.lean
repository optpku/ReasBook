/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerResume

/-! Locate a record on the encoded queue. Each call reads one frame
and keeps the suffix produced by that reader. The index controls the
iteration on the host. Only frame reader steps are billed here. -/
namespace FlatnessBits.LayerSeek
open BranchTape LiftPath PathCursor
open ResidualStorage (encode record)
variable {k i : ℕ} {xs : Bits}

def Has (k i : ℕ) (xs : Bits) := ∃ rs : Queue k, xs = encode rs ∧ i < rs.length

theorem present (h : Has k i xs) : FrameCursor.Prefix k xs := by
  obtain ⟨_|⟨r, rs⟩, rfl, hm⟩ := h
  · exact False.elim (Nat.not_lt_zero _ hm)
  exact ⟨r, encode rs, rfl⟩

theorem more (h : Has k (i + 1) xs) :
    Has k i (FrameCursor.read k xs (present h)).2.1 := by
  obtain ⟨rs, rfl, hm⟩ := h
  cases rs with
  | nil => exact False.elim (Nat.not_lt_zero _ hm)
  | cons r rs =>
    have he : ∀ h : FrameCursor.Prefix k (encode (r :: rs)),
        FrameCursor.read k _ h = (view r (encode rs), encode rs, FrameCursor.cost r) :=
      fun h ↦ FrameCursor.exact r (encode rs) h
    simp only [he]
    exact ⟨rs, rfl, Nat.lt_of_succ_lt_succ hm⟩

def seek (k : ℕ) : (i : ℕ) → (xs : Bits) → Has k i xs → View × ℕ
  | 0, xs, h =>
    let a := FrameCursor.read k xs (present h)
    (a.1, a.2.2)
  | i + 1, xs, h =>
    let a := FrameCursor.read k xs (present h)
    let b := seek k i a.2.1 (more h)
    (b.1, a.2.2 + b.2)

def charge (rs : Queue k) (i : ℕ) := ((rs.take (i + 1)).map FrameCursor.cost).sum

theorem selected (rs : Queue k) (i : Fin rs.length) (h : Has k i.val (encode rs)) :
    seek k i.val (encode rs) h =
      (view (rs.get i) (encode (rs.drop (i.val + 1))), charge rs i.val) := by
  obtain ⟨i, hi⟩ := i
  induction i generalizing rs with
  | zero =>
    cases rs with
    | nil => exact False.elim (Nat.not_lt_zero _ hi)
    | cons r rs =>
      rw [seek]
      have e := FrameCursor.exact r (encode rs) (present h)
      change FrameCursor.read k (encode (r :: rs)) _ = _ at e
      simp only [e, charge, List.take_succ_cons, List.take_zero, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, List.drop_succ_cons, List.drop_zero]
      rfl
  | succ i ih =>
    cases rs with
    | nil => exact False.elim (Nat.not_lt_zero _ hi)
    | cons r rs =>
      have e : ∀ h : FrameCursor.Prefix k (encode (r :: rs)),
          FrameCursor.read k _ h = (view r (encode rs), encode rs, FrameCursor.cost r) :=
        fun h ↦ FrameCursor.exact r (encode rs) h
      have hi' : i < rs.length := Nat.lt_of_succ_lt_succ hi
      have hx : ∀ hr : Has k i (encode rs), seek k i (encode rs) hr =
          (view (rs.get ⟨i, hi'⟩) (encode (rs.drop (i + 1))), charge rs i) :=
        fun hr ↦ ih rs hi' hr
      simp only [seek, e, hx, List.drop_succ_cons, charge, List.take_succ_cons,
        List.map_cons, List.sum_cons]
      rfl

theorem bound (rs : Queue k) (i : ℕ) : charge rs i ≤ 15 * (encode rs).length := by
  induction rs generalizing i with
  | nil => simp [charge]
  | cons r rs ih =>
    rw [show encode (r :: rs) = record r ++ encode rs from rfl, List.length_append, Nat.mul_add]
    cases i with
    | zero =>
      simpa [charge] using (FrameCursor.record_bound r).trans
        (Nat.le_add_right _ (15 * (encode rs).length))
    | succ i =>
      simpa [charge] using Nat.add_le_add (FrameCursor.record_bound r) (ih i)

end FlatnessBits.LayerSeek
