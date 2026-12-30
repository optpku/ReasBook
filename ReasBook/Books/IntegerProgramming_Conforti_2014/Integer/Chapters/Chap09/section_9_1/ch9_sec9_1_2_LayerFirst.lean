/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerDeterminism

/-! Locate the actual point-producing record. The index is a description
of the scan result, not an extra pass charged to the solver. -/
namespace FlatnessBits.LayerFirst
open LiftPath BranchTape LayerSource LayerForest
open FrontierFinish (region)
variable {k : ℕ}

def index : Queue k → Option ℕ
  | [] => none
  | r :: rs => if r.s.n = 0 then some 0 else (index rs).map Nat.succ

def First (rs : Queue k) (i : Fin rs.length) :=
  (rs.get i).s.n = 0 ∧ ∀ j : Fin rs.length, j < i → 0 < (rs.get j).s.n

theorem earliest (rs : Queue k) (i : Fin rs.length) :
    index rs = some i.val ↔ First rs i := by
  induction rs with
  | nil => exact Fin.elim0 i
  | cons r rs ih =>
    obtain ⟨_|j, hj⟩ := i
    · simp [First, index]
    · have hj' : j < rs.length := Nat.lt_of_succ_lt_succ hj
      rw [index]
      by_cases hz : r.s.n = 0
      · rw [if_pos hz]
        constructor
        · intro h; cases h
        · intro h
          exact False.elim ((h.2 ⟨0, by simp⟩ (Nat.zero_lt_succ _)).ne' hz)
      rw [if_neg hz, Option.map_eq_some_iff]
      constructor
      · rintro ⟨t, ht, he⟩
        have et : t = j := Nat.succ.inj he
        subst t
        have h := (ih ⟨j, hj'⟩).mp ht
        refine ⟨h.1, ?_⟩
        rintro ⟨_|a, ha⟩ hl
        · exact Nat.pos_of_ne_zero hz
        · exact h.2 ⟨a, Nat.lt_of_succ_lt_succ ha⟩ (Nat.lt_of_succ_lt_succ hl)
      · intro h
        refine ⟨j, (ih ⟨j, hj'⟩).mpr ⟨h.1, ?_⟩, rfl⟩
        intro a ha
        exact h.2 ⟨a.val + 1, Nat.succ_lt_succ a.isLt⟩ (Nat.succ_lt_succ ha)

theorem locate (rs : Queue k) {z : Fin k → ℤ} {u : ℕ}
    (h : FrontierFinish.run rs = some (some z, u)) :
    ∃ i : Fin rs.length, index rs = some i.val ∧ (rs.get i).path.apply 0 = z := by
  induction rs with
  | nil => cases h
  | cons r rs ih =>
    rw [FrontierFinish.run] at h
    by_cases hz : r.s.n = 0
    · obtain ⟨w, hw, hp, _⟩ := r.path.exact 0
      simp only [if_pos hz, hw, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
      cases h
      exact ⟨⟨0, by simp⟩, by simp [index, hz], hp.symm⟩
    · rw [if_neg hz] at h
      obtain ⟨i, hi, he⟩ := ih h
      exact ⟨⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, by simp [index, hz, hi], he⟩

def Origin (rs : Queue k) (bs : Bits) (i : Fin rs.length) :=
  let z := (rs.get i).path.apply 0
  First rs i ∧ bs = TapeReplay.encode (some z) ∧
    replay rs z ⟨i, 0⟩ ∧ ∀ q, replay rs z q → q = ⟨i, 0⟩

theorem unique (rs : Queue k) (hs : Separate rs) (hr : ∀ r ∈ rs, r.ready)
    {z : Fin k → ℤ} {u : ℕ} (h : FrontierFinish.run rs = some (some z, u)) :
    ∃! i, Origin rs (TapeReplay.encode (some z)) i := by
  obtain ⟨i, hi, he⟩ := locate rs h
  subst z
  have hf := (earliest rs i).mp hi
  let r := rs.get i
  have hz : (0 : Fin r.s.n → ℤ) ∈ BranchSearch.points r.s.A r.s.b := by
    obtain ⟨x, hx⟩ := (hr r (rs.get_mem i)).2.1.mono interior_subset
    have e : (Int.cast ∘ (0 : Fin r.s.n → ℤ) : Fin r.s.n → ℝ) = x := by
      funext j
      exact False.elim (Nat.not_lt_zero j.val (hf.1 ▸ j.isLt))
    change Int.cast ∘ (0 : Fin r.s.n → ℤ) ∈ rational_matrix_polyhedron r.s.A r.s.b
    rwa [e]
  have hm : r.path.apply 0 ∈ region rs := Set.mem_iUnion₂.mpr ⟨r, rs.get_mem i, 0, hz, rfl⟩
  have hx : replay rs (r.path.apply 0) ⟨i, 0⟩ := (replay_iff _ _ _).mpr ⟨hz, rfl⟩
  have hu := (complete _ hs.1 hs.2 _).mp hm
  refine ⟨i, ⟨hf, rfl, hx, fun q hq ↦ hu.unique hq hx⟩, ?_⟩
  intro j hj
  exact Fin.ext (Option.some.inj (((earliest rs j).mpr hj.1).symm.trans hi))

end FlatnessBits.LayerFirst
