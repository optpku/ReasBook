/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerReread

/-! The read budget is linear in the aggregate volume, not a separate
polynomial for each node. The secondary run replays supplied sources
for verification. It is not used to choose the solver's answer. -/
namespace FlatnessBits.LayerArchive
open BranchTape LayerTrail LayerCheckpoint LayerTranscript LayerStartTrace Polynomial
open FrontierFinish (region)
variable {k : ℕ}

def Restores (qs : List (Queue k)) (z : Fin k → ℤ) (t b : ℕ) (x : Input qs) :=
  Matches z qs x ∧
    (LayerReread.run qs x).1 = List.replicate qs.length (TapeReplay.encode (some z)) ∧
    t + (LayerReread.run qs x).2 + lengths qs x +
      qs.length * EncodingSize.integerVector z ≤ b

theorem strengthen (qs : List (Queue k)) (z : Fin k → ℤ) (t b : ℕ) (x : Input qs)
    (hs : t + qs.length + (qs.map storage).sum ≤ b) (hx : LayerHistory.Replay qs z t b x) :
    Restores qs z t (b + 15 * ResidualStorage.factor k * b) x := by
  obtain ⟨he, hb⟩ := LayerReread.exact_run qs x
  have hh := hb.trans (Nat.mul_le_mul_left _ (show (qs.map storage).sum ≤ b by omega))
  obtain ⟨hm, ho, hu⟩ := hx
  refine ⟨hm, ?_, ?_⟩
  · rw [he]
    exact ho
  · rw [he]
    dsimp only
    omega

theorem certified (k : ℕ) : ∃ f : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ),
    let s : SystemReader.Input := ⟨m, k, A, b⟩
    let bound := f.eval (rational_linear_system_encoding_size A b)
    ∃ a u z t xs v,
      DirectInitial.initial A b (system A b) rfl = some (a, u) ∧
      LayerSearch.solve k (system A b) ⟨s, rfl, le_rfl⟩ = some (TapeReplay.encode z, t) ∧
      TapeEnd.valid A b z ∧
      After a.toList xs (TapeReplay.encode z) v ∧ t = MarkerHeader.cost s + (u + v) ∧
      PendingBranch.Covers A b a.toList ∧
      (match z with | none => region a.toList = ∅ | some y => y ∈ region a.toList) ∧
      let qs := history a.toList xs
      Common (region a.toList) qs ∧
      t + qs.length + (qs.map storage).sum ≤ bound ∧
      ∀ y, y ∈ region a.toList ↔ ∃! x, Restores qs y t bound x := by
  obtain ⟨p, hp⟩ := LayerHistory.certified k
  refine ⟨p + C (15 * ResidualStorage.factor k) * p, ?_⟩
  intro m A b s bound
  obtain ⟨a, u, z, t, xs, v, hu, ht, hz, hv, he, hc, ho, hm, hg, hf⟩ := hp A b
  let l := p.eval (rational_linear_system_encoding_size A b)
  have eq : bound = l + 15 * ResidualStorage.factor k * l := by
    simp only [bound, l, eval_add, eval_mul, eval_C]
  refine ⟨a, u, z, t, xs, v, hu, ht, hz, hv, he, hc, ho, hm,
    hg.trans (by rw [eq]; exact Nat.le_add_right _ _), ?_⟩
  intro y
  constructor
  · intro hy
    obtain ⟨x, hx, _⟩ := (hf y).mp hy
    obtain ⟨w, _, hw⟩ := sources hm y hy
    rw [eq]
    exact ⟨x, strengthen _ _ _ _ _ hg hx,
      fun j hj ↦ (hw j hj.1).trans (hw x hx.1).symm⟩
  · rintro ⟨x, hx, _⟩
    have hi : LayerSource.replay a.toList y x.1 := hx.1.1
    exact (LayerSource.exists_iff _ _).mp ⟨_, (LayerSource.replay_iff _ _ _).mp hi⟩

end FlatnessBits.LayerArchive
