/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BranchProgress

/-! Execute a prefix of the directional branch choices of Exercise 9.10.
The tape is supplied separately. Its dimensions are checked here, whereas
the geometric validity of each choice is a property of the trace. An
exhausted tape returns the outstanding systems, never a false rejection. -/
namespace FlatnessBits.BranchTape
open LiftPath BranchStep
open BranchSearch (points)
open FrontierFinish (amount region)
variable {k m : ℕ}

abbrev Direction := Σ n : ℕ, Fin n → ℤ
abbrev Tape := List Direction
abbrev Queue (k : ℕ) := List (Residual k)

def read (n : ℕ) (x : Direction) : Option (Fin n → ℤ) :=
  if h : x.1 = n then some (h ▸ x.2) else none

theorem read_same {n : ℕ} (d : Fin n → ℤ) : read n ⟨n, d⟩ = some d := by simp [read]

def play : Tape → Queue k → Option (Result k × ℕ)
  | [], rs => some (.next rs, 0)
  | _ :: _, [] => some (.next [], 0)
  | x :: xs, r :: rs => do
    let d ← read r.s.n x
    let (y, t) ← BranchStep.run r d
    match y with
    | .found z => return (.found z, t)
    | .next ts =>
      let (e, u) ← play xs (ts ++ rs)
      return (e, t + u)

/-- The exact consumed tape, without any unused suffix. -/
inductive Trace : Queue k → Tape → Result k → ℕ → Prop
  | stop (rs) : Trace rs [] (.next rs) 0
  | found {r : Residual k} (rs : Queue k)
      (d : FlatDirectionCertificate (rational_matrix_polyhedron r.s.A r.s.b))
      {z t} (h : BranchStep.run r d.1 = some (.found z, t)) :
      Trace (r :: rs) [⟨r.s.n, d.1⟩] (.found z) t
  | step {r : Residual k} {rs ts : Queue k}
      (d : FlatDirectionCertificate (rational_matrix_polyhedron r.s.A r.s.b))
      {t} (h : BranchStep.run r d.1 = some (.next ts, t))
      {xs y u} (tail : Trace (ts ++ rs) xs y u) :
      Trace (r :: rs) (⟨r.s.n, d.1⟩ :: xs) y (t + u)

private theorem feed {α β : Type} {x : Option α} {a : α} {f : α → Option β} {b : Option β}
    (h : x = some a) (e : f a = b) : (x >>= f) = b := by rw [h]; exact e

theorem execution {rs : Queue k} {xs y t} (h : Trace rs xs y t) :
    play xs rs = some (y, t) := by
  induction h with
  | stop => rfl
  | found rs d h =>
    rw [play]
    refine feed (read_same _) ?_
    exact feed h rfl
  | step d h _ ih =>
    rw [play]
    refine feed (read_same _) ?_
    refine feed h ?_
    exact feed ih rfl

def storage (rs : Queue k) := amount rs + rs.length

theorem cons (r : Residual k) (rs : Queue k) :
    storage (r :: rs) = r.costSize + storage rs + 1 := by
  rw [storage, amount, List.length_cons, storage]
  omega

theorem append (rs ts : Queue k) : storage (rs ++ ts) = storage rs + storage ts := by
  induction rs with
  | nil => simp [storage, amount]
  | cons r rs ih => rw [List.cons_append, cons, cons, ih]; omega

def live (rs : Queue k) := ∀ r ∈ rs, r.ready ∧ 0 < r.s.n

theorem safe {r : Residual k} {y t}
    (hr : r.ready ∧ 0 < r.s.n)
    (d : FlatDirectionCertificate (rational_matrix_polyhedron r.s.A r.s.b))
    (h : BranchStep.run r d.1 = some (y, t)) : sound r y := by
  obtain ⟨_, hp⟩ := BranchStep.certified k
  obtain ⟨a, u, he, ha, _⟩ := hp r hr.1.1 hr.2 d
  have e := (Prod.mk.inj (Option.some.inj (he.symm.trans h))).1
  exact e ▸ ha

theorem advance {r : Residual k} {rs ts : Queue k} {t}
    (hr : live (r :: rs))
    (d : FlatDirectionCertificate (rational_matrix_polyhedron r.s.A r.s.b))
    (h : BranchStep.run r d.1 = some (.next ts, t)) :
    live (ts ++ rs) ∧ BranchProgress.Move (r :: rs) (ts ++ rs) ∧
      FrontierWeight.total (ts ++ rs) < FrontierWeight.total (r :: rs) := by
  have hv := hr r List.mem_cons_self
  have hy := safe hv d h
  refine ⟨?_, .step r rs ts t hv.1.1 hv.2 d h,
    FrontierWeight.drop r rs ts hv.2 (fun z hz ↦ (hy.2 z hz).2.2)
      (BranchCount.next r hv.1.1 hv.2 d h)⟩
  intro z hz
  rcases List.mem_append.mp hz with e | e
  · exact ⟨(hy.2 z e).1, (hy.2 z e).2.1⟩
  · exact hr z (List.mem_cons_of_mem _ e)

def Correct (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ) : Result k → Prop
  | .found z => z ∈ points A b
  | .next rs => PendingBranch.Covers A b rs ∧ live rs

theorem correct (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ)
    {rs : Queue k} {xs y t} (h : Trace rs xs y t)
    (hl : live rs) (hc : PendingBranch.Covers A b rs) :
    Correct A b y ∧ xs.length ≤ FrontierWeight.total rs := by
  induction h with
  | stop => exact ⟨⟨hc, hl⟩, Nat.zero_le _⟩
  | @found r rs d z t h =>
    have hz : z ∈ r.image := safe (hl r List.mem_cons_self) d h
    refine ⟨hc.1 (Set.mem_iUnion₂.mpr ⟨r, List.mem_cons_self, hz⟩), ?_⟩
    change 1 ≤ FrontierWeight.weight r.s.n + FrontierWeight.total rs
    exact (FrontierWeight.positive _).trans_le (Nat.le_add_right _ _)
  | step d h _ ih =>
    obtain ⟨hl', hm, hw⟩ := advance hl d h
    obtain ⟨hc', _⟩ := BranchProgress.progress A b hm hc
    obtain ⟨hy, ht⟩ := ih hl' hc'
    exact ⟨hy, Nat.succ_le_of_lt (ht.trans_lt hw)⟩

end FlatnessBits.BranchTape
