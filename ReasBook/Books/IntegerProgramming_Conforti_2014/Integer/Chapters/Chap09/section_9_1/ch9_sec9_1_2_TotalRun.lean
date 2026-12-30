/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_theorem_9_7.BitMachine

/-! Execute a bit program with a proof of termination. The least successful
fuel occurs only in the well-foundedness proof. The program itself follows
the machine transitions and counts each instruction, including halt. -/
namespace FlatnessBits.TotalRun

def Halts (p : Program) (xs : Bits) : Prop :=
  ∃ (f : ℕ) (y : Bits) (t : ℕ), FlatnessBits.run p xs f = some (y, t)

def Terminates (p : Program) (s : Config) : Prop :=
  ∃ f : ℕ, (execute p f s).isSome = true

variable {p : Program} {s u : Config} {i : Instr}

private theorem valid (h : Terminates p s) (he : p[s.pc]? = none) : False := by
  obtain ⟨_ | f, hf⟩ := h
  · contradiction
  · simp [execute, he] at hf

private theorem later (h : Terminates p s) (hi : p[s.pc]? = some i)
    (ha : advance s i = some u) : Terminates p u := by
  obtain ⟨_ | f, hf⟩ := h
  · contradiction
  · refine ⟨f, ?_⟩
    cases he : execute p f u <;> simp_all [execute]

noncomputable def rank (h : Terminates p s) : ℕ := Nat.find h

theorem decrease (h : Terminates p s) (hi : p[s.pc]? = some i)
    (ha : advance s i = some u) (hu : Terminates p u) : rank hu < rank h := by
  have he : (execute p (rank h) s).isSome = true := Nat.find_spec h
  cases hm : rank h with
  | zero => simp [hm, execute] at he
  | succ f =>
    apply Nat.lt_succ_of_le
    refine Nat.find_min' hu ?_
    rw [hm] at he
    cases hd : execute p f u <;> simp_all [execute]

def followAcc (p : Program) (s : Config) (h : Terminates p s) (acc : ℕ) : Bits × ℕ :=
  match hi : p[s.pc]? with
  | none => (valid h hi).elim
  | some i =>
    match ha : advance s i with
    | none => (s.written.reverse, acc + 1)
    | some u => followAcc p u (later h hi ha) (acc + 1)
termination_by rank h
decreasing_by exact decrease h hi ha _

def follow (p : Program) (s : Config) (h : Terminates p s) : Bits × ℕ :=
  followAcc p s h 0

theorem accumulated {f : ℕ} {y : Bits} {t : ℕ} (h : Terminates p s)
    (he : execute p f s = some (y, t)) (acc : ℕ) : followAcc p s h acc = (y, acc + t) := by
  induction f generalizing s t acc with
  | zero => contradiction
  | succ f ih =>
    rw [followAcc]
    split
    · rename_i hbad
      exact (valid h hbad).elim
    · rename_i inst hi
      split
      · rename_i ha
        simp only [execute, hi, Option.bind_eq_bind, Option.bind_some, ha,
          Option.some.injEq, Prod.mk.injEq] at he
        rw [← he.1, ← he.2]
      · rename_i u ha
        cases hd : execute p f u with
        | none => simp [execute, hi, ha, hd] at he
        | some z =>
          obtain ⟨out, cost⟩ := z
          simp only [execute, hi, Option.bind_eq_bind, Option.bind_some, ha, hd,
            Option.pure_def, Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          rw [ih (later h hi ha) hd, Nat.add_assoc, Nat.add_comm 1]

theorem simulation {f : ℕ} {y : Bits} {t : ℕ} (h : Terminates p s)
    (he : execute p f s = some (y, t)) : follow p s h = (y, t) := by
  simpa only [follow, Nat.zero_add] using accumulated h he 0

private theorem start {xs : Bits} (h : Halts p xs) : Terminates p {left := xs} := by
  obtain ⟨f, y, t, he⟩ := h
  refine ⟨f, ?_⟩
  rw [FlatnessBits.run] at he
  simp [he]

def run (p : Program) (xs : Bits) (h : Halts p xs) : Bits × ℕ :=
  follow p {left := xs} (start h)

theorem agrees {p : Program} {xs y : Bits} {f t : ℕ} (h : Halts p xs)
    (he : FlatnessBits.run p xs f = some (y, t)) : run p xs h = (y, t) :=
  simulation (start h) he

end FlatnessBits.TotalRun
