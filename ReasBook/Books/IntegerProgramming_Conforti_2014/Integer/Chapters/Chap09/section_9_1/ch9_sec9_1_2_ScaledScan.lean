/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ScaledInspect
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DetSearchCost

/-! Stop at the first accepted candidate, retaining the computed inner
matrix. The trace consists of exactly the examined prefix, including the
last candidate. The entries in the trace are specifications only. -/
namespace FlatnessBits.ScaledScan
open RationalGrid RoundingSearch ScaledInspect

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def scan : List (Data n) → (Option (Data n) × ℕ) × ℕ
  | [] => ((none,0),0)
  | p :: ps =>
    let (ans,t) := inspect A b p
    match ans with
    | some q => ((some q,1),t)
    | none =>
      let ((r,c),u) := scan ps
      ((r,c+1),t+u)

def charge (p : Data n) :=
  DetSandwich.subtotal A b p.1 p.2 + if p.1.det ≠ 0 then WordScale.cost p.1 else 0

def prefixCost (xs : List (Data n)) :=
  ((xs.take (RoundingLoop.scan A b xs).2).map (charge A b)).sum

variable (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hk : IsCompact (rational_matrix_polyhedron A b))

include hi hk in
theorem execution (xs : List (Data n)) :
    scan A b xs = (((RoundingLoop.scan A b xs).1.map scaled,
      (RoundingLoop.scan A b xs).2),prefixCost A b xs) := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    cases h : accept A b p <;>
      simp [scan,inspect_spec A b hi hk,ih,h,RoundingLoop.scan,prefixCost,charge]

theorem prefix_bound (xs : List (Data n)) (u : ℕ) (hu : ∀ p ∈ xs, charge A b p ≤ u) :
    prefixCost A b xs ≤ (RoundingLoop.scan A b xs).2 * u := by
  induction xs with
  | nil => simp [prefixCost]
  | cons p ps ih =>
    have ht := ih (fun q hq ↦ hu q (List.mem_cons_of_mem _ hq))
    have hp := hu p List.mem_cons_self
    cases he : accept A b p
    · simpa [prefixCost,RoundingLoop.scan,he,Nat.succ_mul, Nat.add_comm (_ * _) u]
        using Nat.add_le_add hp ht
    · simpa [prefixCost,RoundingLoop.scan,he] using hp

theorem polynomial (d : ℕ) : ∃ p : Polynomial ℕ, ∀ {r : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ) (x : Data d),
    charge U v x ≤ p.eval (WordSandwich.size U v x.1 x.2) := by
  obtain ⟨p,hp⟩ := DetPolynomial.polynomial d
  refine ⟨p + WordScale.envelope d,?_⟩
  intro r U v x
  rw [charge,Polynomial.eval_add]
  refine Nat.add_le_add (hp U v x.1 x.2) ?_
  split
  · exact (WordScale.bound x.1 x.2).trans (evalMono _ (Nat.le_add_left _ _))
  · exact Nat.zero_le _

end FlatnessBits.ScaledScan
