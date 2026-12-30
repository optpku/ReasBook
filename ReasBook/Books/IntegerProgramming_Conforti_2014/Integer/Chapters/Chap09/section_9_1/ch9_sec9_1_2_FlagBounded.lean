/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FlagInterval
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordBounded

/-! Coordinate boundedness via flag-controlled projections. Each
terminal test reads its projected system on a finite machine. The sum
excludes host indexing, graph construction and interstage control. -/
namespace FlatnessBits.FlagBounded
open Polynomial ProjectionPolynomial
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def useTest (test : Projection.System 1 → Option (Bool × ℕ))
    (z : Option (Projection.System 1 × ℕ)) : Option (Bool × ℕ) := do
  let (s,t) ← z
  let (ok,u) ← test s
  return (ok,t+u)

theorem useTest_spec (test : Projection.System 1 → Option (Bool × ℕ))
    (z : Option (Projection.System 1 × ℕ)) (s : Projection.System 1) (t u : ℕ)
    (h : z = some (s, t)) (g : test s = some (BoundedTest.twoSided s, u)) :
    useTest test z = some (BoundedTest.twoSided s,t+u) := by
  simp only [useTest,h,Option.bind_eq_bind,Option.bind_some,g,Option.pure_def]

def coord (j : Fin n) : Option (Bool × ℕ) :=
  useTest FlagInterval.test (FlagProjection.project A b (Pi.single j 1))

def check : Option (Bool × ℕ) := do
  let (flags,t) ← FractionValue.tabulate n (coord A b)
  return (decide (∀ j, flags j = true),t)

theorem table {α : Type} (k : ℕ) (f : Fin n → Option (α × ℕ)) (g : Fin n → α)
    (h : ∀ i, ∃ t, f i = some (g i, t) ∧ t ≤ k) :
    ∃ t, FractionValue.tabulate n f = some (g,t) ∧ t ≤ n*k := by
  induction n with
  | zero =>
    refine ⟨0,?_,Nat.zero_le _⟩
    exact congrArg (fun v ↦ some (v,0)) (Subsingleton.elim Fin.elim0 g)
  | succ n ih =>
    obtain ⟨t,ht,hb⟩ := h 0
    obtain ⟨u,hu,hc⟩ := ih (fun i ↦ f i.succ) (fun i ↦ g i.succ) (fun i ↦ h _)
    have hg : Fin.cons (g 0) (fun i : Fin n ↦ g i.succ) = g := by
      funext i
      cases i using Fin.cases <;> simp
    refine ⟨t+u,?_,by rw [Nat.succ_mul]; omega⟩
    simp only [FractionValue.tabulate,ht,hu,Option.bind_eq_bind,Option.bind_some,hg]
    rfl

theorem serialized (s : Projection.System 1) (w : ℕ) (h : Projection.Fits s w) :
    (system s.A s.b).length ≤ 5*terminal s w+4 := by
  have he : rational_linear_system_encoding_size s.A s.b ≤ terminal s w := by
    refine (Projection.fitted_length s w h).trans (Nat.mul_le_mul_left _ ?_)
    unfold FractionCost.limit
    omega
  have hl := (size_bounds s.A s.b).2
  rw [show Nat.size 1 = 1 by decide] at hl
  omega

theorem terminal_test : ∃ q : Polynomial ℕ, ∀ s : Projection.System 1,
    ∃ u, FlagInterval.test s = some (BoundedTest.twoSided s,u) ∧
    u ≤ q.eval (system s.A s.b).length := by
  obtain ⟨q,hq⟩ := FlagInterval.routine.polynomial
  refine ⟨q,fun s ↦ ?_⟩
  rw [hq]
  exact FlagInterval.measured s

theorem aggregate (k : ℕ) (h : ∀ j, ∃ t,
    coord A b j = some (BoundedTest.twoSided (BoundedTest.coord A b j), t) ∧ t ≤ k) :
    ∃ t, check A b = some (BoundedTest.check A b,t) ∧ t ≤ n*k := by
  obtain ⟨t,ht,hb⟩ := table k (coord A b)
    (fun j ↦ BoundedTest.twoSided (BoundedTest.coord A b j)) h
  refine ⟨t,?_,hb⟩
  simp only [check,ht,Option.bind_eq_bind,Option.bind_some,Option.pure_def,BoundedTest.check]

theorem nested (g q : Polynomial ℕ) (x : ℕ) :
    (g + q.comp (5*g+4)).eval x = g.eval x + q.eval (5*g.eval x+4) := by
  simp only [eval_add,eval_comp,eval_mul,eval_ofNat]

theorem certified (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (U : Matrix (Fin m) (Fin n) ℚ) (v : Fin m → ℚ),
    ∃ t, check U v = some (BoundedTest.check U v,t) ∧
      t ≤ p.eval (rational_linear_system_encoding_size U v) := by
  obtain ⟨r,hr⟩ := FlagProjection.certified n
  obtain ⟨q,hq⟩ := terminal_test
  let g := r.comp (X+C (n*2))
  refine ⟨C n*(g+q.comp (5*g+4)),?_⟩
  intro m U v
  let x := rational_linear_system_encoding_size U v
  rw [eval_mul,eval_C]
  apply aggregate
  intro j
  obtain ⟨t,w,ht,hw,hb⟩ := hr U v (Pi.single j 1)
  obtain ⟨u,hu,he⟩ := hq (Projection.project U v (Pi.single j 1))
  refine ⟨t+u,?_,?_⟩
  · unfold coord BoundedTest.coord
    exact useTest_spec FlagInterval.test _ _ t u ht hu
  have hi : t + terminal (Projection.project U v (Pi.single j 1)) w ≤ g.eval x := by
    unfold g
    rw [eval_comp,eval_add,eval_X,eval_C]
    exact hb.trans (evalMono _ (Nat.add_le_add_left (WordBounded.single_size j) _))
  have hs := serialized _ w hw
  have hf : u ≤ q.eval (5*g.eval x+4) :=
    he.trans (evalMono q (hs.trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left 5 ((Nat.le_add_left _ _).trans hi)) 4)))
  rw [nested]
  exact Nat.add_le_add ((Nat.le_add_right _ _).trans hi) hf

theorem sound {t : ℕ} (h : check A b = some (true, t)) :
    IsCompact (rational_matrix_polyhedron A b) := by
  obtain ⟨_,hp⟩ := certified n
  obtain ⟨_,ht,_⟩ := hp A b
  rw [ht,Option.some.injEq,Prod.mk.injEq] at h
  exact BoundedTest.sound A b h.1

end FlatnessBits.FlagBounded
