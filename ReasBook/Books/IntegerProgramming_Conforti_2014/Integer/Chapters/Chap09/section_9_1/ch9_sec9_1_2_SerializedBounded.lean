/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ObjectiveProjection
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_UniformBits
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FlagBounded

/-! Emit the last one-dimensional system before applying the two-sided
test. Evaluate the conjunction of the actual flags on a finite machine. -/
namespace FlatnessBits.SerializedBounded
open Polynomial ProjectionPolynomial
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def interval (s : Projection.System 1) : Option (Bool × ℕ) := do
  let (xs,t) ← EmitSystem.run ⟨s.m,1,s.A,s.b⟩
  let ([ok],u) ← RoutedValues.compute FlagInterval.routine xs | none
  return (ok,t+u)

private theorem feed {α β : Type} {x : Option α} {a : α} {f : α → Option β} {b : Option β}
    (h : x = some a) (e : f a = b) : (x >>= f) = b := by rw [h]; exact e

theorem interval_spec : ∃ q : Polynomial ℕ, ∀ s : Projection.System 1, ∃ t,
    interval s = some (BoundedTest.twoSided s,t) ∧ t ≤ q.eval (system s.A s.b).length := by
  obtain ⟨p,hp⟩ := FlagInterval.routine.polynomial
  refine ⟨30*X+p,?_⟩
  intro s
  obtain ⟨t,ht,hb⟩ := EmitSystem.linear ⟨s.m,1,s.A,s.b⟩
  obtain ⟨u,hu,_,hc⟩ := BitRoutine.measured (FlagInterval.produces s)
  refine ⟨t+u,?_,?_⟩
  · unfold interval
    refine feed ht ?_
    have he : RoutedValues.compute FlagInterval.routine (system s.A s.b) =
        some ([BoundedTest.twoSided s],u) := hu
    refine feed he ?_
    rfl
  · rw [eval_add,eval_mul,eval_ofNat,eval_X,hp]
    exact Nat.add_le_add hb hc

def readCoord : {d : ℕ} → Fin d → Bits → Option (Bool × ℕ)
  | 0,j,_ => Fin.elim0 j
  | _+1,j,xs => FlagBounded.useTest interval (ObjectiveProjection.project (some j) xs)

def coord (j : Fin n) := readCoord j (system A b)

def fromBits (d : ℕ) (xs : Bits) : Option (Bool × ℕ) := do
  let (flags,t) ← FractionValue.tabulate d (fun j ↦ readCoord j xs)
  let (ok,u) ← UniformBits.check true (List.ofFn flags)
  return (ok,t+u)

def check := fromBits n (system A b)

theorem aggregate (k : ℕ) (h : ∀ j, ∃ t,
    coord A b j = some (BoundedTest.twoSided (BoundedTest.coord A b j), t) ∧ t ≤ k) :
    ∃ t, check A b = some (BoundedTest.check A b,t) ∧ t ≤ n*k+(n+3) := by
  let f := fun j ↦ BoundedTest.twoSided (BoundedTest.coord A b j)
  obtain ⟨t,ht,hb⟩ := FlagBounded.table k (coord A b) f h
  obtain ⟨u,hu,hc⟩ := UniformBits.certified true f
  refine ⟨t+u,?_,Nat.add_le_add hb hc⟩
  unfold check fromBits
  refine feed ht ?_
  refine feed hu ?_
  rfl

theorem certified (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (U : Matrix (Fin m) (Fin n) ℚ) (v : Fin m → ℚ),
    ∃ t, check U v = some (BoundedTest.check U v,t) ∧
      t ≤ p.eval (rational_linear_system_encoding_size U v) := by
  cases n with
  | zero =>
    refine ⟨C 3,?_⟩
    intro m U v
    rw [eval_C]
    exact aggregate U v 0 (fun j ↦ Fin.elim0 j)
  | succ n =>
    obtain ⟨g,hg⟩ := ObjectiveProjection.certified n
    obtain ⟨q,hq⟩ := interval_spec
    refine ⟨C (n+1)*(g+q.comp (5*g+4))+C (n+1+3),?_⟩
    intro m U v
    rw [eval_add,eval_mul,eval_C,eval_C]
    apply aggregate
    intro j
    obtain ⟨t,w,ht,hw,hb⟩ := hg U v (some j)
    obtain ⟨u,hu,he⟩ := hq (Projection.project U v (Pi.single j 1))
    refine ⟨t+u,?_,?_⟩
    · rw [coord,readCoord,BoundedTest.coord]
      exact FlagBounded.useTest_spec interval _ _ t u ht hu
    have hs := FlagBounded.serialized _ w hw
    rw [FlagBounded.nested]
    exact Nat.add_le_add ((Nat.le_add_right _ _).trans hb)
      (he.trans (evalMono q (hs.trans (Nat.add_le_add_right
        (Nat.mul_le_mul_left 5 ((Nat.le_add_left _ _).trans hb)) 4))))

theorem sound {t : ℕ} (h : check A b = some (true, t)) :
    IsCompact (rational_matrix_polyhedron A b) := by
  obtain ⟨_,hp⟩ := certified n
  obtain ⟨_,ht,_⟩ := hp A b
  rw [ht,Option.some.injEq,Prod.mk.injEq] at h
  exact BoundedTest.sound A b h.1

end FlatnessBits.SerializedBounded
