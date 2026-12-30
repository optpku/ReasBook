/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SerializedProjection
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RowComparison

/-! The first elimination takes the graph bits just computed by the
machine. The host does not parse them into a graph only to re-emit them.
Subsequent stages still incur all their normal serialization costs. -/
namespace FlatnessBits.GraphConsume

def check (n : ℕ) (xs : Bits) : Option (Bool × ℕ) := do
  let (z,t) ← RoutedTable.step (n+1) xs
  let (s,u) ← SerializedProjection.first z
  let (eq,v) ← RowComparison.check s
  return (eq,t+u+v)

def viaTable {d : ℕ} (s : Projection.System (d + 1)) : Option (Bool × ℕ) := do
  let (z,t) ← SerializedProjection.first s
  let (eq, u) ← RowComparison.check z
  return (eq,t+u)

private theorem feed {α β : Type} {x : Option α} {a : α} {f : α → Option β} {b : Option β}
    (h : x = some a) (e : f a = b) : (x >>= f) = b := by rw [h]; exact e

private theorem conclude (z : Option (Bool × ℕ)) (a b c t : ℕ) (flag : Bool)
    (h : (do
      let (eq, u) ← z
      return (eq, a + b + c + u)) = some (flag, t)) :
    ∃ u, (do
      let (eq,v) ← z
      return (eq,b+c+v)) = some (flag,u) ∧ t = a+u := by
  rcases z with _ | ⟨f,v⟩
  · contradiction
  · simp only [Option.pure_def,Option.bind_eq_bind,Option.bind_some,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨b+c+v,rfl,by omega⟩

theorem saved {n : ℕ} (s : Projection.System (n + 1 + 1)) {flag : Bool} {t : ℕ}
    (h : viaTable s = some (flag, t)) :
    ∃ a u, EmitSystem.run ⟨s.m,n+2,s.A,s.b⟩ = some (system s.A s.b,a) ∧
      check n (system s.A s.b) = some (flag,u) ∧ t = a+u := by
  obtain ⟨a,ha,_⟩ := EmitSystem.linear ⟨s.m,n+2,s.A,s.b⟩
  change EmitSystem.run ⟨s.m,n+2,s.A,s.b⟩ = some (system s.A s.b,a) at ha
  obtain ⟨b,hb,_⟩ := RoutedTable.step_spec s.A s.b
  obtain ⟨c,hc,_⟩ := SerializedProjection.first_spec (Projection.step s.A s.b)
  have he : SerializedProjection.first s =
      some (Projection.first (Projection.step s.A s.b),a+b+c) := by
    rw [SerializedProjection.first]
    refine feed ha ?_
    refine feed hb ?_
    refine feed hc ?_
    rfl
  rw [viaTable,he] at h
  obtain ⟨u,hu,ht⟩ := conclude (RowComparison.check (Projection.first (Projection.step s.A s.b)))
    a b c t flag h
  refine ⟨a,u,ha,?_,ht⟩
  rw [check]
  refine feed hb ?_
  refine feed hc ?_
  exact hu

end FlatnessBits.GraphConsume
