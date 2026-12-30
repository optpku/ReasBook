/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerWireStage

namespace FlatnessBits.LayerWireRun
open Binary BranchSearch Polynomial
open DescentControl (Eligible)
open ProjectionPolynomial (size)
variable {m n : ℕ}
open LayerFeedstock (reader)
open DescentShared (raw)
open LayerWireStage (source)

/-- Actual subtotals returned by the decoder/projection, signed writer,
matrix and record reader, and the downstream bit routine respectively.
No charge for unstaged host operations is inferred from these subtotals. -/
def pipe {α : Type} (stage : Option (α × ℕ)) (emit : α → Bits × ℕ) (f : BitRoutine) := do
  let (r,t) ← stage
  let (ys,u) := emit r
  let (zs,v) ← IndexedCode.compute f ys
  return (zs,t+u+v)

def boot (n : ℕ) (xs : Bits) := pipe (source n xs) LayerMaterial.emit (reader n)

theorem stage_cost {α : Type} {stage : Option (α × ℕ)} {emit : α → Bits × ℕ} {f : BitRoutine}
    {p q z : Polynomial ℕ} {s : ℕ} {data : α → Bits} {out : Bits}
    (he : ∀ r, QueueBuild.Writes (emit r) (data r) z)
    (hq : ∀ i, q.eval i = f.fuel i)
    (hs : ∃ r t, stage = some (r,t) ∧ f.Emits (data r) out ∧ t + (data r).length ≤ p.eval s) :
    ∃ w, pipe stage emit f = some (out,w) ∧ out.length < w ∧
      w ≤ (p + z.comp p + q.comp p).eval s := by
  obtain ⟨r,t,ht,ha,bt⟩ := hs
  obtain ⟨u,hu,bu⟩ := he r
  obtain ⟨v,hv,hl,bv⟩ := IndexedCode.measured ha
  refine ⟨t+u+v,?_,hl.trans_le (Nat.le_add_left _ _),?_⟩
  · simp only [pipe,ht,hu,hv,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  · rw [← hq] at bv
    have h : (data r).length ≤ p.eval s := (Nat.le_add_left _ _).trans bt
    rw [eval_add,eval_add,eval_comp,eval_comp]
    exact Nat.add_le_add (Nat.add_le_add ((Nat.le_add_right _ _).trans bt) (bu.trans (evalMono _ h)))
      (bv.trans (evalMono _ h))

theorem boot_ok (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ),
    IsCompact (rational_matrix_polyhedron A b) → ∀ d, Eligible A b d →
    ∃ t, boot n (DirectionBits.input A b d) = some (raw A b d,t) ∧
      (raw A b d).length < t ∧ t ≤ p.eval (size A b d) := by
  obtain ⟨p,hp⟩ := LayerWireStage.certified n
  obtain ⟨q,hq⟩ := (reader n).polynomial
  refine ⟨p + LayerMaterial.budget.comp p + q.comp p,?_⟩
  intro m A b hc d hd
  exact stage_cost (p := p) (s := size A b d) (f := reader n) (emit := LayerMaterial.emit)
    (data := LayerShare.input) (stage := source n (DirectionBits.input A b d))
    (out := raw A b d) LayerMaterial.certified hq (hp A b hc d hd)

def launch (n : ℕ) (f : BitRoutine) (xs : Bits) := do
  let (ys,v) ← boot n xs
  let (zs,w) ← IndexedCode.compute f ys
  return (zs,v+w)

theorem charged (n : ℕ) (f : BitRoutine) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ),
    IsCompact (rational_matrix_polyhedron A b) → ∀ d, Eligible A b d →
    ∀ y, f.Emits (raw A b d) y → ∃ t,
      launch n f (DirectionBits.input A b d) = some (y,t) ∧
      y.length < t ∧ t ≤ p.eval (size A b d) := by
  obtain ⟨p,hp⟩ := boot_ok n
  obtain ⟨q,hq⟩ := f.polynomial
  refine ⟨p + q.comp p,?_⟩
  intro m A b hc d hd y he
  obtain ⟨v,hv,hl,bv⟩ := hp A b hc d hd
  obtain ⟨w,hw,hy,bw⟩ := IndexedCode.measured he
  refine ⟨v+w,?_,hy.trans_le (Nat.le_add_left _ _),?_⟩
  · simp only [launch,hv,hw,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  · rw [← hq] at bw
    rw [eval_add,eval_comp]
    exact Nat.add_le_add bv (bw.trans (evalMono _ (hl.le.trans bv)))

end FlatnessBits.LayerWireRun
