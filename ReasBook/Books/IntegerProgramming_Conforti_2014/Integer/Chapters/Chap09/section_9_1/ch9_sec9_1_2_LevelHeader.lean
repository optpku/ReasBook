/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LevelPacked

namespace FlatnessBits.LevelHeader
open BranchSearch Binary Polynomial
variable {m n : ℕ}

open FieldBranch BitRoutine LayerColumns

def trim := PortBatch.guard.seq
  (branch (FieldOps.drop.seq (DescentPacket.wrap false)) MatrixCommit.copyBits)

theorem trimmed (p : Bits) (ps : List PortBatch.Pair) :
    trim.Emits (frame p ++ PortBatch.pack ps) (DescentShared.share p ps) := by
  refine chain (PortBatch.checked p _) ?_
  cases ps with
  | nil => exact selected _ _ false (chain (FieldOps.dropped p []) (DescentPacket.framed []))
  | cons a ps =>
    have h : (!(PortBatch.pack (a :: ps)).isEmpty) = true := by
      rw [PortBatch.pack]
      cases a.1 <;> rfl
    rw [h]
    exact selected _ _ true (MatrixCommit.copy_spec _)

def machine (n : ℕ) := (LayerSplit.matrix n).seq trim

theorem header (c : Cut n) (ps : List PortBatch.Pair) :
    (machine n).Emits (data c.T ++ PortBatch.pack ps)
      (DescentShared.share (ResidualPath.rows c.D) ps) :=
  chain (LayerSplit.header c _) (trimmed _ _)

def run (c : Cut n) (xs : Bits) := do
  let (w,t) := QueueFields.cat (LayerMaterial.matrix c.T) (xs,0)
  let (y,u) ← IndexedCode.compute (machine n) w
  return (y,t+u)

theorem certified (n : ℕ) : ∃ p : Polynomial ℕ, ∀ (c : Cut n) (ps : List PortBatch.Pair) (s : ℕ),
    RestoreSize.matrixSize c.T ≤ s → (PortBatch.pack ps).length ≤ s →
    ∃ t, run c (PortBatch.pack ps) =
      some (DescentShared.share (ResidualPath.rows c.D) ps,t) ∧
      (DescentShared.share (ResidualPath.rows c.D) ps).length < t ∧ t ≤ p.eval s := by
  obtain ⟨p,hp⟩ := (machine n).polynomial
  refine ⟨LevelChildFields.overhead.comp (2*X) + (6*X+3) + p.comp (3*X),?_⟩
  intro c ps s hs hl
  obtain ⟨u,hu,bu⟩ := LayerMaterial.matrix_ok c.T
  obtain ⟨t,ht,bt,ct⟩ := IndexedCode.measured (header c ps)
  rw [← hp,List.length_append] at ct
  have h : (data c.T).length ≤ 2*s := by rw [volume]; omega
  have hb := bu.trans (evalMono _ h)
  have ht' := ct.trans (evalMono p (show (data c.T).length + (PortBatch.pack ps).length ≤
    3*s by omega))
  refine ⟨u+0+(2*((data c.T).length+(PortBatch.pack ps).length)+3)+t,?_,
    bt.trans_le (Nat.le_add_left _ _),?_⟩
  · simp only [run,hu,QueueFields.cat_spec,ht,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  · simp only [eval_add,eval_comp,eval_mul,eval_X,eval_ofNat,LevelChildFields.overhead]
    omega

end FlatnessBits.LevelHeader
