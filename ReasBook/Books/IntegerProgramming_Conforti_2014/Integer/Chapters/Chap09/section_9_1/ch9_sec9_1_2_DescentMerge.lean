/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DescentRoot
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DescentDispatch

namespace FlatnessBits.DescentMerge
open Binary LiftPath DescentExit DescentSplice DescentJobs FieldBranch BitRoutine DescentControl
variable {m n : ℕ}

def family (s : ℕ → Step) : ℕ → BitRoutine
  | 0 => LayerControl.reject
  | j+1 => (s j).prepare.seq (runner (DescentCompact.compact s j))

theorem projection (s : ℕ → Step) (k : ℕ) (hs : ∀ j < k, DescentControl.Valid j (s j)) :
    PortCell.Projection k (DescentDispatch.dispatch k (family s)) := by
  intro r hr d _ vs w he
  have hb := LayerInvoice.projection r.s hr.1.1 d.val d.2.1 vs w he
  have hn := r.path.dimension
  apply DescentDispatch.dispatched (family s) r.s hn
  obtain ⟨⟨m,_|j,A,b⟩,e,p⟩ := r
  · exact False.elim ((Nat.lt_irrefl 0) hr.2)
  change j+1 ≤ k at hn
  have hv := hs j (by omega)
  exact chain (hv.prepare A b hr.1.1 d.val (.inr ⟨d,rfl⟩))
    (DescentProjection.projected (DescentCompact.compiled s j (fun i hi => hs i (by omega)))
      A b d.val hb)

/-- Conditional compilation theorem. The arithmetic routines still have to
be implemented and proved for the appropriate dimensions. -/
theorem compose (s : ℕ → Step) (k : ℕ) (hs : ∀ j < k, DescentControl.Valid j (s j))
    {ell : BitRoutine} (ha : PortCell.Ellipsoid k ell) : LenstraSearch k :=
  PortCell.compose (DescentRoot.initial s k hs) ha (projection s k hs)

end FlatnessBits.DescentMerge
