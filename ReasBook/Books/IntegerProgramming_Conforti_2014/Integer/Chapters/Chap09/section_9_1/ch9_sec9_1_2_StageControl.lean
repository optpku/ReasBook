/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_StageSelect

namespace FlatnessBits.StageControl
open Binary BranchSearch BitRoutine GraphJoin FieldBranch StageSelect
open ChildStep (Ready Prepares)
open DescentControl (label Eligible)
variable {n : ℕ}

def Inspects (n : ℕ) (f : BitRoutine) :=
  ∀ {m : ℕ} (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ),
    IsCompact (rational_matrix_polyhedron A b) → ∀ c t,
    RowClassification.inspect A b (system A b) = some (c,t) →
    f.Emits (system A b) (label A c)

def control (flat g : BitRoutine) :=
  branch (branch (tag true (tag false erase)) erase)
    (branch (StageSelect.full flat g) (tag true g))

def stage (inspect flat g : BitRoutine) :=
  (together inspect MatrixCommit.copyBits).seq (control flat g)

theorem prepared {inspect flat g : BitRoutine}
    (hi : Inspects n inspect) (hf : StageFlat.Correct (n+1) flat) (hg : Projects n g) :
    Prepares n (stage inspect flat g) := by
  intro m A b hc
  obtain ⟨_,hp⟩ := RowClassification.detailed n
  obtain ⟨c,t,ht,_,hv⟩ := hp A b
  have hr := concat (hi A b hc c t ht) (MatrixCommit.copy_spec (system A b))
  cases c with
  | empty =>
    refine ⟨[true,false],chain hr ?_,.inr ⟨frame [],rfl,.inl ⟨hv,rfl⟩⟩⟩
    exact selected _ _ false (selected _ _ false (tagged true (tagged false ⟨1,rfl⟩)))
  | unbounded => exact False.elim (hv.2 hc.isBounded)
  | full =>
    obtain ⟨y,hy,h⟩ := handled hf hg A b hv.2 hc
    exact ⟨y,chain hr (selected _ _ true (selected _ _ false hy)),h⟩
  | fixed i =>
    let d := FixedProjection.direction A i
    have hd : Eligible A b d := .inl ⟨i,hv.2.2.1,rfl⟩
    have he := tagged true (hg A b hc d hd)
    exact ⟨_,chain hr (selected _ _ true (selected _ _ true he)),.inr ⟨_,rfl,.inr ⟨d,hd,rfl⟩⟩⟩

theorem arithmetic (hs : ∃ f, Inspects n f) (hp : ∃ g, Projects n g)
    (hf : FixedDimensionFlatness (n+1)) : ∃ r, Prepares n r := by
  obtain ⟨f,hf'⟩ := hs
  obtain ⟨g,hg⟩ := hp
  obtain ⟨u,hu⟩ := StageFlat.compiled hf
  exact ⟨_,prepared hf' hu hg⟩

end FlatnessBits.StageControl
