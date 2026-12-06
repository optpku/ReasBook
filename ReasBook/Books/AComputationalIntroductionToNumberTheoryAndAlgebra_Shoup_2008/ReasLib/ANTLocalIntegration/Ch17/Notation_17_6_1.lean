/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Theorem_17_2_3
@[expose] public section
open Polynomial
namespace ANTLocal.Ch17
noncomputable def EEA {F : Type*} [Field F] [DecidableEq F]
    (g h : F[X]) (hg : g ≠ 0) (hdeg : h.degree ≤ g.degree) :
    List (F[X] × F[X] × F[X]) :=
  let l := Classical.choose (euclidean_trace_exists g h hg hdeg)
  let r := Classical.choose (Classical.choose_spec (euclidean_trace_exists g h hg hdeg))
  let q := Classical.choose (Classical.choose_spec
    (Classical.choose_spec (euclidean_trace_exists g h hg hdeg)))
  List.ofFn (fun i : Fin (l+2) ↦ (r i.val,bezoutS q i.val,bezoutT q i.val))
theorem EEA_has_source_trace {F : Type*} [Field F] [DecidableEq F]
    (g h : F[X]) (hg : g ≠ 0) (hdeg : h.degree ≤ g.degree) :
    ∃ (l : ℕ) (r q : ℕ → F[X]), EuclideanTrace g h l r q ∧
      EEA g h hg hdeg=List.ofFn
        (fun i : Fin (l+2) ↦ (r i.val,bezoutS q i.val,bezoutT q i.val)) := by sorry
end ANTLocal.Ch17
