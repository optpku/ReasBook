/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

module

public import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap02.section_2_14.ch2_sec2_14_definition_2_55.StableSetCovering

public import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap02.section_2_14.ch2_sec2_14_proposition_2_25
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Real.Archimedean
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

public section

namespace SimpleGraph.Exercise215

open StableSetColoring

variable {V : Type*} [Fintype V] (G : SimpleGraph V) (C : Type*) [Fintype C]

/-- The first relaxation uses one variable per maximal stable set. -/
def stableValues : Set ℝ :=
  {r | ∃ x : maximalStableSets G → ℝ,
    (∀ S, 0 ≤ x S ∧ x S ≤ 1) ∧
    (∀ v, 1 ≤ (maximalStableSetsContaining G v).sum x) ∧ ∑ S, x S = r}

/-- The edge bound in the second LP is one, and the linking bound is y. -/
def nodeValues : Set ℝ :=
  {r | ∃ x : V → C → ℝ, ∃ y : C → ℝ,
    (∀ v c, 0 ≤ x v c ∧ x v c ≤ 1) ∧ (∀ c, 0 ≤ y c) ∧
    (∀ v w, G.Adj v w → ∀ c, x v c + x w c ≤ 1) ∧
    (∀ v c, x v c ≤ y c) ∧ (∀ v, ∑ c, x v c = 1) ∧ ∑ c, y c = r}

omit [Fintype V] in
private theorem embed_palette (h : G.chromaticNumber.toNat ≤ Fintype.card C) :
    Nonempty (Fin G.chromaticNumber.toNat ↪ C) :=
  Function.Embedding.nonempty_of_card_le (by simpa using h)

/-- The integer comparison works with any sufficiently large palette.
The unused colors can be given usage zero. -/
theorem integer_optima (h : G.chromaticNumber.toNat ≤ Fintype.card C) :
    IsLeast (StableSetColoring.objectiveValues G) (G.chromaticNumber.toNat : ℤ) ∧
    IsLeast (@NodeColoring.objectiveValues V C _ G) (G.chromaticNumber.toNat : ℤ) := by
  refine ⟨stableSetColoring_optimalValue_eq_chromaticNumber G, ?_⟩
  obtain ⟨e⟩ := embed_palette G C h
  obtain ⟨x,y,hxy,hle⟩ := NodeColoring.exists_feasible_objective_le_ofRecoloring
    (colorable_chromaticNumber_of_fintype G).some e
  refine ⟨NodeColoring.mem_objectiveValues_iff.mpr ⟨x,y,hxy, le_antisymm
    (by simpa using hle) (NodeColoring.chromaticNumber_le_objective_of_feasible hxy)⟩, ?_⟩
  intro r hr
  obtain ⟨_,_,h',rfl⟩ := NodeColoring.mem_objectiveValues_iff.mp hr
  exact NodeColoring.chromaticNumber_le_objective_of_feasible h'

/-- In the printed IP only the vertex indicators need to be binary.
The color-usage variables can be arbitrary nonnegative reals. -/
def nodeIntegerValues : Set ℝ :=
  {r | ∃ x : V → C → ℤ, ∃ y : C → ℝ,
    (∀ v c, x v c = 0 ∨ x v c = 1) ∧ (∀ c, 0 ≤ y c) ∧
    (∀ v w, G.Adj v w → ∀ c, x v c + x w c ≤ 1) ∧
    (∀ v c, (x v c : ℝ) ≤ y c) ∧ (∀ v, ∑ c, x v c = 1) ∧ ∑ c, y c = r}

theorem printed_integer_optima (h : G.chromaticNumber.toNat ≤ Fintype.card C) :
    IsLeast (StableSetColoring.objectiveValues G) (G.chromaticNumber.toNat : ℤ) ∧
    IsLeast (nodeIntegerValues G C) (G.chromaticNumber.toNat : ℝ) := by
  obtain ⟨hstable,hnode⟩ := integer_optima G C h
  refine ⟨hstable, ?_, ?_⟩
  · obtain ⟨x,z,hxz,hz⟩ := NodeColoring.mem_objectiveValues_iff.mp hnode.1
    rw [NodeColoring.feasible_iff] at hxz
    refine ⟨x,fun c => (z c : ℝ),hxz.2.2.2.1,?_,hxz.1,?_,hxz.2.2.1,?_⟩
    · intro c; rcases hxz.2.2.2.2 c with e|e <;> simp [e]
    · intro v c; dsimp; exact_mod_cast hxz.2.1 v c
    · rw [NodeColoring.objective_def] at hz
      dsimp; exact_mod_cast hz
  · rintro _ ⟨x,y,hx,hy,hadj,hlink,hsum,rfl⟩
    let z : C → ℤ := fun c => if 1 ≤ y c then 1 else 0
    have hz : NodeColoring.feasible G x z := by
      rw [NodeColoring.feasible_iff]
      refine ⟨hadj, ?_, hsum, hx, ?_⟩
      · intro v c
        rcases hx v c with e|e
        · rw [e]; unfold z; split <;> simp
        · have h1 := hlink v c
          rw [e, Int.cast_one] at h1
          simp [e,z,h1]
      · intro c; unfold z; split <;> simp
    have hle := NodeColoring.chromaticNumber_le_objective_of_feasible hz
    rw [NodeColoring.objective_def] at hle
    refine le_trans (b := ∑ c, (z c : ℝ)) (by exact_mod_cast hle) ?_
    apply Finset.sum_le_sum
    intro c _
    unfold z; split
    · simpa
    · simpa using hy c

theorem stable_nonempty : (stableValues G).Nonempty := by
  obtain ⟨z,hz,_⟩ := StableSetColoring.mem_objectiveValues_iff.mp
    (stableSetColoring_optimalValue_eq_chromaticNumber G).1
  rw [StableSetColoring.feasible_iff] at hz
  refine ⟨_, (fun S => (z S : ℝ)), ?_, ?_, rfl⟩
  · intro S; rcases hz.1 S with h|h <;> simp [h]
  · intro v; exact_mod_cast hz.2 v

/-- An empty graph on no vertices costs zero. With vertices, spreading
each assignment uniformly over all colors attains the lower bound one. -/
theorem node_optimum (h : G.chromaticNumber.toNat ≤ Fintype.card C) :
    IsLeast (nodeValues G C) (if Fintype.card V = 0 then 0 else 1) := by
  classical
  by_cases hempty : Fintype.card V = 0
  · rw [if_pos hempty]
    letI : IsEmpty V := Fintype.card_eq_zero_iff.mp hempty
    constructor
    · refine ⟨fun _ _ => 0, fun _ => 0, ?_⟩
      simp
    · rintro r ⟨x,y,_,hy,_,_,_,rfl⟩
      exact Finset.sum_nonneg fun c _ => hy c
  rw [if_neg hempty]
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hempty)
  obtain ⟨e⟩ := embed_palette G C h
  let κ := (colorable_chromaticNumber_of_fintype G).some
  have hC : 0 < Fintype.card C := Fintype.card_pos_iff.mpr ⟨e (κ v)⟩
  have h1 : (1 : ℝ) ≤ Fintype.card C := by exact_mod_cast hC
  have hp : (0 : ℝ) < Fintype.card C := by exact_mod_cast hC
  have hsum : (∑ _ : C, (1 : ℝ) / Fintype.card C) = 1 := by
    simp [nsmul_eq_mul, hp.ne']
  constructor
  · refine ⟨fun _ _ => 1 / Fintype.card C, fun _ => 1 / Fintype.card C,
      fun _ _ => ⟨div_nonneg zero_le_one hp.le, (div_le_iff₀ hp).mpr (by simpa using h1)⟩,
      fun _ => div_nonneg zero_le_one hp.le, ?_, fun _ _ => le_rfl, fun _ => hsum, hsum⟩
    intro u w hu c
    have htwo : 1 < Fintype.card C :=
      Fintype.one_lt_card_iff.mpr ⟨e (κ u), e (κ w), e.injective.ne (κ.valid hu)⟩
    have ht : (2 : ℝ) ≤ Fintype.card C := by exact_mod_cast htwo
    rw [← add_div, div_le_iff₀ hp]
    linarith
  · rintro _ ⟨x,y,_,_,_,hxy,hx,rfl⟩
    exact (hx v).symm.le.trans (Finset.sum_le_sum fun c _ => hxy v c)

private theorem node_inf (h : G.chromaticNumber.toNat ≤ Fintype.card C) :
    sInf (nodeValues G C) = if Fintype.card V = 0 then 0 else 1 :=
  (node_optimum G C h).csInf_eq

theorem lp_comparison (h : G.chromaticNumber.toNat ≤ Fintype.card C) :
    sInf (nodeValues G C) ≤ sInf (stableValues G) := by
  rw [node_inf G C h]
  apply le_csInf (stable_nonempty G)
  rintro _ ⟨x,hx,hv,rfl⟩
  split
  · exact Finset.sum_nonneg (fun _ _ => (hx _).1)
  · rename_i hn
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hn)
    exact (hv v).trans (Finset.sum_le_univ_sum_of_nonneg (fun S => (hx S).1))

/-- Every graph with an edge gives a strict gap: its endpoints index
disjoint families of maximal stable sets. -/
theorem lp_strict_of_edge (h : G.chromaticNumber.toNat ≤ Fintype.card C)
    {v w : V} (he : G.Adj v w) :
    sInf (nodeValues G C) < sInf (stableValues G) := by
  classical
  have hdis : Disjoint (maximalStableSetsContaining G v) (maximalStableSetsContaining G w) := by
    apply Finset.disjoint_left.mpr
    intro S hv hw
    have hi := ((mem_maximalStableSets_iff G S).mp S.2).1
    exact hi (mem_maximalStableSetsContaining_iff.mp hv)
      (mem_maximalStableSetsContaining_iff.mp hw) he.ne he
  refine lt_of_lt_of_le (b := (2 : ℝ)) ?_ (le_csInf (stable_nonempty G) ?_)
  · rw [node_inf G C h]; split <;> norm_num
  · rintro _ ⟨x,hx,hcover,rfl⟩
    have hle := Finset.sum_le_univ_sum_of_nonneg
      (s := maximalStableSetsContaining G v ∪ maximalStableSetsContaining G w)
      (f := x) (fun S => (hx S).1)
    rw [Finset.sum_union hdis] at hle
    linarith [hcover v,hcover w]

theorem strict_example :
    sInf (nodeValues (⊤ : SimpleGraph (Fin 2)) (Fin 2)) <
      sInf (stableValues (⊤ : SimpleGraph (Fin 2))) :=
  lp_strict_of_edge _ _ (ENat.toNat_le_of_le_coe SimpleGraph.chromaticNumber_le_card)
    (v := 0) (w := 1) (by simp)

end SimpleGraph.Exercise215

end
