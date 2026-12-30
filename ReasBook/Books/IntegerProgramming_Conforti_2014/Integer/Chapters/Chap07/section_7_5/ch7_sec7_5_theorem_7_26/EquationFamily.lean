/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.EquationSelect

/-! A verified equation yields a well-described reduced family and an
opaque separation procedure with a uniform bound. No description of the
original set is passed to this procedure. -/
namespace EllipsoidCut.Grid.Eliminate
open EncodingSize FixedQuery Opaque
open scoped Matrix
variable {n m : ℕ}

lemma reduced_family {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i+1))}
    (h : IsWellDescribedFamily len (fun i => dim i+1) P) (s : ∀ i, Chart (dim i))
    (hs : Rate len (fun i => size (s i))) :
    IsWellDescribedFamily len dim (fun i => reduced (s i) (P i)) := by
  obtain ⟨a,ha⟩ := (isWellDescribedFamily_iff _ _ _).mp h
  have hl : Rate len len := Rate.small fun _ => le_rfl
  have hn : Rate len dim := Rate.small fun i => (Nat.le_succ _).trans (ha i).1
  have hu := hl.eval a
  obtain ⟨σ,hσ⟩ := row_rate hn hs (((hn.add (Rate.const len 1)).mul hu).add hu)
  refine (isWellDescribedFamily_iff _ _ _).mpr ⟨σ,fun i => ?_⟩
  obtain ⟨hd,m,A,b,e,hA,hb⟩ := ha i
  let g := fun j => changeRow (s i) (A j) (b j)
  let M : Matrix (Fin m) (Fin (dim i)) ℚ := Matrix.of (fun j => (g j).1.1)
  let v := fun j => (g j).1.2
  have hw (j) : rationalVector (M j)+rational (v j) ≤ σ.eval (len i) :=
    (written (s i) (A j) (b j)).trans ((row_le _ (Nat.add_le_add (vec_le (hA j)) (hb j))).trans
      (hσ i))
  refine ⟨(Nat.le_succ _).trans hd,m,M,v,?_,fun j l =>
    (coord_bits _ _).trans ((Nat.le_add_right _ _).trans (hw j)),
    fun j => (Nat.le_add_left _ _).trans (hw j)⟩
  rw [e]
  ext y
  simp only [reduced,Set.mem_setOf_eq,mem_rational_matrix_polyhedron]
  change (∀ j, realVec (A j) ⬝ᵥ embed (s i) y ≤ (b j:ℝ)) ↔
    ∀ j, realVec (M j) ⬝ᵥ y ≤ (v j:ℝ)
  exact forall_congr' fun j => (transfer _ _ _ _).symm

lemma reduced_bounded {P : Set (V (n+1))} (h : Chart n) (hb : Bornology.IsBounded P) :
    Bornology.IsBounded (reduced h P) := by
  obtain ⟨B,hB⟩ := isBounded_iff_forall_norm_le.mp hb
  refine isBounded_iff_forall_norm_le.mpr ⟨max B 0,fun y hy => ?_⟩
  refine (pi_norm_le_iff_of_nonneg (le_max_right _ _)).mpr (fun j => ?_)
  rw [← unembed h y]
  exact (norm_le_pi_norm (embed h y) (h.i.succAbove j)).trans
    ((hB _ hy).trans (le_max_left _ _))

lemma compiled_rate {ι : Type*} {len dim : ι → ℕ} (hd : ∀ i, dim i ≤ len i)
    (s : ∀ i, Chart (dim i)) (hs : Rate len (fun i => size (s i)))
    (p : ∀ i, Source (dim i+1)) (π : Polynomial ℕ)
    (speed : ∀ i x, ((p i).ask x).2 ≤ π.eval (len i+rationalVector x)) :
    ∃ σ : Polynomial ℕ, ∀ i q, ((compile (s i) (p i)).ask q).2 ≤
      σ.eval (len i+rationalVector q) := by
  let I := Σ i, Vec (dim i)
  have ht : Rate (fun z : I => len z.1) (fun z => size (s z.1)) := by
    obtain ⟨a,ha⟩ := hs
    exact ⟨a,fun z => ha z.1⟩
  obtain ⟨σ,hσ⟩ := call_rate (Q:=fun z : I => rationalVector z.2) π (fun z => hd z.1) ht
  exact ⟨σ,fun i y => (call_le (s i) _ _ π (speed i) y).trans (hσ ⟨i,y⟩)⟩

def run (r : Parameters) (L : ℕ) (p : Source (n+1)) (h : Chart n) (c : Vec (n+1)) :
    Option (Axis.Result (n+1)) × ℕ :=
  let u := objective h c
  let z := Callback.convertPlan r L (compile h p).code u.1.1
  let w := u.2+z.2+3
  match z.1 with
  | none => (none,w)
  | some (x,_) =>
    let v := restore h c x
    (some v.1,w+v.2)

def totalCost (σ : Polynomial ℕ) (L n S C : ℕ) :=
  let g := rowCost n S (C+2)
  let w := σ.eval (L+g)
  g+w+3+backCost n S C w

lemma back_mono (n S C : ℕ) : Monotone (backCost n S C) := by
  intro x y h
  dsimp only [backCost,extendCost,fieldBits,Cell.cap,QueryBits.bound]
  gcongr

lemma total_rate {ι : Type*} {L d S C : ι → ℕ} (hd : ∀ i, d i ≤ L i)
    (hs : Rate L S) (σ : Polynomial ℕ) :
    Rate (fun i => L i+C i) (fun i => totalCost σ (L i) (d i) (S i) (C i)) := by
  let X := fun i => L i+C i
  have l : Rate X L := Rate.small fun _ => Nat.le_add_right _ _
  have n : Rate X d := Rate.small fun i => (hd i).trans (Nat.le_add_right _ _)
  have c : Rate X C := Rate.small fun _ => Nat.le_add_left _ _
  have s : Rate X S := by
    obtain ⟨a,ha⟩ := hs
    exact ⟨a,fun i => (ha i).trans (poly_mono a (Nat.le_add_right _ _))⟩
  have g := row_rate n s (c.add (Rate.const X 2))
  have w := (l.add g).eval σ
  exact ((g.add w).add (Rate.const X 3)).add (back_rate n s c w)

lemma run_spec (r : Parameters) (L : ℕ) (p : Source (n+1)) (h : Chart n) (c : Vec (n+1))
    {P : Set (V (n+1))} (hv : h.Valid P) (σ : Polynomial ℕ)
    (ha : let g := (objective h c).1.1
          let z := Callback.convertPlan r L (compile h p).code g
          ∃ x, z.1 = some (x,g ⬝ᵥ x) ∧ Optimizes (reduced h P) g (.vertex x) ∧
            z.2 ≤ σ.eval (L+rationalVector g)) :
    (∃ y, (run r L p h c).1 = some y ∧ Axis.Correct P c y) ∧
    (run r L p h c).2 ≤ totalCost σ L n (size h) (rationalVector c) := by
  obtain ⟨x,he,ho,hc⟩ := ha
  have hu := row_le h (g:=c) (b:=0) (Nat.add_le_add_left (show rational 0 ≤ 2 by decide)
    (rationalVector c))
  have hg := (Nat.le_add_right _ _).trans ((written h c 0).trans hu)
  have hw := hc.trans (poly_mono σ (Nat.add_le_add_left hg _))
  have hx := (Nat.le_add_right _ _).trans ((Callback.conversion_size he).trans hw)
  have ht := (restore_le h c x).trans (back_mono _ _ _ hx)
  simp only [run,he,totalCost]
  exact ⟨⟨_,rfl,restore_ok hv c ho⟩,Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hu hw) _) ht⟩

end EllipsoidCut.Grid.Eliminate
