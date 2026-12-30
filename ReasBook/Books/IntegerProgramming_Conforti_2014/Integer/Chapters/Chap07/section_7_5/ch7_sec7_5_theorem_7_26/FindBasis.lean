/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.PivotCost

/-! The n adaptive pairs of rational queries in Claim 1. -/
namespace EllipsoidCut.Grid.Frame
open EncodingSize FixedQuery
open scoped Matrix
variable {n : ℕ}

def build (H : ℕ) (p : Plan n) (x : Vec n) : ℕ → Table n × ℕ
  | 0 => (start x,1+n*(rationalVector x+n*(n+4)))
  | k+1 =>
    let t := build H p x k
    if h : k < n then
      let i : Fin n := ⟨k,h⟩
      let y := select H p x (t.1.row i)
      let r := pivot t.1 i y.1 x
      (r.1,t.2+(2*(n+1)+y.2+r.2))
    else t

def stage (π : Polynomial ℕ) (n L H C : ℕ) :=
  let w := prodBits n H C
  let a := askCost π n L H C
  2*(n+1)+(a+a+C+(Cell.cap w+w)+H+1)+pivotCost n H C

def RowsSmall (P : Set (V n)) (H C : ℕ) :=
  ∀ {k : ℕ} {x : Vec n} {t : Table n}, Valid P H x k t → rationalVector x ≤ H →
    ∀ i, rationalVector (t.row i) ≤ C

lemma build_spec {H L C : ℕ} {P : Set (V n)} (h : Body P H) (s : LinearOptimizationSolver P)
    (π : Polynomial ℕ) (speed : ∀ q, (s.program.run q).2 ≤ π.eval (L+rationalVector q))
    (hr : RowsSmall P H C) {x : Vec n} (hx : realVec x ∈ P) (hw : rationalVector x ≤ H)
    (k : ℕ) (hk : k ≤ n) :
    Valid P H x k (build H s.program x k).1 ∧
      (build H s.program x k).2 ≤ 1+n*(H+n*(n+4))+k*stage π n L H C := by
  induction k with
  | zero =>
    rw [build,Nat.zero_mul,add_zero]
    exact ⟨start_valid hx hw,Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right hw _)) _⟩
  | succ k ih =>
    obtain ⟨hv,ht⟩ := ih (by omega)
    let t := (build H s.program x k).1
    let i := (⟨k,hk⟩ : Fin n)
    let a := t.row i
    have ne : a ≠ 0 := by
      have e : a i = 1 := (hv.tail i i le_rfl).trans (if_pos rfl)
      intro h0
      simp [h0] at e
    have ha : rationalVector a ≤ C := hr hv hw i
    obtain ⟨hy,wy,he⟩ := select_spec h s x a ne
    have hc : (select H s.program x a).2 ≤
        askCost π n L H C+askCost π n L H C+C+(Cell.cap (prodBits n H C)+prodBits n H C)+H+1 := by
      have hm := (ask_spec h s a).2
      exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add (ask_le h s π speed ha)
          (ask_le h s π speed (show rationalVector (-a) ≤ C by rwa [neg_length]))) ha)
        (put_le (prod_safe ha hw hm))) wy) _
    rw [build,dif_pos (show k < n from hk),Nat.succ_mul k,← Nat.add_assoc _ (k * stage π n L H C)]
    exact ⟨pivot_valid (i:=i) hv hy wy he,Nat.add_le_add ht (Nat.add_le_add
      (Nat.add_le_add_left hc _) (pivot_le (i:=i) hv hw wy (hr hv hw)))⟩

def points (x : Vec n) (t : Table n) : Fin (n+1) → Vec n := Fin.cons x t.pt

lemma spans {P : Set (V n)} {H : ℕ} {x : Vec n} {t : Table n} (h : Valid P H x n t) :
    affineSpan ℝ (Set.range (realVec ∘ points x t)) = ⊤ := by
  let A := affineSpan ℝ (Set.range (realVec ∘ points x t))
  have hx : realVec x ∈ A := mem_affineSpan ℝ ⟨0,by simp [points]⟩
  have hy (i) : realVec (t.pt i) ∈ A := mem_affineSpan ℝ ⟨Fin.succ i,by simp [points]⟩
  apply (AffineSubspace.direction_eq_top_iff_of_nonempty (show (A : Set (V n)).Nonempty from ⟨_,hx⟩)).mp
  by_contra hn
  obtain ⟨f,hf,he⟩ := A.direction.exists_le_ker_of_lt_top (lt_of_le_of_ne le_top hn)
  obtain ⟨u,rfl⟩ := exists_eq_dotProductBilin f
  have hu : u = 0 := by
    apply h.trivial
    · exact fun j hj => False.elim ((not_le.mpr j.isLt) hj)
    · intro j _
      rw [cast_sub]
      exact he (A.vsub_mem_direction (hy j) hx)
  exact hf (by rw [hu,map_zero])

def basis (H : ℕ) (p : Plan n) :=
  let x := ask H p 0
  let r := build H p x.1 n
  (points x.1 r.1,2*n+x.2+r.2)

def basisCost (π : Polynomial ℕ) (n L H C : ℕ) :=
  2*n+askCost π n L H (n*2)+(1+n*(H+n*(n+4))+n*stage π n L H C)

lemma basis_spec {H L C : ℕ} {P : Set (V n)} (h : Body P H) (s : LinearOptimizationSolver P)
    (π : Polynomial ℕ) (speed : ∀ q, (s.program.run q).2 ≤ π.eval (L+rationalVector q))
    (hr : RowsSmall P H C) :
    let b := basis H s.program
    AffineIndependent ℝ (realVec ∘ b.1) ∧ affineSpan ℝ (Set.range (realVec ∘ b.1)) = ⊤ ∧
    (∀ j, realVec (b.1 j) ∈ P ∧ rationalVector (b.1 j) ≤ H) ∧ b.2 ≤ basisCost π n L H C := by
  obtain ⟨hx,hw⟩ := ask_spec h s 0
  obtain ⟨hv,hb⟩ := build_spec h s π speed hr hx.1 hw n le_rfl
  have he : affineSpan ℝ (Set.range (realVec ∘ (basis H s.program).1)) = ⊤ := spans hv
  refine ⟨?_,he,?_,Nat.add_le_add (Nat.add_le_add_left
    (ask_le h s π speed (c:=0) (C:=n*2) (vec_le fun _ => by change rational 0 ≤ 2; decide)) _) hb⟩
  · rw [affineIndependent_iff_le_finrank_vectorSpan ℝ _ (Fintype.card_fin _),
      AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ _ _ he]
    simp
  · intro j
    cases j using Fin.cases with
    | zero => simpa [basis,points] using And.intro hx.1 hw
    | succ j => simpa [basis,points] using And.intro (hv.mem j) (hv.bits j)

end EllipsoidCut.Grid.Frame
