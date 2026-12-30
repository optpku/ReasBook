/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.UniformScan

/-! Recover the homogeneous polar tests from the zero-objective path of
the original ray scan and vertex tournament. A tournament test on this
path contains the difference from the vertex stored at the final leaf. -/
namespace EllipsoidCut.Grid.Replay
open EncodingSize FixedQuery Homogeneous
open scoped Matrix
variable {n m k t : ℕ}

def Description (S : Set (V n)) (p : Plan n) (d B : ℕ) :=
  ∃ m : ℕ, ∃ A : Matrix (Fin m) (Fin n) ℚ, ∃ b : Fin m → ℚ,
    S = rational_matrix_polyhedron A b ∧ p = table A b ∧ m ≤ d ∧
    (∀ i j, rational (A i j) ≤ B) ∧ ∀ i, rational (b i) ≤ B

lemma nil (d B : ℕ) : Description (Set.univ : Set (V n)) (.emit .inside) d B := by
  refine ⟨0,0,0,?_,rfl,Nat.zero_le _,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  ext x
  simp [mem_rational_matrix_polyhedron]

lemma prepend {S : Set (V n)} {p : Plan n} {d D B : ℕ} (h : Description S p d B)
    {a : Vec n} {b : ℚ} (ha : rationalVector a ≤ B) (hb : rational b ≤ B) (hd : d < D) :
    Description {u ∈ S | realVec a ⬝ᵥ u ≤ (b : ℝ)} (addRow a b p) D B := by
  obtain ⟨m,A,c,rfl,rfl,hm,hw,hv⟩ := h
  let M : Matrix (Fin (m+1)) (Fin n) ℚ := Matrix.of (Fin.cons a (fun i => A i))
  let v : Fin (m+1) → ℚ := Fin.cons b c
  have h0 : M 0 = a := by funext; simp [M]
  have hs (j : Fin m) : M j.succ = A j := by funext; simp [M]
  refine ⟨m+1,M,v,?_,?_,by omega,?_,?_⟩
  · ext x
    simp only [Set.mem_setOf_eq,mem_rational_matrix_polyhedron]
    change ((∀ i, realVec (A i) ⬝ᵥ x ≤ (c i:ℝ)) ∧ _) ↔ ∀ j, realVec (M j) ⬝ᵥ x ≤ (v j:ℝ)
    rw [and_comm, Fin.forall_fin_succ]
    simp only [h0,hs,v,Fin.cons_zero,Fin.cons_succ]
  · have aux (l : List (Fin m)) : rows M v (l.map Fin.succ) = rows A c l := by
      induction l with
      | nil => rfl
      | cons i is ih => simp [rows,hs,v] at ih ⊢; exact ih
    simp only [table,List.finRange_succ (n:=m),rows,h0,aux,addRow,v,Fin.cons_zero]
  · rw [Fin.forall_fin_succ]
    simp only [h0,hs]
    exact ⟨fun j => (coord_bits _ _).trans ha,hw⟩
  · simp only [Fin.forall_fin_succ,v,Fin.cons_zero,Fin.cons_succ]
    exact ⟨hb,hv⟩

structure Trace (n : ℕ) where
  base : Vec n
  plan : Plan (n+1)
  work : ℕ

def rayRow (a : Vec n) : Vec (n+1) := Fin.cons 0 a
def isRay : Plan n → Bool
  | .emit .unbounded => true
  | _ => false

def decode : Plan n → Trace n
  | .emit (.vertex x) => ⟨x,.emit .inside,2+rationalVector x⟩
  | .emit _ => ⟨0,.emit .inside,2+2*n⟩
  | .test a _ y p =>
    let z := decode p
    if isRay y then
      ⟨z.base,addRow (rayRow a) 0 z.plan,z.work+3*(rationalVector a+6)⟩
    else
      let b := Frame.move a (-z.base)
      ⟨z.base,addRow (lift b.1) 1 z.plan,
       z.work+(3*(rationalVector a+rationalVector z.base+6)+3*b.2)⟩

def width (n U : ℕ) := U+Frame.moveCost n U U+6
def unitCost (n U : ℕ) := 3*(U+U+6)+3*Frame.moveCost n U U

lemma reads (a : Vec n) (y p : Plan n) :
    let d := ((Plan.test a 0 y p).run 0).2
    (p.run 0).2 < d ∧ rationalVector a ≤ d := by
  have ht : ¬(QueryBits.lt 0 (QueryBits.dot 0 a).1).1 = true := by
    rw [QueryBits.lt_iff,QueryBits.dot_eq]; simp
  have h := Slack.dot_reads 0 a
  simp only [Plan.run,if_neg ht]
  omega

lemma pay {d D n U : ℕ} (hd : d < D) :
    d * unitCost n U + unitCost n U ≤ D * unitCost n U := by
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ hd

end EllipsoidCut.Grid.Replay
