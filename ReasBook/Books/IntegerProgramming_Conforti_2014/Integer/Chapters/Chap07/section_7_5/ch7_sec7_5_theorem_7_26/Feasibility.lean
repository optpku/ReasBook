/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.VertexBounds
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_22

/-! Theorem 7.22, explicit rational systems. In dimension at least two
use the rounded ellipsoid algorithm. In dimension one try the endpoints,
and in dimension zero inspect the unique point. -/
namespace EllipsoidCut.Grid
open EncodingSize
open scoped Matrix
variable {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def length := UniformEllipsoidAlgorithm.rational_linear_system_encoding_size A b

lemma entries : (∀ i j, rational (A i j) ≤ length A b) ∧ (∀ i, rational (b i) ≤ length A b) ∧
    m ≤ length A b := by
  have h (i : Fin m) : rationalVector (A i) ≤ ∑ j, rationalVector (A j) :=
    Finset.single_le_sum (f:=fun j => rationalVector (A j)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  have h' : m ≤ rationalVector b := by
    have h0 (i : Fin m) : 1 ≤ rational (b i) := by rw [rational_eq]; omega
    simpa [rationalVector_eq_sum] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h0 i)
  exact ⟨fun i j => ((coord_bits (A i) j).trans (h i)).trans (Nat.le_add_right _ _),
    fun i => (coord_bits b i).trans (Nat.le_add_left _ _),h'.trans (Nat.le_add_left _ _)⟩

def table := FixedQuery.rows A b (List.finRange m)

lemma table_correct (x : Vec n) :
    FixedQuery.Separates (rational_matrix_polyhedron A b) x (oracle (.direct (table A b)) x) := by
  rw [oracle,SeparationCode.run,FixedQuery.Plan.run_correct]
  apply FixedQuery.rows_correct
  · intro i y hy
    exact (mem_rational_matrix_polyhedron A b y).mp hy i
  · intro h
    exact (mem_rational_matrix_polyhedron A b _).mpr fun i => h i (by simp)

def tableCost (n L Q : ℕ) := L * FixedQuery.rowOverhead (Q+n*L+L) + 1

lemma table_le {Q : ℕ} {x : Vec n} (hx : rationalVector x ≤ Q) :
    ((table A b).run x).2 ≤ tableCost n (length A b) Q := by
  let L := length A b
  let W := FixedQuery.rowOverhead (Q+n*L+L)
  obtain ⟨ha,hb,hm⟩ := entries A b
  have aux (l : List (Fin m)) : ((FixedQuery.rows A b l).run x).2 ≤ l.length * W + 1 := by
    induction l with
    | nil => simp [FixedQuery.rows,FixedQuery.Plan.run,FixedQuery.Action.write]
    | cons i l ih =>
      have h := FixedQuery.addRow_cost (FixedQuery.rows A b l) (A i) (b i) x
      have hq := Nat.add_le_add (Nat.add_le_add hx (vec_le (ha i))) (hb i)
      have hw : FixedQuery.rowOverhead (rationalVector x + rationalVector (A i) + rational (b i)) ≤ W := by
        unfold W L FixedQuery.rowOverhead QueryBits.bound
        gcongr
      rw [List.length_cons,Nat.succ_mul]
      exact h.trans ((Nat.add_le_add hw ih).trans (by omega))
  have h := aux (List.finRange m)
  rw [List.length_finRange] at h
  exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hm) _)

def interpret : Option (Vec n) → EllipsoidFeasibilityOutput n
  | some x => .feasiblePoint (FixedQuery.realVec x)
  | none => .emptyInterior

def candidate (i : Option (Fin m)) (j : Fin n) : Cell :=
  match i with
  | none => Cell.natural 0
  | some l => Cell.div (Cell.read (b l)) (Cell.read (A l j))

def point (i : Option (Fin m)) : Vec n := fun j => (candidate A b i j).val
def endpointSize (L : ℕ) := 2*(L+L+2)+3

lemma candidate_safe (i : Option (Fin m)) (j : Fin n) :
    Cell.Safe (candidate A b i j) (endpointSize (length A b)) := by
  cases i with
  | none => exact (Cell.nat_safe (m:=0) (s:=2) (by decide)).weaken (by unfold endpointSize; omega)
  | some i => exact (Cell.read_safe ((entries A b).2.1 i)).div (Cell.read_safe ((entries A b).1 i j))

def accepted : FixedQuery.Action n → Bool
  | .inside => true
  | _ => false

lemma accepted_iff (x : Vec n) : accepted (oracle (.direct (table A b)) x) = true ↔
    FixedQuery.realVec x ∈ rational_matrix_polyhedron A b := by
  have h := table_correct A b x
  cases e : oracle (.direct (table A b)) x <;> rw [e] at h
  case inside => exact iff_of_true rfl h
  case cut a d =>
    exact iff_of_false (by simp [accepted]) (fun hx => (h.1 _ hx).not_gt h.2)
  all_goals contradiction

def endpoints : List (Option (Fin m)) → Answer n
  | [] => (none,1)
  | i :: l =>
    let x := Vector.ofFn (candidate A b i)
    let r := (table A b).run (fun j => (x.get j).val)
    let w := (∑ j, put (x.get j)) + r.2 + 1
    if accepted r.1.1 then (some (fun j => (x.get j).val),w)
    else
      let z := endpoints l
      (z.1,w+z.2)

def endCost (n L : ℕ) :=
  let S := endpointSize L
  n*(Cell.cap S + S) + tableCost n L (n*S) + 1

lemma endpoints_spec (l : List (Option (Fin m))) :
    (match (endpoints A b l).1 with
    | some x => FixedQuery.realVec x ∈ rational_matrix_polyhedron A b
    | none => ∀ i ∈ l, FixedQuery.realVec (point A b i) ∉ rational_matrix_polyhedron A b) ∧
    (endpoints A b l).2 ≤ l.length * endCost n (length A b) + 1 := by
  induction l with
  | nil => simp [endpoints]
  | cons i l ih =>
    let S := endpointSize (length A b)
    have h (j : Fin n) := candidate_safe A b i j
    have hw : ∑ j, put (candidate A b i j) ≤ n*(Cell.cap S + S) := by
      simpa using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => Nat.add_le_add (h j).2 (h j).1)
    have ht := table_le A b (x:=point A b i) (vec_le (fun j => (h j).1))
    have hc : (∑ j, put (candidate A b i j)) + ((table A b).run (point A b i)).2 + 1 ≤
        endCost n (length A b) := Nat.add_le_add_right (Nat.add_le_add hw ht) 1
    rw [endpoints,List.length_cons,Nat.succ_mul]
    simp only [Vector.get_ofFn]
    by_cases he : accepted (((table A b).run (fun j => (candidate A b i j).val)).1.1) = true
    · rw [if_pos he]
      dsimp only
      exact ⟨(accepted_iff A b (point A b i)).mp he,hc.trans (by omega)⟩
    · rw [if_neg he]
      dsimp only
      refine ⟨?_,(Nat.add_le_add hc ih.2).trans (by omega)⟩
      have hr := ih.1
      cases eq : (endpoints A b l).1 <;> rw [eq] at hr
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact fun h => he ((accepted_iff A b _).mpr h)
        · exact hr j hj
      · exact hr

def smallList (m : ℕ) := none :: (List.finRange m).map some

lemma small_correct (hn : n ≤ 1) (hb : Bornology.IsBounded (rational_matrix_polyhedron A b)) :
    (interpret (endpoints A b (smallList m)).1).IsCorrect A b := by
  have h := (endpoints_spec A b (smallList m)).1
  cases e : (endpoints A b (smallList m)).1 <;> rw [e] at h
  case some => exact h
  change interior (rational_matrix_polyhedron A b) = ∅
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨y,hy⟩ := (compact_matrix A b hb).extremePoints_nonempty ⟨x,interior_subset hx⟩
  have hy' := (mem_extremePoints_iff_left.mp hy).1
  rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
  · exact h none (by simp [smallList]) (by rwa [show FixedQuery.realVec (point A b none) = y by
      ext i; exact Fin.elim0 i])
  · obtain ⟨I,active,ind⟩ := (mem_extremePoints_iff_exists_active_linearlyIndependent_rows
      (A.map (Rat.castHom ℝ)) (fun i => (b i:ℝ)) hy').mp hy
    have hnz : (A (I 0) 0 : ℝ) ≠ 0 := by
      intro hz
      apply ind.ne_zero 0
      ext j
      fin_cases j
      simpa using hz
    have he : FixedQuery.realVec (point A b (some (I 0))) = y := by
      ext j
      fin_cases j
      have ht := active 0
      simp [Matrix.mulVec,dotProduct] at ht
      simp only [FixedQuery.realVec,point,candidate,Cell.div_val,Cell.read,Rat.cast_div]
      exact (div_eq_iff hnz).mpr (by rw [mul_comm]; exact ht.symm)
    exact h (some (I 0)) (by simp [smallList]) (by rwa [he])

end EllipsoidCut.Grid

namespace EllipsoidCut.Grid
open EncodingSize
open scoped Matrix
variable {n m : ℕ}

/-- A natural polynomial admits a directly evaluable majorant with two
fixed natural constants. This avoids a noncomputable polynomial argument
in the executable program. -/
def major (K d x : ℕ) := (K+1)*(x+1)^d

lemma major_le (π : Polynomial ℕ) (x : ℕ) :
    π.eval x ≤ major (π.eval 1) π.natDegree x := by
  unfold major
  apply le_trans (b:=π.eval 1 * (x+1)^π.natDegree) _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
  rw [Polynomial.eval_eq_sum,Polynomial.eval_eq_sum,Polynomial.sum,Polynomial.sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [one_pow,mul_one]
  apply Nat.mul_le_mul_left
  exact (Nat.pow_le_pow_left (Nat.le_succ x) i).trans
    (Nat.pow_le_pow_right (by omega) (Polynomial.le_natDegree_of_mem_supp i hi))

theorem uniform_vertices :
    ∃ K d : ℕ, ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
      (L : ℕ), (∀ i j, rational (A i j) ≤ L) → (∀ i, rational (b i) ≤ L) →
      Bornology.IsBounded (rational_matrix_polyhedron A b) →
      ∃ k : ℕ, ∃ v : Fin k → Vec n,
        rational_matrix_polyhedron A b = convexHull ℝ (Set.range fun i => FixedQuery.realVec (v i)) ∧
        (∀ i, rationalVector (v i) ≤ major K d (n+L)) ∧ k ≤ 2^countBits n (major K d (n+L)) := by
  obtain ⟨π,hπ⟩ := bounded_generators
  refine ⟨π.eval 1,π.natDegree,?_⟩
  intro m n A b L hA hb hbounded
  obtain ⟨k,v,e,hw,hk⟩ := hπ A b L hA hb hbounded
  have hu := major_le π (n+L)
  refine ⟨k,v,e,fun i => (hw i).trans hu,hk.trans ?_⟩
  unfold countBits
  gcongr
  norm_num

def cuts (n L H : ℕ) := iterations n (n+H) (insideBits n L H)

/-- Padded preprocessing. Scan and count the input bits, copy a flat row
table, prepare indices and compute the radii and cutoff by additions and
schoolbook products (d successive multiplications for the power). -/
def prepare (n L K d : ℕ) :=
  let H := major K d (n+L)
  let w := n+L+K+d+H+insideBits n L H+cuts n L H+8
  (6*L+4*n+d+48)*w^2

def decideSystem (K d : ℕ) (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) : Answer n :=
  let L := length A b
  let H := major K d (n+L)
  let r := if 1 < n then run (.direct (table A b)) 0 (n+H) (cuts n L H)
    else endpoints A b (smallList m)
  (r.1,prepare n L K d + r.2)

def systemCost (n L K d : ℕ) :=
  let H := major K d (n+L)
  let T := cuts n L H
  let Q := querySize n (n+H) T
  prepare n L K d +
    (runCost n (n+H) T (2*n) (tableCost n L Q) + ((L+1)*endCost n L+1))

lemma system_le (K d : ℕ) (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    (decideSystem K d A b).2 ≤ systemCost n (length A b) K d := by
  let L := length A b
  let H := major K d (n+L)
  let T := cuts n L H
  unfold decideSystem systemCost
  dsimp only
  apply Nat.add_le_add_left
  split
  · rename_i hn
    apply le_trans _ (Nat.le_add_right _ _)
    have hz : rationalVector (0:Vec n) ≤ 2*n := by
      rw [mul_comm]
      exact vec_le (fun i => by change rational 0 ≤ 2; decide)
    have h := loop_spec (B:=n+H) (T:=T) hn (.direct (table A b)) 0 hz (fun q hq =>
      table_le A b hq) T 0 (by omega) _ (initial n (n+H))
    simp only [run,State.store_eq]
    exact Nat.add_le_add_left h.2.2 _
  · apply le_trans _ (Nat.le_add_left _ _)
    have h := (endpoints_spec A b (smallList m)).2
    rw [smallList,List.length_cons,List.length_map,List.length_finRange] at h
    exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.succ_le_succ (entries A b).2.2)) _)

/-- Theorem 7.22 for the finite precision implementation. The constants
are chosen before the input dimension, matrix or right hand side. The
bound systemCost is an expression in additions, products and fixed powers.
The output type and its correctness predicate are those of §7.22. -/
theorem bounded_feasibility :
    ∃ K d : ℕ, ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
      Bornology.IsBounded (rational_matrix_polyhedron A b) →
      (interpret (decideSystem K d A b).1).IsCorrect A b ∧
      (decideSystem K d A b).2 ≤ systemCost n (length A b) K d := by
  obtain ⟨K,d,hrep⟩ := uniform_vertices
  refine ⟨K,d,?_⟩
  intro m n A b hb
  refine ⟨?_,system_le _ _ _ _⟩
  by_cases hn : 1 < n
  · let L := length A b
    let H := major K d (n+L)
    let B := n+H
    let r := insideBits n L H
    obtain ⟨ha,hd,_⟩ := entries A b
    obtain ⟨k,v,e,hw,hk⟩ := hrep A b L ha hd hb
    have hs := search_spec hn (outer e hw) r (table_correct A b)
    simp only [decideSystem,if_pos hn,(run_spec hn _ _ _ _).1]
    change (interpret (search B r (oracle (.direct (table A b))))).IsCorrect A b
    cases eq : search B r (oracle (.direct (table A b))) with
    | some x => rw [eq] at hs; exact hs
    | none =>
      rw [eq] at hs
      change interior (rational_matrix_polyhedron A b) = ∅
      by_contra h
      obtain ⟨z,hz⟩ := inner ha hd e hw hk (Set.nonempty_iff_ne_empty.mpr h)
      exact hs z hz
  · simp only [decideSystem,if_neg hn]
    exact small_correct A b (by omega) hb

end EllipsoidCut.Grid
