/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.Truncation

/-! Building the two bounded query programs directly from a scan.
The recession scan replaces right hand sides by zero. -/
namespace EllipsoidCut.Grid.Truncate
open EncodingSize FixedQuery Homogeneous
open scoped Matrix
variable {n m : ℕ}

def prepend (H : ℕ) (p : Plan n) : List (Fin (n+n)) → Plan n
  | [] => p
  | i::is => addRow (signs n i) (2^H) (prepend H p is)

def clip (H : ℕ) (p : Plan n) := prepend H p (List.finRange (n+n))

def reset : Plan n → Plan n × ℕ
  | .emit _ => (.emit .inside,2)
  | .test a b _ next =>
    let z := reset next
    (addRow a 0 z.1,z.2+3*(rationalVector a+rational b+5))

lemma reset_eq (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    (reset (table A b)).1 = table A 0 := by
  unfold table
  induction List.finRange m with
  | nil => rfl
  | cons i l ih => simp only [rows,reset,ih,addRow,Pi.zero_apply]

lemma reset_le {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ} {U : ℕ}
    (hm : m ≤ U) (ha : ∀ i j, rational (A i j) ≤ U) (hb : ∀ i, rational (b i) ≤ U) :
    (reset (table A b)).2 ≤ 2+U*(3*(n*U+U+5)) := by
  have aux (l : List (Fin m)) :
      (reset (rows A b l)).2 ≤ 2+l.length*(3*(n*U+U+5)) := by
    induction l with
    | nil => simp [reset,rows]
    | cons i l ih =>
      rw [List.length_cons,Nat.succ_mul,← add_assoc]
      exact Nat.add_le_add ih (Nat.mul_le_mul_left _ (Nat.add_le_add_right
        (Nat.add_le_add (vec_le (ha i)) (hb i)) _))
  have h := aux (List.finRange m)
  rw [List.length_finRange] at h
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hm) _)

lemma enumeration (r m : ℕ) : List.finRange (r+m) =
    (List.finRange r).map (Fin.castAdd m) ++ (List.finRange m).map (Fin.natAdd r) := by
  simp only [List.finRange,List.map_ofFn]
  exact List.ofFn_add

lemma clip_eq (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (H : ℕ) :
    clip H (table A b) = table (matrix A) (right H b) := by
  have aux (l : List (Fin m)) :
      rows (matrix A) (right H b) (l.map (Fin.natAdd (n+n))) = rows A b l := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      have hg : matrix A (Fin.natAdd (n+n) i) = A i := by funext; simp [matrix]
      simp only [List.map_cons,rows,ih,hg]
      simp [right]
  unfold clip table
  rw [enumeration (n+n) m]
  induction List.finRange (n+n) with
  | nil => exact (aux _).symm
  | cons i l ih =>
    have hg : matrix A (Fin.castAdd m i) = signs n i := by funext; simp [matrix]
    simp only [List.map_cons,List.cons_append,rows,prepend,ih,hg,right,Fin.append_left,addRow]

def testCost (n H U Q : ℕ) :=
  let W := U+2+H+25
  (n+n+U)*rowOverhead (Q+n*W+W)+1

lemma test_le {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ} {U : ℕ}
    (hm : m ≤ U) (ha : ∀ i j, rational (A i j) ≤ U) (hb : ∀ i, rational (b i) ≤ U+2)
    (H : ℕ) (q : Vec n) :
    ((clip H (table A b)).run q).2 ≤ testCost n H U (rationalVector q) := by
  rw [clip_eq]
  obtain ⟨hw,hv⟩ := entries (fun i j => (ha i j).trans (Nat.le_add_right _ 2)) hb H
  let L := U+2+H+25
  let W := rowOverhead (rationalVector q+n*L+L)
  have aux (l : List (Fin (n+n+m))) :
      ((rows (matrix A) (right H b) l).run q).2 ≤ l.length*W+1 := by
    induction l with
    | nil => simp [rows,Plan.run,Action.write]
    | cons i is ih =>
      have h := addRow_cost (rows (matrix A) (right H b) is) (matrix A i) (right H b i) q
      have ht := vec_le (hw i)
      have hu := hv i
      have hrow : rowOverhead (rationalVector q+rationalVector (matrix A i)+rational (right H b i))
          ≤ W := by
        unfold W L rowOverhead QueryBits.bound
        gcongr
      rw [List.length_cons,Nat.succ_mul]
      exact h.trans ((Nat.add_le_add hrow ih).trans (by omega))
  have h := aux (List.finRange (n+n+m))
  rw [List.length_finRange] at h
  exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_left hm _)) _)

lemma test_rate {ι : Type*} {L d H U : ι → ℕ}
    (hd : ∀ i, d i ≤ L i) (hh : Rate L H) (hu : Rate L U) :
    ∃ σ : Polynomial ℕ, ∀ i (q : Vec (d i)), testCost (d i) (H i) (U i) (rationalVector q) ≤
      σ.eval (L i+rationalVector q) := by
  let I := Σ i, Vec (d i)
  let S := fun z : I => L z.1+rationalVector z.2
  have hn : Rate S (fun z => d z.1) := Rate.small fun z =>
    (hd z.1).trans (Nat.le_add_right _ _)
  have liftRate {f : ι → ℕ} (hf : Rate L f) : Rate S (fun z => f z.1) := by
    obtain ⟨p,hp⟩ := hf
    exact ⟨p,fun z => (hp z.1).trans (poly_mono p (Nat.le_add_right _ _))⟩
  have hq : Rate S (fun z => rationalVector z.2) := Rate.small fun _ => Nat.le_add_left _ _
  have a := Rate.const S 1
  have b := Rate.const S 2
  have t := Rate.const S 3
  have u := liftRate hu
  have w := ((u.add b).add (liftRate hh)).add (Rate.const S 25)
  have h := (hq.add (hn.mul w)).add w
  have row := ((h.bits.add (h.add ((b.mul h).add t)).bits).add a).add (a.add h)
  obtain ⟨σ,hσ⟩ := (((hn.add hn).add u).mul row).add a
  exact ⟨σ,fun i q => hσ ⟨i,q⟩⟩

end EllipsoidCut.Grid.Truncate
