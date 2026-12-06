/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.Algorithm_20_3_1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open Polynomial

namespace ANTLocal.Ch20.Berlekamp.SFDProductBudget

noncomputable section

variable {F : Type*} [Field F]

/-- Sum of the degrees of the distinct square-free blocks, without
multiplicities. -/
def degreeSum (blocks : List (F[X] × ℕ)) : ℕ :=
  (blocks.map fun b => b.1.natDegree).sum

/-- Degree measured on the actual input, including all multiplicities. -/
def multiplicityDegreeSum (blocks : List (F[X] × ℕ)) : ℕ :=
  (blocks.map fun b => b.2 * b.1.natDegree).sum

/-- The two source Berlekamp terms, using the input degree as the uniform
logarithmic upper bound for every block. -/
def sourceBudget (ell q : ℕ) : ℕ :=
  ell ^ 3 + ell ^ 2 * Nat.size ell * Nat.size q

/-- Sum of the per-block B1+B2 charges. -/
def factoringTotal (ell q : ℕ) (blocks : List (F[X] × ℕ)) : ℕ :=
  (blocks.map fun b =>
    b.1.natDegree ^ 3 +
      b.1.natDegree ^ 2 * (Nat.size ell * Nat.size q)).sum

/-- Factoring together with degree-multiplicity work for serialization and
restoration.  No existential or otherwise adjustable cost constant occurs. -/
def totalCharge (ell q : ℕ) (blocks : List (F[X] × ℕ)) : ℕ :=
  factoringTotal ell q blocks + multiplicityDegreeSum blocks

@[simp] private theorem degreeSum_nil : degreeSum (F := F) [] = 0 := rfl

@[simp] private theorem degreeSum_cons (b : F[X] × ℕ)
    (blocks : List (F[X] × ℕ)) :
    degreeSum (b :: blocks) = b.1.natDegree + degreeSum blocks := rfl

@[simp] private theorem multiplicityDegreeSum_nil :
    multiplicityDegreeSum (F := F) [] = 0 := rfl

@[simp] private theorem multiplicityDegreeSum_cons (b : F[X] × ℕ)
    (blocks : List (F[X] × ℕ)) :
    multiplicityDegreeSum (b :: blocks) =
      b.2 * b.1.natDegree + multiplicityDegreeSum blocks := rfl

private theorem sum_map_add {α : Type*} (u v : α → ℕ) (xs : List α) :
    (xs.map fun x => u x + v x).sum =
      (xs.map u).sum + (xs.map v).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      omega

private theorem sum_map_mul_const {α : Type*} (u : α → ℕ) (c : ℕ) (xs : List α) :
    (xs.map fun x => u x * c).sum = (xs.map u).sum * c := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_mul]

private theorem sum_sq_le (xs : List ℕ) :
    (xs.map fun x => x ^ 2).sum ≤ xs.sum ^ 2 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      calc
        x ^ 2 + (xs.map fun y => y ^ 2).sum ≤ x ^ 2 + xs.sum ^ 2 :=
          Nat.add_le_add_left ih _
        _ ≤ (x + xs.sum) ^ 2 := by
          nlinarith [Nat.zero_le (x * xs.sum)]

private theorem sum_cube_le (xs : List ℕ) :
    (xs.map fun x => x ^ 3).sum ≤ xs.sum ^ 3 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      calc
        x ^ 3 + (xs.map fun y => y ^ 3).sum ≤ x ^ 3 + xs.sum ^ 3 :=
          Nat.add_le_add_left ih _
        _ ≤ (x + xs.sum) ^ 3 := by
          nlinarith [Nat.zero_le (x ^ 2 * xs.sum),
            Nat.zero_le (x * xs.sum ^ 2)]

private theorem self_le_cube (n : ℕ) : n ≤ n ^ 3 := by
  cases n with
  | zero => simp
  | succ n =>
      have hp : 0 < (n + 1) ^ 2 := by positivity
      have h : 1 ≤ (n + 1) ^ 2 := hp
      calc
        n + 1 = (n + 1) * 1 := by simp
        _ ≤ (n + 1) * (n + 1) ^ 2 := Nat.mul_le_mul_left _ h
        _ = (n + 1) ^ 3 := by ring

private theorem degreeSum_le_multiplicityDegreeSum
    (blocks : List (F[X] × ℕ)) (hpos : ∀ b ∈ blocks, 0 < b.2) :
    degreeSum blocks ≤ multiplicityDegreeSum blocks := by
  induction blocks with
  | nil => simp
  | cons b blocks ih =>
      have htail : degreeSum blocks ≤ multiplicityDegreeSum blocks := by
        apply ih
        intro a ha
        exact hpos a (by simp [ha])
      have hb : 0 < b.2 := hpos b (by simp)
      have h1 : 1 ≤ b.2 := by omega
      have hhead : b.1.natDegree ≤ b.2 * b.1.natDegree := by
        simpa using Nat.mul_le_mul_right b.1.natDegree h1
      simp only [degreeSum_cons, multiplicityDegreeSum_cons]
      exact Nat.add_le_add hhead htail

private theorem multiplicityDegreeSum_prod (blocks : List (F[X] × ℕ))
    (monic : ∀ b ∈ blocks, b.1.Monic) :
    multiplicityDegreeSum blocks = ((blocks.map fun (b : F[X] × ℕ) ↦ b.1 ^ b.2).prod).natDegree := by
  suffices h : ((blocks.map fun (b : F[X] × ℕ) ↦ b.1 ^ b.2).prod).Monic ∧
      multiplicityDegreeSum blocks = ((blocks.map fun (b : F[X] × ℕ) ↦ b.1 ^ b.2).prod).natDegree from h.2
  induction blocks with
  | nil => simp
  | cons b bs ih =>
    have bm : b.1.Monic := monic b (by simp)
    have rest : ∀ c ∈ bs, c.1.Monic := fun c hc => monic c (List.mem_cons_of_mem b hc)
    obtain ⟨pm, hm⟩ := ih rest
    simp only [List.map_cons, List.prod_cons]
    refine ⟨(bm.pow _).mul pm,?_⟩
    rw [multiplicityDegreeSum_cons, (bm.pow _).natDegree_mul pm, bm.natDegree_pow,hm]

private theorem degreeSum_le_input {f : F[X]} {blocks : List (F[X] × ℕ)}
    (h : ANTLocal.Ch20.squarefreeDecomposition f blocks) :
    degreeSum blocks ≤ f.natDegree := by
  calc
    degreeSum blocks ≤ multiplicityDegreeSum blocks :=
      degreeSum_le_multiplicityDegreeSum blocks (fun b hb => (h.1 b hb).2.2.2)
    _ = f.natDegree := by
      rw [multiplicityDegreeSum_prod blocks (fun b hb => (h.1 b hb).1), h.2.2]

/-- Uniform aggregate for arbitrarily many SFD blocks.  The first term absorbs
all per-block cubic costs, the second absorbs all per-block `len(q)` costs, and
multiplicity restoration needs only one additional copy of the input degree. -/
theorem totalCharge_le {f : F[X]} {blocks : List (F[X] × ℕ)}
    (h : ANTLocal.Ch20.squarefreeDecomposition f blocks) (q : ℕ) :
    totalCharge f.natDegree q blocks ≤ 2 * sourceBudget f.natDegree q := by
  have hS : degreeSum blocks ≤ f.natDegree := degreeSum_le_input h
  have hcube :
      (blocks.map fun b => b.1.natDegree ^ 3).sum ≤ degreeSum blocks ^ 3 := by
    simpa [degreeSum, List.map_map, Function.comp_def] using
      sum_cube_le (blocks.map fun b => b.1.natDegree)
  have hsq :
      (blocks.map fun b => b.1.natDegree ^ 2).sum ≤ degreeSum blocks ^ 2 := by
    simpa [degreeSum, List.map_map, Function.comp_def] using
      sum_sq_le (blocks.map fun b => b.1.natDegree)
  have hfactor : factoringTotal f.natDegree q blocks ≤ sourceBudget f.natDegree q := by
    unfold factoringTotal sourceBudget
    rw [sum_map_add, sum_map_mul_const]
    calc
      _ ≤ degreeSum blocks ^ 3 +
          degreeSum blocks ^ 2 * (Nat.size f.natDegree * Nat.size q) :=
        Nat.add_le_add hcube (Nat.mul_le_mul_right _ hsq)
      _ ≤ f.natDegree ^ 3 +
          f.natDegree ^ 2 * Nat.size f.natDegree * Nat.size q := by
        simpa only [Nat.mul_assoc] using
          Nat.add_le_add (Nat.pow_le_pow_left hS 3)
            (Nat.mul_le_mul_right (Nat.size f.natDegree * Nat.size q) (Nat.pow_le_pow_left hS 2))
  have hlinear : f.natDegree ≤ sourceBudget f.natDegree q := by
    have hc := self_le_cube f.natDegree
    unfold sourceBudget
    omega
  calc
    totalCharge f.natDegree q blocks =
        factoringTotal f.natDegree q blocks + f.natDegree := by
      rw [totalCharge, multiplicityDegreeSum_prod blocks (fun b hb => (h.1 b hb).1), h.2.2]
    _ ≤ sourceBudget f.natDegree q + f.natDegree :=
      Nat.add_le_add_right hfactor _
    _ ≤ 2 * sourceBudget f.natDegree q := by omega

end

end ANTLocal.Ch20.Berlekamp.SFDProductBudget
