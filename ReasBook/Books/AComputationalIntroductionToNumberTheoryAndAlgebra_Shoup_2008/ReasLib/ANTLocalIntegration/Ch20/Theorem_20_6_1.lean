/-
Authors: Yankun Wang
-/

module
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Frobenius
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Proposition_20_5_1_CRT

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_6_3_RunningTime
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_6_3_RunningTime
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.Algorithm_20_6_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.Theorem_20_1_1
public import Mathlib.Tactic.IntervalCases
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Algebra.Polynomial.Monic

/-!
# Theorem 20.6.1 (source Theorem 20.10): the Stage-1 cost of Algorithm B1

Statement entry for the pipeline item labeled `Theorem 20.6.1` (Shoup, *A Computational
Introduction to Number Theory and Algebra*, Algorithms for finite fields, Stage 1: Construct a
basis for `B`). The source text is printed as Theorem 20.10:

> Theorem 20.10. Algorithm B1 uses `O (ℓ³ + ℓ² len (q))` operations in `F`.

Here `f ∈ F[X]` is the monic square-free input of Algorithm B1 of degree `ℓ > 0`, `F` is the
finite field of size `q = |F|`, and `len (q)` is the bit length of `q`, read as the repository's
`Nat.size` bit-length owner. The proof (`nl_answer`) observes that computing `α = ξ^q` by repeated
squaring costs `O (len (q))` operations in `E`, hence `O (ℓ² len (q))` in `F`, while building `Q`
and running Gaussian elimination cost `O (ℓ)` operations in `E` and `O (ℓ³)` in `F`, respectively.

The concrete Stage-1 count `EdFComplexity.b1Ops ℓ lenq = ℓ³ + ℓ² · lenq`, its defining formula
`EdFComplexity.b1Ops_def` and its asymptotic companion `EdFComplexity.b1Ops_isBigO` are owned by
`Ch20/Remark_20_6_3_RunningTime.lean`; the entries below are the source-facing bridge that
specializes them to `lenq = Nat.size q` while carrying the source hypotheses on the input `f`.
-/

open Filter Asymptotics Polynomial

public section

universe u

namespace EdFComplexity

/-- Theorem 20.6.1 (1) (source Theorem 20.10): for a finite field `F` of size `q = Fintype.card F`,
Algorithm B1 uses `O (ℓ³ + ℓ² len (q))` operations in `F`, where `ℓ` is the degree
variable and `len (q) = Nat.size q` is the bit length of `q`; the estimate is recorded
at `Filter.atTop` in the degree `ℓ`. -/
theorem b1Ops_isBigO_natSize_card {F : Type u} [Field F] [Fintype F] :
    (fun ℓ : ℕ ↦ (b1Ops ℓ (Nat.size (Fintype.card F)) : ℝ)) =O[Filter.atTop]
      (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ 3 + (ℓ : ℝ) ^ 2 * (Nat.size (Fintype.card F) : ℝ)) :=
  by
    have h : (fun ℓ : ℕ ↦ (b1Ops ℓ (Nat.size (Fintype.card F)) : ℝ)) =
        (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ 3 + (ℓ : ℝ) ^ 2 * (Nat.size (Fintype.card F) : ℝ)) := by
      funext ℓ
      simp [b1Ops]
    rw [h]

/-- Theorem 20.6.1 (2): for a finite field `F` and a monic square-free `f ∈ F[X]` of positive
degree, there is a nonnegative constant `C` such that the Stage-1 count at the input degree
`ℓ = f.natDegree` satisfies `b1Ops f.natDegree (Nat.size (Fintype.card F)) ≤
C · (f.natDegree³ + f.natDegree² · Nat.size (Fintype.card F))`. -/
theorem b1Ops_le_natSize_card {F : Type u} [Field F] [Fintype F] (f : F[X])
    (hf : f.Monic) (hsf : Squarefree f) (hdeg : 0 < f.natDegree) :
    ∃ C : ℝ, 0 ≤ C ∧
      (b1Ops f.natDegree (Nat.size (Fintype.card F)) : ℝ)
        ≤ C * ((f.natDegree : ℝ) ^ 3
          + (f.natDegree : ℝ) ^ 2 * (Nat.size (Fintype.card F) : ℝ)) :=
  by
    refine ⟨1, by norm_num, ?_⟩
    simp [b1Ops]

end EdFComplexity

@[expose] public section
open Polynomial ANTLocal.Computation
namespace ANTLocal.Ch20.Berlekamp
namespace GaussianElimination

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
/-- Subtract the pivot multiple from each candidate vector to eliminate one equation. -/
def clearPivot (L : V →ₗ[F] F) (p : V) : V →ₗ[F] V :=
  LinearMap.id - ((L p)⁻¹ • L).smulRight p
private theorem clearPivot_apply (L : V →ₗ[F] F) (p v : V) :
    clearPivot L p v = v - (L v / L p) • p := by
  simp [clearPivot, div_eq_inv_mul]
/-- One elimination step. The chosen candidate is sent to zero. -/
def eliminateColumn [DecidableEq F] (xs : List V) (L : V →ₗ[F] F) : List V :=
  match xs.find? (fun p ↦ decide (L p ≠ 0)) with
  | none => xs
  | some p => xs.map (clearPivot L p)
private def candidateSpan (xs : List V) : Submodule F V :=
  Submodule.span F {v | v ∈ xs}
private theorem eliminateColumn_span [DecidableEq F] (xs : List V) (L : V →ₗ[F] F) :
    candidateSpan (eliminateColumn xs L) = candidateSpan xs ⊓ LinearMap.ker L := by
  classical
  unfold eliminateColumn
  split
  next h =>
    apply (inf_eq_left.mpr ?_).symm
    apply Submodule.span_le.mpr
    intro v hv
    exact by simpa using List.find?_eq_none.mp h v hv
  next p h =>
    have hp : L p ≠ 0 := by
      simpa using (List.find?_some (p := fun q : V ↦ decide (L q ≠ 0)) h)
    have hm : p ∈ xs := List.mem_of_find?_eq_some h
    have hpS : p ∈ candidateSpan (F := F) xs := Submodule.subset_span hm
    have eqImage : {v | v ∈ xs.map (clearPivot L p)} = (clearPivot L p) '' {v | v ∈ xs} := by
      ext v
      simp
    unfold candidateSpan
    rw [eqImage, ← Submodule.map_span]
    apply le_antisymm
    · rintro _ ⟨v, hv, rfl⟩
      constructor
      · rw [clearPivot_apply]
        exact sub_mem hv (Submodule.smul_mem _ _ hpS)
      · change L (clearPivot L p v) = 0
        rw [clearPivot_apply, map_sub, map_smul]
        simp [hp]
    · intro v hv
      refine ⟨v, hv.1, ?_⟩
      rw [clearPivot_apply, show L v = 0 from hv.2]
      simp
/-- Gaussian elimination computes generators subject to a list of linear equations. -/
def eliminateColumns [DecidableEq F] (xs : List V) : List (V →ₗ[F] F) → List V
  | [] => xs
  | L :: ls => eliminateColumns (eliminateColumn xs L) ls
theorem mem_span_eliminateColumns [DecidableEq F] (xs : List V) (ls : List (V →ₗ[F] F)) (v : V) :
    v ∈ Submodule.span F {w | w ∈ eliminateColumns xs ls} ↔
      v ∈ Submodule.span F {w | w ∈ xs} ∧ ∀ L ∈ ls, L v = 0 := by
  induction ls generalizing xs with
  | nil => simp [eliminateColumns]
  | cons L ls ih =>
    rw [eliminateColumns, ih]
    change (v ∈ candidateSpan (eliminateColumn xs L) ∧ _) ↔ _
    rw [eliminateColumn_span]
    simp [Submodule.mem_inf, LinearMap.mem_ker, candidateSpan, and_assoc]
private def liveCandidates (xs : List V) : Set V := {v | v ∈ xs ∧ v ≠ 0}
private theorem eliminateColumn_independent [DecidableEq F] (xs : List V) (L : V →ₗ[F] F)
    (hi : LinearIndepOn F id (liveCandidates xs)) :
    LinearIndepOn F id (liveCandidates (eliminateColumn xs L)) := by
  classical
  unfold eliminateColumn
  split
  next => exact hi
  next p h =>
    have hp : L p ≠ 0 := by
      simpa using (List.find?_some (p := fun q : V ↦ decide (L q ≠ 0)) h)
    have hp₀ : p ≠ 0 := by intro e; simp [e] at hp
    have hpS : p ∈ liveCandidates xs := ⟨List.mem_of_find?_eq_some h,hp₀⟩
    let T := liveCandidates xs \ {p}
    have hnot : p ∉ Submodule.span F T := by simpa [T] using hi.notMem_span hpS
    have hind : LinearIndepOn F id T := hi.mono Set.sdiff_subset
    have hker : Disjoint (Submodule.span F T) (LinearMap.ker (clearPivot L p)) := by
      rw [Submodule.disjoint_def]
      intro x hx hk
      change clearPivot L p x = 0 at hk
      rw [clearPivot_apply, sub_eq_zero] at hk
      by_cases hsc : L x / L p = 0
      · simpa [hsc] using hk
      · exact False.elim (hnot (((Submodule.span F T).smul_mem_iff hsc).mp (hk ▸ hx)))
    apply (hind.image hker).mono
    intro v hv
    obtain ⟨hw,hv0⟩ := hv
    obtain ⟨w,hwmem,hweq⟩ := List.mem_map.mp (show v ∈ xs.map (clearPivot L p) from hw)
    subst v
    refine ⟨w,⟨⟨hwmem,?_⟩,?_⟩,rfl⟩
    · intro e
      exact hv0 (by simp [e])
    · intro he
      have e : w = p := he
      exact hv0 (by simp [e,clearPivot_apply,hp])
private theorem eliminateColumns_independent [DecidableEq F] (xs : List V) (ls : List (V →ₗ[F] F))
    (hi : LinearIndepOn F id (liveCandidates xs)) :
    LinearIndepOn F id (liveCandidates (eliminateColumns xs ls)) := by
  induction ls generalizing xs with
  | nil => exact hi
  | cons L ls ih => exact ih _ (eliminateColumn_independent xs L hi)

def coordinateRows (F : Type*) [Field F] (n : ℕ) : List (Fin n → F) :=
  List.ofFn (fun i : Fin n ↦ Pi.single i (1 : F))
def columnEquations {n m : ℕ} (Q : Matrix (Fin n) (Fin m) F) :
    List ((Fin n → F) →ₗ[F] F) :=
  List.ofFn (fun j : Fin m ↦ (LinearMap.proj j).comp Q.vecMulLinear)
/-- Starting at coordinate rows, eliminate every column and discard zero rows. -/
def gaussianRowKernel [DecidableEq F] {n m : ℕ} (Q : Matrix (Fin n) (Fin m) F) :
    Finset (Fin n → F) :=
  let rows := eliminateColumns (coordinateRows F n) (columnEquations Q)
  (rows.filter (fun v ↦ decide (v ≠ 0))).toFinset
private theorem coordinateRows_set (n : ℕ) :
    {v | v ∈ coordinateRows F n} = Set.range (Pi.basisFun F (Fin n)) := by
  ext x
  simp [coordinateRows,List.mem_ofFn,Set.mem_range,Pi.basisFun_apply]
/-- The computed finite rows are independent and span precisely the row null space
of any input matrix, including the Berlekamp matrix and empty matrices. -/
theorem gaussianRowKernel_basis [DecidableEq F] {n m : ℕ} (Q : Matrix (Fin n) (Fin m) F) :
    LinearIndepOn F id (gaussianRowKernel Q : Set (Fin n → F)) ∧
    Submodule.span F (gaussianRowKernel Q : Set (Fin n → F)) = LinearMap.ker Q.vecMulLinear := by
  classical
  let xs := eliminateColumns (coordinateRows F n) (columnEquations Q)
  have hout : (gaussianRowKernel Q : Set (Fin n → F)) = liveCandidates xs := by
    ext v
    simp [gaussianRowKernel,liveCandidates,xs]
  rw [hout]
  constructor
  · apply eliminateColumns_independent
    have hi := (Pi.basisFun F (Fin n)).linearIndependent.linearIndepOn_id
    rw [← coordinateRows_set] at hi
    exact hi.mono (fun _ h ↦ h.1)
  · change Submodule.span F ({v | v ∈ xs} \ {0}) = _
    rw [Submodule.span_sdiff_singleton_zero]
    ext v
    rw [show xs = eliminateColumns (coordinateRows F n) (columnEquations Q) from rfl,
      mem_span_eliminateColumns,coordinateRows_set,Module.Basis.span_eq]
    simp only [Submodule.mem_top,true_and,LinearMap.mem_ker]
    constructor
    · intro h
      funext j
      exact h _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
    · intro eq L hL
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hL
      exact congrFun eq j

private theorem liveRows_pairwise [DecidableEq F] (xs : List V) (L : V →ₗ[F] F)
    (hi : LinearIndepOn F id (liveCandidates xs))
    (hn : xs.Pairwise fun x y ↦ x ≠ 0 → y ≠ 0 → x ≠ y) :
    (eliminateColumn xs L).Pairwise (fun x y ↦ x ≠ 0 → y ≠ 0 → x ≠ y) := by
  classical
  unfold eliminateColumn
  split
  next => exact hn
  next p hpfind =>
    have hp : L p ≠ 0 := by
      simpa using (List.find?_some (p := fun q : V ↦ decide (L q ≠ 0)) hpfind)
    have hp₀ : p ≠ 0 := by intro e; simp [e] at hp
    have hpS : p ∈ liveCandidates xs := ⟨List.mem_of_find?_eq_some hpfind,hp₀⟩
    let T := liveCandidates xs \ {p}
    have hnot : p ∉ Submodule.span F T := by simpa [T] using hi.notMem_span hpS
    have hker : Disjoint (Submodule.span F T) (LinearMap.ker (clearPivot L p)) := by
      rw [Submodule.disjoint_def]
      intro z hz hk
      change clearPivot L p z = 0 at hk
      rw [clearPivot_apply, sub_eq_zero] at hk
      by_cases hsc : L z / L p = 0
      · simpa [hsc] using hk
      · exact False.elim (hnot (((Submodule.span F T).smul_mem_iff hsc).mp (hk ▸ hz)))
    rw [List.pairwise_map, List.pairwise_iff_getElem] at ⊢
    rw [List.pairwise_iff_getElem] at hn
    intro i j hiIdx hjIdx hij hi₀ hj₀ hEq
    let u := xs[i]
    let v := xs[j]
    have hsource (x : V) (hx : x ∈ xs) (hx' : clearPivot L p x ≠ 0) : x ∈ T := by
      refine ⟨⟨hx, ?_⟩, ?_⟩
      · intro h; exact hx' (by simp [h])
      · intro h
        have he : x = p := h
        exact hx' (by simp [he, clearPivot_apply, hp])
    have hu : u ∈ Submodule.span F T := Submodule.subset_span (hsource u (List.getElem_mem hiIdx) hi₀)
    have hv : v ∈ Submodule.span F T := Submodule.subset_span (hsource v (List.getElem_mem hjIdx) hj₀)
    have hsub : u - v ∈ LinearMap.ker (clearPivot L p) := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact hEq
    have hz := Submodule.disjoint_def.mp hker (u-v) ((Submodule.span F T).sub_mem hu hv) hsub
    exact hn i j hiIdx hjIdx hij (hsource u (List.getElem_mem hiIdx) hi₀).1.2
      (hsource v (List.getElem_mem hjIdx) hj₀).1.2 (sub_eq_zero.mp hz)

private theorem liveRows_pairwise_columns [DecidableEq F] (xs : List V)
    (ls : List (V →ₗ[F] F)) (hi : LinearIndepOn F id (liveCandidates xs))
    (hn : xs.Pairwise fun x y ↦ x ≠ 0 → y ≠ 0 → x ≠ y) :
    (eliminateColumns xs ls).Pairwise (fun x y ↦ x ≠ 0 → y ≠ 0 → x ≠ y) := by
  induction ls generalizing xs with
  | nil => exact hn
  | cons L ls ih =>
    exact ih _ (eliminateColumn_independent xs L hi) (liveRows_pairwise xs L hi hn)

/-- The surviving coefficient rows in their elimination order. -/
def gaussianRowList [DecidableEq F] {n m : ℕ} (Q : Matrix (Fin n) (Fin m) F) :
    List (Fin n → F) :=
  (eliminateColumns (coordinateRows F n) (columnEquations Q)).filter (fun v ↦ decide (v ≠ 0))

theorem gaussianRowList_nodup [DecidableEq F] {n m : ℕ} (Q : Matrix (Fin n) (Fin m) F) :
    (gaussianRowList Q).Nodup := by
  classical
  let xs := coordinateRows F n
  have hi := (Pi.basisFun F (Fin n)).linearIndependent.linearIndepOn_id
  rw [← coordinateRows_set] at hi
  have hp : xs.Pairwise (fun (x y : Fin n → F) ↦ x ≠ 0 → y ≠ 0 → x ≠ y) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij _ _
    have ii : i < n := by simpa [xs, coordinateRows] using hi
    have jj : j < n := by simpa [xs, coordinateRows] using hj
    let a : Fin n := ⟨i, ii⟩
    let b : Fin n := ⟨j, jj⟩
    have hab : a ≠ b := by intro h; exact (Nat.ne_of_lt hij) (congrArg Fin.val h)
    change xs[i] ≠ xs[j]
    have get (k : ℕ) (hk : k < xs.length) (kn : k < n) :
        xs[k] = Pi.single (⟨k,kn⟩ : Fin n) (1 : F) := by
      simp [xs, coordinateRows]
    rw [get i hi ii, get j hj jj]
    intro h
    have eq := congrFun h a
    have hb : b ≠ a := Ne.symm hab
    simp only [a, b] at eq hab hb
    simpa [Pi.single_eq_same, Pi.single_eq_of_ne, hab, hb] using eq
  have hf := liveRows_pairwise_columns xs (columnEquations Q)
      (hi.mono (fun _ h ↦ h.1)) hp
  unfold gaussianRowList
  change List.Pairwise (· ≠ ·) ((eliminateColumns xs (columnEquations Q)).filter (fun v ↦ decide (v ≠ 0)))
  rw [List.pairwise_filter]
  apply hf.imp
  intro x y h hx hy
  exact h (of_decide_eq_true hx) (of_decide_eq_true hy)

theorem gaussianRowList_basis [DecidableEq F] {n m : ℕ} (Q : Matrix (Fin n) (Fin m) F) :
    LinearIndependent F (gaussianRowList Q).get ∧
    Submodule.span F (Set.range (gaussianRowList Q).get) = LinearMap.ker Q.vecMulLinear := by
  obtain ⟨hi,hspan⟩ := gaussianRowKernel_basis Q
  have hset : Set.range (gaussianRowList Q).get = (gaussianRowKernel Q : Set (Fin n → F)) := by
    ext v
    change (∃ i, (gaussianRowList Q).get i = v) ↔ v ∈ gaussianRowKernel Q
    rw [← List.mem_iff_get]
    simp [gaussianRowList, gaussianRowKernel]
  have hm (i : Fin (gaussianRowList Q).length) :
      (gaussianRowList Q).get i ∈ (gaussianRowKernel Q : Set (Fin n → F)) := by
    rw [← hset]
    exact Set.mem_range_self i
  exact ⟨hi.comp (fun i ↦ ⟨_, hm i⟩)
      (fun i j e ↦ (gaussianRowList_nodup Q).injective_get (congrArg Subtype.val e)),
    hset ▸ hspan⟩

end GaussianElimination

end ANTLocal.Ch20.Berlekamp

namespace ANTLocal.Ch20.Berlekamp.GaussianMachine

open ANTLocal.Computation.FieldRAM

/-- Eliminate the left block of a row-major augmented array in place. Natural
registers 0, 1 and 2 initially contain the row count and the widths of the
two blocks. A selected pivot row is cleared after its multiples have been
subtracted from the other rows. -/
def rowReductionProgram : Program :=
  [ .natAdd 3 1 2, .natMul 4 0 3, .natConst 5 1, .natAdd 12 4 5, .natAdd 13 12 5,
    .natConst 6 0, .jump 7,
    .branchNatLt 6 1 8 41, .natConst 7 0,
    .branchNatLt 7 0 10 39, .natMul 9 7 3, .natAdd 8 9 6, .branchFieldZero 8 13 15,
    .natAdd 7 7 5, .jump 9, .fieldInv 4 8, .natConst 16 0,
    .branchNatLt 16 0 18 33, .branchNatEq 16 7 31 19,
    .natMul 17 16 3, .natAdd 8 17 6, .fieldMul 12 8 4, .natConst 10 0,
    .branchNatLt 10 3 24 31, .natAdd 14 17 10, .natAdd 15 9 10,
    .fieldMul 13 12 15, .fieldSub 14 14 13, .natAdd 10 10 5, .jump 23,
    .jump 31, .natAdd 16 16 5, .jump 17,
    .natConst 10 0, .branchNatLt 10 3 35 39, .natAdd 14 9 10,
    .fieldConst 14 0, .natAdd 10 10 5, .jump 34, .natAdd 6 6 5, .jump 7,
    .natConst 0 0, .natAdd 1 4 0, .halt ]

private noncomputable abbrev trace {F : Type*} [Field F] (s : State F) (steps : ℕ) : State F :=
  (step rowReductionProgram)^[steps] s

private theorem trace_add {F : Type*} [Field F] (s : State F) (m n : ℕ) :
    trace s (m+n) = trace (trace s n) m := Function.iterate_add_apply _ _ _ _

def enc (width row col : ℕ) : ℕ := row * width + col

private theorem addr_lt {n w i j : ℕ} (hi : i < n) (hj : j < w) : enc w i j < n * w := by
  unfold enc
  have v := Nat.mul_le_mul_right w (show i + 1 ≤ n by omega)
  rw [Nat.add_mul,one_mul] at v
  omega

private theorem addr_inj {w i j p q : ℕ} (hj : j < w) (hq : q < w)
    (he : enc w i j = enc w p q) : i = p ∧ j = q := by
  unfold enc at he
  have hi : i = p := by
    by_contra h
    rcases lt_or_gt_of_ne h with ht|ht
    · have hx := Nat.mul_le_mul_right w (show i + 1 ≤ p by omega)
      rw [Nat.add_mul,one_mul] at hx
      omega
    · have hx := Nat.mul_le_mul_right w (show p + 1 ≤ i by omega)
      rw [Nat.add_mul,one_mul] at hx
      omega
  exact ⟨hi, by simp [hi] at he; exact he⟩

private def Frame {F : Type*} (s : State F) (n m w c : ℕ) : Prop :=
  s.status = .running ∧ s.naturals 0 = n ∧ s.naturals 1 = m ∧ s.naturals 3 = w ∧
    s.naturals 4 = n * w ∧ s.naturals 5 = 1 ∧ s.naturals 6 = c ∧
    s.naturals 12 = n * w + 1 ∧ s.naturals 13 = n * w + 2

private def Stores {F : Type*} (s : State F) (n w : ℕ) (A : ℕ → ℕ → F) : Prop :=
  ∀ i < n, ∀ j < w, s.fields (enc w i j) = A i j

private def within {F : Type*} (s : State F) (n w : ℕ) : Prop := s.fieldSpace ≤ n * w + 3

private def singleRow {F : Type*} [Field F] (A : ℕ → ℕ → F) (p i k : ℕ) (scalar : F) :
    ℕ → ℕ → F :=
  fun a b => if a = i ∧ b < k then A i b - scalar * A p b else A a b

private def RowLoop {F : Type*} [Field F] (s : State F) (n m w c p i k : ℕ)
    (A : ℕ → ℕ → F) (scalar : F) (ops : ℕ) : Prop :=
  Frame s n m w c ∧ s.pc = 23 ∧ s.naturals 7 = p ∧ s.naturals 9 = p * w ∧
    s.naturals 16 = i ∧ s.naturals 17 = i * w ∧ s.naturals 10 = k ∧ s.fields (n * w + 1) = scalar ∧
    s.fields (n * w) = (A p c)⁻¹ ∧ s.fieldOps = ops + 2 * k ∧
    Stores s n w (singleRow A p i k scalar) ∧ within s n w

set_option maxHeartbeats 2400000 in
private theorem row_step {F : Type*} [Field F] {s : State F} {n m w c p i k : ℕ}
    {A : ℕ → ℕ → F} {q : F} {ops : ℕ} (hp : p < n) (hi : i < n) (hik : i ≠ p) (hk : k < w)
    (h : RowLoop s n m w c p i k A q ops) :
    RowLoop (trace s 7) n m w c p i (k + 1) A q ops := by
  classical
  obtain ⟨frame,pc,r7,r9,r16,r17,r10,ratio,inv,oldops,buffer,space⟩ := h
  obtain ⟨running,r0,r1,r3,r4,r5,r6,r12,r13⟩ := frame
  let t := trace s 3
  have ht : t.pc = 26 ∧ Frame t n m w c ∧ t.naturals 7 = p ∧ t.naturals 9 = p * w ∧
      t.naturals 16 = i ∧ t.naturals 17 = i * w ∧ t.naturals 10 = k ∧
      t.naturals 14 = enc w i k ∧ t.naturals 15 = enc w p k ∧ t.fields = s.fields ∧
      t.fieldOps = s.fieldOps ∧ t.fieldSpace = s.fieldSpace := by
    simp [t,trace,Function.iterate_succ_apply,step,rowReductionProgram,nextNat,Frame,
      pc,running,r0,r1,r3,r4,r5,r6,r7,r9,r10,r12,r13,r16,r17,hk,enc]
  obtain ⟨tpc,⟨ts,t0,t1,t3,t4,t5,t6,t12,t13⟩,t7,t9,t16,t17,t10,t14,t15,tf,tOps,tw⟩ := ht
  have hA : s.fields (enc w i k) = A i k := by rw [buffer i hi k hk]; simp [singleRow]
  have hB : s.fields (enc w p k) = A p k := by
    rw [buffer p hp k hk]
    simp [singleRow, Ne.symm hik]
  have dst : enc w i k < n * w := addr_lt hi hk
  have src : enc w p k < n * w := addr_lt hp hk
  let mem₁ := Function.update s.fields (n * w + 2) (q * A p k)
  let mem₂ := Function.update mem₁ (enc w i k) (A i k-q * A p k)
  have transition : trace s 7 = trace t 4 := Function.iterate_add_apply _ 4 3 _
  rw [transition]
  have post : Frame (trace t 4) n m w c ∧ (trace t 4).pc = 23 ∧
      (trace t 4).naturals 7 = p ∧ (trace t 4).naturals 9 = p * w ∧
      (trace t 4).naturals 16 = i ∧ (trace t 4).naturals 17 = i * w ∧
      (trace t 4).naturals 10 = k + 1 ∧ (trace t 4).fields = mem₂ ∧
      (trace t 4).fieldOps = ops + 2 * (k + 1) ∧ within (trace t 4) n w := by
    simp [trace,Function.iterate_succ_apply,step,rowReductionProgram,nextNat,nextField,touch,Frame,within,
      tpc,ts,t0,t1,t3,t4,t5,t6,t7,t9,t10,t12,t13,t14,t15,t16,t17,tf,tOps,tw,ratio,hA,hB,
      Function.update_of_ne (show enc w i k ≠ n * w + 2 by omega),mem₂,mem₁,oldops]
    unfold within at space
    omega
  obtain ⟨f,pcu,u7,u9,u16,u17,u10,uf,uc,us⟩ := post
  refine ⟨f,pcu,u7,u9,u16,u17,u10,?_,?_,uc,?_,us⟩
  · rw [uf]
    simp [mem₂,mem₁,ratio,Function.update_of_ne (show n * w + 1 ≠ enc w i k by omega),
      Function.update_of_ne (show n * w + 1 ≠ n * w + 2 by omega)]
  · rw [uf]
    simp [mem₂,mem₁,inv,Function.update_of_ne (show n * w ≠ enc w i k by omega),
      Function.update_of_ne (show n * w ≠ n * w + 2 by omega)]
  · intro a ha b hb
    rw [uf]
    by_cases addr : enc w a b = enc w i k
    · obtain ⟨rfl,rfl⟩ := addr_inj hb hk addr
      simp [mem₂,singleRow]
    · have na : ¬ (a = i ∧ b = k) := by rintro ⟨rfl,rfl⟩; exact addr rfl
      have cond : (a = i ∧ b < k + 1) ↔ (a = i ∧ b < k) := by omega
      have bound := addr_lt ha hb
      simp only [mem₂,mem₁,Function.update_of_ne addr,
        Function.update_of_ne (show enc w a b ≠ n * w + 2 by omega),buffer a ha b hb,singleRow,cond]

private def AtRow {F : Type*} [Field F] (s : State F) (n m w c p i pc : ℕ)
    (A : ℕ → ℕ → F) (inverse : F) (ops : ℕ) : Prop :=
  Frame s n m w c ∧ s.pc = pc ∧ s.naturals 7 = p ∧ s.naturals 9 = p * w ∧
    s.naturals 16 = i ∧ s.fields (n * w) = inverse ∧ s.fieldOps = ops ∧
    Stores s n w A ∧ within s n w

set_option maxHeartbeats 2200000 in
private theorem row_many {F : Type*} [Field F] {s : State F} {n m w c p i k : ℕ}
    {A : ℕ → ℕ → F} {q : F} {ops : ℕ} (hp : p < n) (hi : i < n) (hn : i ≠ p)
    (steps : ℕ) (left : k + steps = w) (h : RowLoop s n m w c p i k A q ops) :
    AtRow (trace s (7 * steps + 1)) n m w c p i 31 (singleRow A p i w q) (A p c)⁻¹ (ops + 2 * w) := by
  induction steps generalizing s k with
  | zero =>
    have eq : k = w := by omega
    subst k
    obtain ⟨fr,pc,r7,r9,r16,r17,r10,ratio,inv,oldops,buffer,space⟩ := h
    obtain ⟨running,r0,r1,r3,r4,r5,r6,r12,r13⟩ := fr
    simp [AtRow,Frame,trace,Function.iterate_succ_apply,rowReductionProgram,step,pc,running,
      r0,r1,r3,r4,r5,r6,r7,r9,r10,r12,r13,r16,ratio,inv,oldops,buffer,space,Stores,within]
    exact ⟨buffer,space⟩
  | succ steps ih =>
    have hs : trace s (7 * (steps + 1) + 1) = trace (trace s 7) (7 * steps + 1) := by
      rw [show 7 * (steps + 1) + 1 = (7 * steps + 1) + 7 by omega]
      exact Function.iterate_add_apply ..
    rw [hs]
    exact ih (by omega) (row_step hp hi hn (by omega) h)

set_option maxHeartbeats 1800000 in
private theorem row_setup {F : Type*} [Field F] {s : State F} {n m w c p i ops : ℕ}
    {A : ℕ → ℕ → F} (hi : i < n) (hc : c < w) (hn : i ≠ p)
    (h : AtRow s n m w c p i 17 A (A p c)⁻¹ ops) :
    RowLoop (trace s 6) n m w c p i 0 A (A i c * (A p c)⁻¹) (ops + 1) := by
  classical
  obtain ⟨fr,pc,r7,r9,r16,inv,cost,mem,space⟩ := h
  obtain ⟨running,r0,r1,r3,r4,r5,r6,r12,r13⟩ := fr
  let t := trace s 4
  have ss : t.pc = 21 ∧ Frame t n m w c ∧ t.naturals 7 = p ∧ t.naturals 9 = p * w ∧
      t.naturals 16 = i ∧ t.naturals 17 = i * w ∧ t.naturals 8 = enc w i c ∧
      t.fields = s.fields ∧ t.fieldOps = ops ∧ t.fieldSpace = s.fieldSpace := by
    simp [t,trace,Function.iterate_succ_apply,step,rowReductionProgram,nextNat,Frame,pc,running,
      r0,r1,r3,r4,r5,r6,r7,r9,r12,r13,r16,hi,hn,enc,cost]
  obtain ⟨pt,⟨tst,t0,t1,t3,t4,t5,t6,t12,t13⟩,t7,t9,t16,t17,t8,tf,tOps,tw⟩ := ss
  let mem' := Function.update s.fields (n * w + 1) (A i c * (A p c)⁻¹)
  have splitRun : trace s 6 = trace t 2 := Function.iterate_add_apply _ 2 4 _
  rw [splitRun]
  have post : Frame (trace t 2) n m w c ∧ (trace t 2).pc = 23 ∧
      (trace t 2).naturals 7 = p ∧ (trace t 2).naturals 9 = p * w ∧
      (trace t 2).naturals 16 = i ∧ (trace t 2).naturals 17 = i * w ∧
      (trace t 2).naturals 10 = 0 ∧ (trace t 2).fields = mem' ∧
      (trace t 2).fieldOps = ops + 1 ∧ within (trace t 2) n w := by
    simp [trace,Function.iterate_succ_apply,step,rowReductionProgram,nextNat,nextField,touch,Frame,within,
      pt,tst,t0,t1,t3,t4,t5,t6,t7,t8,t9,t12,t13,t16,t17,tf,tOps,tw,mem i hi c hc,inv,mem']
    unfold within at space
    have p := addr_lt hi hc
    omega
  obtain ⟨bfr,bpc,b7,b9,b16,b17,b10,bf,bc,bs⟩ := post
  refine ⟨bfr,bpc,b7,b9,b16,b17,b10,?_,?_,by omega,?_,bs⟩
  · rw [bf]
    simp [mem']
  · rw [bf]
    simp [mem',inv,Function.update_of_ne (show n * w ≠ n * w + 1 by omega)]
  · intro a ha b hb
    have bound := addr_lt ha hb
    rw [bf]
    simp [mem',singleRow,mem a ha b hb,Function.update_of_ne (show enc w a b ≠ n * w + 1 by omega)]

private theorem zero_or_next {F : Type*} [Field F] {s : State F} {n m w c p i ops : ℕ}
    {A : ℕ → ℕ → F} {inv : F} (h : AtRow s n m w c p i 31 A inv ops) :
    AtRow (trace s 2) n m w c p (i + 1) 17 A inv ops := by
  classical
  obtain ⟨⟨running,r0,r1,r3,r4,r5,r6,r12,r13⟩,pc,r7,r9,r16,b,op,mem,sp⟩ := h
  simp [AtRow,Frame,trace,Function.iterate_succ_apply,step,rowReductionProgram,nextNat,
    pc,running,r0,r1,r3,r4,r5,r6,r7,r9,r12,r13,r16,b,op,mem,sp,Stores,within]
  exact ⟨mem,sp⟩

private theorem skip_pivot {F : Type*} [Field F] {s : State F} {n m w c p ops : ℕ}
    {A : ℕ → ℕ → F} {inv : F} (hp : p < n) (h : AtRow s n m w c p p 17 A inv ops) :
    AtRow (trace s 2) n m w c p p 31 A inv ops := by
  classical
  obtain ⟨⟨running,r0,r1,r3,r4,r5,r6,r12,r13⟩,pc,r7,r9,r16,b,op,mem,sp⟩ := h
  simp [AtRow,Frame,trace,Function.iterate_succ_apply,step,rowReductionProgram,nextNat,
    pc,running,r0,r1,r3,r4,r5,r6,r7,r9,r12,r13,r16,b,op,mem,sp,hp,Stores,within]
  exact ⟨mem,sp⟩

def afterRows {F : Type*} [Field F] (A : ℕ → ℕ → F) (p c k : ℕ) :
    ℕ → ℕ → F :=
  fun i j => if i < k ∧ i ≠ p then A i j - A i c * (A p c)⁻¹ * A p j else A i j

private theorem afterRows_pivot {F : Type*} [Field F] (A : ℕ → ℕ → F) (p c k j : ℕ) :
    afterRows A p c k p j = A p j := by simp [afterRows]


private theorem stores_congr {F : Type*} {s : State F} {n w : ℕ} {A B : ℕ → ℕ → F}
    (m : Stores s n w A) (eq : ∀ i < n, ∀ j < w, A i j = B i j) : Stores s n w B :=
  fun i hi j hj => (m i hi j hj).trans (eq i hi j hj)

private theorem atRow_congr {F : Type*} [Field F] {s : State F} {n m w c p i pc : ℕ}
    {ops : ℕ} {A B : ℕ → ℕ → F} {inv : F} (h : AtRow s n m w c p i pc A inv ops)
    (eq : ∀ j < n, ∀ k < w, A j k = B j k) : AtRow s n m w c p i pc B inv ops := by
  obtain ⟨a,b,d,e,f,g,k,hm,t⟩ := h
  exact ⟨a,b,d,e,f,g,k,stores_congr hm eq,t⟩

private theorem apply_next_row {F : Type*} [Field F] (A : ℕ → ℕ → F) {p c i j k w : ℕ}
    (him : i ≠ p) (hk : k < w) :
    singleRow (afterRows A p c i) p i w (A i c * (A p c)⁻¹) j k =
      afterRows A p c (i + 1) j k := by
  by_cases h : j = i
  · subst j
    simp [afterRows,singleRow,hk,him]
  · have he : j ≤ i ↔ j < i := by omega
    simp [singleRow,afterRows,h,he]

private theorem rows_finish {F : Type*} [Field F] {s : State F}
    {n m w c p ops : ℕ} {A : ℕ → ℕ → F}
    (h : AtRow s n m w c p n 17 (afterRows A p c n) (A p c)⁻¹ ops) :
    AtRow (trace s 1) n m w c p n 33 (afterRows A p c n) (A p c)⁻¹ ops := by
  classical
  obtain ⟨⟨running,r0,r1,r3,r4,r5,r6,r12,r13⟩,pc,r7,r9,r16,b,op,mem,sp⟩ := h
  simp [AtRow,Frame,trace,Function.iterate_succ_apply,step,rowReductionProgram,nextNat,
    pc,running,r0,r1,r3,r4,r5,r6,r7,r9,r12,r13,r16,b,op,mem,sp,Stores,within]
  exact ⟨mem,sp⟩

set_option maxHeartbeats 2400000 in
private theorem rows_many {F : Type*} [Field F] {s : State F}
    {n m w c p i ops : ℕ} {A : ℕ → ℕ → F} (hp : p < n) (hc : c < w)
    (rem : ℕ) (hr : i + rem = n)
    (h : AtRow s n m w c p i 17 (afterRows A p c i) (A p c)⁻¹ ops) :
    ∃ steps charged, charged ≤ rem * (1 + 2 * w) ∧
      AtRow (trace s steps) n m w c p n 33 (afterRows A p c n) (A p c)⁻¹ (ops + charged) := by
  induction rem generalizing s i ops with
  | zero =>
    have e : i = n := by omega
    subst i
    exact ⟨1,0,by simp,by simpa using rows_finish h⟩
  | succ rem ih =>
    have hi : i < n := by omega
    have remaining : i + 1 + rem = n := by omega
    by_cases ip : i = p
    · subst i
      have eq : afterRows A p c p = afterRows A p c (p + 1) := by
        funext i j
        have test : (i < p ∧ i ≠ p) ↔ (i < p+1 ∧ i ≠ p) := by omega
        simp only [afterRows,test]
      have rnext : AtRow (trace s 4) n m w c p (p + 1) 17 (afterRows A p c (p + 1)) (A p c)⁻¹ ops := by
        have he : trace s 4 = trace (trace s 2) 2 := trace_add s 2 2
        rw [he,←eq]
        exact zero_or_next (skip_pivot hp h)
      obtain ⟨t,q,hq,ht⟩ := ih remaining rnext
      refine ⟨t + 4,q,?_,?_⟩
      · exact hq.trans (Nat.mul_le_mul_right _ (by omega))
      · rw [trace_add]
        exact ht
    · have base : afterRows A p c i p c = A p c := afterRows_pivot A p c i c
      have ri : afterRows A p c i i c = A i c := by simp [afterRows]
      have h' : AtRow s n m w c p i 17 (afterRows A p c i) (afterRows A p c i p c)⁻¹ ops := by
        simpa only [base] using h
      have setup := row_setup hi hc ip h'
      have mid := row_many hp hi ip w (by simp) setup
      have eq := trace_add s (7 * w + 1) 6
      have pass : AtRow (trace s (7 * w + 1 + 6)) n m w c p i 31 (afterRows A p c (i + 1))
          (A p c)⁻¹ (ops + (1 + 2 * w)) := by
        rw [eq]
        rw [base,ri] at mid
        have v := atRow_congr mid (fun j _ k hk => apply_next_row A ip hk)
        simpa only [Nat.add_assoc] using v
      have eq' := trace_add s 2 (7 * w + 1 + 6)
      have pass' : AtRow (trace s (2 + (7 * w + 1 + 6))) n m w c p (i + 1) 17
          (afterRows A p c (i + 1)) (A p c)⁻¹ (ops + (1 + 2 * w)) := by
        rw [eq']
        exact zero_or_next pass
      obtain ⟨t,q,hq,ht⟩ := ih remaining pass'
      refine ⟨t + (2 + (7 * w + 1 + 6)),1 + 2 * w + q,?_,?_⟩
      · calc
          1+2*w+q ≤ 1+2*w+rem*(1+2*w) := Nat.add_le_add_left hq _
          _ = (rem+1)*(1+2*w) := by ring
      · rw [trace_add]
        simpa only [Nat.add_assoc] using ht
private def AtColumn {F : Type*} (s : State F) (n m w c pc : ℕ)
    (A : ℕ → ℕ → F) (ops : ℕ) : Prop :=
  Frame s n m w c ∧ s.pc = pc ∧ s.fieldOps = ops ∧ Stores s n w A ∧ within s n w

private def AtScan {F : Type*} (s : State F) (n m w c k : ℕ)
    (A : ℕ → ℕ → F) (ops : ℕ) : Prop :=
  AtColumn s n m w c 9 A ops ∧ s.naturals 7 = k

private def AtPivot {F : Type*} (s : State F) (n m w c k : ℕ)
    (A : ℕ → ℕ → F) (ops : ℕ) : Prop :=
  AtColumn s n m w c 15 A ops ∧ s.naturals 7 = k ∧ s.naturals 9 = k * w ∧ s.naturals 8 = enc w k c

private theorem scan_start {F : Type*} [Field F] {s : State F}
    {n m w c ops : ℕ} {A : ℕ → ℕ → F} (hc : c < m)
    (h : AtColumn s n m w c 7 A ops) :
    AtScan (trace s 2) n m w c 0 A ops := by
  classical
  obtain ⟨⟨running,r0,r1,r3,r4,r5,r6,r12,r13⟩,pc,oc,mem,sp⟩ := h
  simp [AtScan,AtColumn,Frame,trace,Function.iterate_succ_apply,step,rowReductionProgram,nextNat,
    pc,running,r0,r1,r3,r4,r5,r6,r12,r13,oc,hc,Stores,within]
  exact ⟨mem,sp⟩

private theorem scan_exit {F : Type*} [Field F] {s : State F}
    {n m w c ops : ℕ} {A : ℕ → ℕ → F}
    (h : AtScan s n m w c n A ops) :
    AtColumn (trace s 1) n m w c 39 A ops := by
  classical
  obtain ⟨⟨⟨running,r0,r1,r3,r4,r5,r6,r12,r13⟩,pc,oc,mem,sp⟩,r7⟩ := h
  simp [AtColumn,Frame,trace,Function.iterate_succ_apply,step,rowReductionProgram,
    pc,running,r0,r1,r3,r4,r5,r6,r7,r12,r13,oc,Stores,within]
  exact ⟨mem,sp⟩

set_option maxHeartbeats 1400000 in
private theorem scan_step {F : Type*} [Field F] {s : State F}
    {n m w c k ops : ℕ} {A : ℕ → ℕ → F} (hk : k < n) (hc : c < w)
    (h : AtScan s n m w c k A ops) :
    (A k c = 0 → AtScan (trace s 6) n m w c (k + 1) A (ops + 1)) ∧
      (A k c ≠ 0 → AtPivot (trace s 4) n m w c k A (ops + 1)) := by
  classical
  obtain ⟨⟨⟨running,r0,r1,r3,r4,r5,r6,r12,r13⟩,pc,oc,mem,sp⟩,r7⟩ := h
  have hval := mem k hk c hc
  unfold enc at hval
  have bound := addr_lt hk hc
  unfold within at sp
  constructor
  · intro zero
    simp [AtScan,AtColumn,Frame,trace,Function.iterate_succ_apply,step,rowReductionProgram,
      nextNat,touch,pc,running,r0,r1,r3,r4,r5,r6,r7,r12,r13,oc,hk,zero,enc,hval,Stores,within]
    exact ⟨mem,by unfold enc at bound; omega⟩
  · intro zero
    simp [AtPivot,AtColumn,Frame,trace,Function.iterate_succ_apply,step,rowReductionProgram,
      nextNat,touch,pc,running,r0,r1,r3,r4,r5,r6,r7,r12,r13,oc,hk,zero,enc,hval,Stores,within]
    exact ⟨mem,by unfold enc at bound; omega⟩

private theorem scan_many {F : Type*} [Field F] {s : State F}
    {n m w c k ops : ℕ} {A : ℕ → ℕ → F} (hc : c < w) (rem : ℕ) (hr : k + rem = n)
    (h : AtScan s n m w c k A ops) :
    (∃ steps charged, charged ≤ rem ∧ AtColumn (trace s steps) n m w c 39 A (ops + charged) ∧
      ∀ j, k ≤ j → j < n → A j c = 0) ∨
    (∃ steps charged, charged ≤ rem ∧ ∃ p, k ≤ p ∧ p < n ∧ A p c ≠ 0 ∧
      (∀ j, k ≤ j → j < p → A j c = 0) ∧ AtPivot (trace s steps) n m w c p A (ops + charged)) := by
  classical
  induction rem generalizing s k ops with
  | zero =>
    have he : k = n := by omega
    subst k
    exact .inl ⟨1,0,le_rfl,by simpa using scan_exit h,by omega⟩
  | succ rem ih =>
    have hk : k < n := by omega
    have hs := scan_step hk hc h
    by_cases zero : A k c = 0
    · have nxt := ih (by omega) (hs.1 zero)
      rcases nxt with ⟨steps,used,lt,rest,absent⟩|⟨steps,used,lt,p,l,u,nz,prev,rest⟩
      · left
        refine ⟨steps + 6,1 + used,by omega,?_,?_⟩
        · rw [trace_add]
          simpa only [Nat.add_assoc] using rest
        · intro j lj uj
          by_cases e : j = k
          · simpa [e] using zero
          · exact absent j (by omega) uj
      · right
        refine ⟨steps + 6,1 + used,by omega,p,by omega,u,nz,?_,?_⟩
        · intro j lj uj
          by_cases e : j = k
          · simpa [e] using zero
          · exact prev j (by omega) uj
        · rw [trace_add]
          simpa only [Nat.add_assoc] using rest
    · exact .inr ⟨4,1,by omega,k,le_rfl,hk,zero,by omega,hs.2 zero⟩

set_option maxHeartbeats 2200000 in
private theorem pivot_start {F : Type*} [Field F] {s : State F}
    {n m w c p ops : ℕ} {A : ℕ → ℕ → F} (hp : p < n) (hc : c < w) (nz : A p c ≠ 0)
    (h : AtPivot s n m w c p A ops) :
    AtRow (trace s 2) n m w c p 0 17 (afterRows A p c 0) (A p c)⁻¹ (ops + 1) := by
  classical
  obtain ⟨⟨⟨running,r0,r1,r3,r4,r5,r6,r12,r13⟩,pc,oc,mem,sp⟩,r7,r9,r8⟩ := h
  let f := Function.update s.fields (n * w) (A p c)⁻¹
  have bound := addr_lt hp hc
  unfold within at sp
  have hx : Frame (trace s 2) n m w c ∧ (trace s 2).pc = 17 ∧ (trace s 2).naturals 7 = p ∧
      (trace s 2).naturals 9 = p * w ∧ (trace s 2).naturals 16 = 0 ∧ (trace s 2).fields = f ∧
      (trace s 2).fieldOps = ops + 1 ∧ within (trace s 2) n w := by
    simp [Frame,within,trace,Function.iterate_succ_apply,step,rowReductionProgram,nextNat,
      nextField,touch,pc,running,r0,r1,r3,r4,r5,r6,r7,r8,r9,r12,r13,oc,mem p hp c hc,nz,f]
    omega
  obtain ⟨fr,pc',pos,base,i,fields,use,sp'⟩ := hx
  refine ⟨fr,pc',pos,base,i,?_,use,?_,sp'⟩
  · rw [fields]
    simp [f]
  · intro i hi j hj
    have b := addr_lt hi hj
    rw [fields]
    simp [f,Function.update_of_ne (show enc w i j ≠ n * w by omega),mem i hi j hj,afterRows]

def afterPivot {F : Type*} [Zero F] (A : ℕ → ℕ → F) (p k : ℕ) : ℕ → ℕ → F :=
  fun i j => if i = p ∧ j < k then 0 else A i j

private def ZeroRow {F : Type*} (s : State F) (n m w c p k : ℕ) (A : ℕ → ℕ → F)
    (ops : ℕ) : Prop :=
  AtColumn s n m w c 34 A ops ∧ s.naturals 9 = p*w ∧ s.naturals 10 = k

private theorem zero_start {F : Type*} [Field F] {s : State F} {n m w c p ops : ℕ}
    {A : ℕ → ℕ → F} {iv : F} (h : AtRow s n m w c p n 33 A iv ops) :
    ZeroRow (trace s 1) n m w c p 0 (afterPivot A p 0) ops := by
  classical
  obtain ⟨⟨running,r0,r1,r3,r4,r5,r6,r12,r13⟩,pc,r7,r9,r16,b,op,mem,sp⟩ := h
  simp [ZeroRow,AtColumn,Frame,trace,Function.iterate_succ_apply,step,rowReductionProgram,nextNat,
    pc,running,r0,r1,r3,r4,r5,r6,r7,r9,r12,r13,r16,b,op,Stores,afterPivot,within]
  exact ⟨mem,sp⟩

private theorem zero_exit {F : Type*} [Field F] {s : State F} {n m w c p ops : ℕ}
    {A : ℕ → ℕ → F} (h : ZeroRow s n m w c p w A ops) :
    AtColumn (trace s 1) n m w c 39 A ops := by
  classical
  obtain ⟨⟨⟨running,r0,r1,r3,r4,r5,r6,r12,r13⟩,pc,op,mem,sp⟩,r9,r10⟩ := h
  simp [AtColumn,Frame,trace,Function.iterate_succ_apply,step,rowReductionProgram,nextNat,
    pc,running,r0,r1,r3,r4,r5,r6,r9,r10,r12,r13,op,Stores,within]
  exact ⟨mem,sp⟩

set_option maxHeartbeats 2200000 in
private theorem zero_step {F : Type*} [Field F] {s : State F} {n m w c p k ops : ℕ}
    {A : ℕ → ℕ → F} (hp : p < n) (hk : k < w)
    (h : ZeroRow s n m w c p k (afterPivot A p k) ops) :
    ZeroRow (trace s 5) n m w c p (k+1) (afterPivot A p (k+1)) ops := by
  classical
  obtain ⟨⟨⟨running,r0,r1,r3,r4,r5,r6,r12,r13⟩,pc,op,mem,sp⟩,r9,r10⟩ := h
  let data := Function.update s.fields (enc w p k) 0
  have bound := addr_lt hp hk
  unfold enc at bound
  unfold within at sp
  have hv : Frame (trace s 5) n m w c ∧ (trace s 5).pc = 34 ∧ (trace s 5).naturals 9 = p*w ∧
      (trace s 5).naturals 10 = k+1 ∧ (trace s 5).fieldOps = ops ∧ (trace s 5).fields = data ∧
      within (trace s 5) n w := by
    simp [Frame,within,trace,Function.iterate_succ_apply,step,rowReductionProgram,nextNat,
      nextField,touch,pc,running,r0,r1,r3,r4,r5,r6,r9,r10,r12,r13,op,hk,data,enc]
    omega
  obtain ⟨fr,hpc,pivot,k',hc,hs,hsp⟩ := hv
  refine ⟨⟨fr,hpc,hc,?_,hsp⟩,pivot,k'⟩
  intro i hi j hj
  rw [hs]
  by_cases he : enc w i j = enc w p k
  · obtain ⟨rfl,rfl⟩ := addr_inj hj hk he
    simp [data, afterPivot]
  · have hd : ¬(i=p ∧ j=k) := by rintro ⟨rfl,rfl⟩; exact he rfl
    have test : (i = p ∧ j < k+1) ↔ (i = p ∧ j < k) := by omega
    simp only [data,Function.update_of_ne he,mem i hi j hj,afterPivot,test]

private theorem zero_many {F : Type*} [Field F] {s : State F} {n m w c p k ops : ℕ}
    {A : ℕ → ℕ → F} (hp : p < n) (rem : ℕ) (left : k+rem=w)
    (h : ZeroRow s n m w c p k (afterPivot A p k) ops) :
    AtColumn (trace s (5*rem+1)) n m w c 39 (afterPivot A p w) ops := by
  induction rem generalizing s k with
  | zero =>
    have e : k=w := by omega
    subst k
    exact zero_exit h
  | succ rem ih =>
    have hs : trace s (5*(rem+1)+1) = trace (trace s 5) (5*rem+1) := by
      rw [show 5*(rem+1)+1 = (5*rem+1)+5 by omega]
      exact Function.iterate_add_apply ..
    rw [hs]
    exact ih (by omega) (zero_step hp (by omega) h)

private theorem column_advance {F : Type*} [Field F] {s : State F} {n m w c ops : ℕ}
    {A : ℕ → ℕ → F} (h : AtColumn s n m w c 39 A ops) :
    AtColumn (trace s 2) n m w (c+1) 7 A ops := by
  classical
  obtain ⟨⟨running,r0,r1,r3,r4,r5,r6,r12,r13⟩,pc,op,mem,sp⟩ := h
  simp [AtColumn,Frame,trace,Function.iterate_succ_apply,step,rowReductionProgram,nextNat,
    pc,running,r0,r1,r3,r4,r5,r6,r12,r13,op,Stores,within]
  exact ⟨mem,sp⟩

/-- The next source column after subtracting multiples of its first nonzero row. -/
noncomputable def reduceColumn {F : Type*} [Field F] (A : ℕ → ℕ → F) (n w c : ℕ) :
    ℕ → ℕ → F := by
  classical
  exact if found : ∃ p, p < n ∧ A p c ≠ 0 then
    afterPivot (afterRows A (Nat.find found) c n) (Nat.find found) w
  else A

private theorem reduceColumn_absent {F : Type*} [Field F] (A : ℕ → ℕ → F) (n w c : ℕ)
    (absent : ∀ i < n, A i c = 0) : reduceColumn A n w c = A := by
  classical
  simp [reduceColumn, show ¬∃ p, p<n ∧ A p c≠0 by
    rintro ⟨p,lp,ne⟩
    exact ne (absent p lp)]

private theorem reduceColumn_found {F : Type*} [Field F] (A : ℕ → ℕ → F) {n w c p : ℕ}
    (hp : p < n) (nonzero : A p c ≠ 0) (first : ∀ j < p, A j c = 0) :
    reduceColumn A n w c = afterPivot (afterRows A p c n) p w := by
  classical
  have h : ∃ j, j<n ∧ A j c≠0 := ⟨p,hp,nonzero⟩
  have eq : Nat.find h=p := by
    apply le_antisymm (Nat.find_min' h ⟨hp,nonzero⟩)
    by_contra! b
    exact (Nat.find_spec h).2 (first _ b)
  simp [reduceColumn,h,eq]

private theorem column_cost {F : Type*} [Field F] {s : State F} {n m w c ops : ℕ}
    {A : ℕ → ℕ → F} (hc : c < m) (hw : m ≤ w)
    (h : AtColumn s n m w c 7 A ops) :
    ∃ steps use, use ≤ n + 1 + n*(1+2*w) ∧
      AtColumn (trace s steps) n m w (c+1) 7 (reduceColumn A n w c) (ops+use) := by
  have hc' : c<w := by omega
  rcases scan_many hc' n (by simp) (scan_start hc h) with
    ⟨steps,u,hu,scanned,absent⟩ | ⟨steps,u,hu,p,_,hp,nonzero,first,scanned⟩
  · have a := column_advance scanned
    refine ⟨2+steps+2,u,by omega,?_⟩
    rw [show 2+steps+2 = (2+steps)+2 by omega,trace_add,trace_add,
      reduceColumn_absent A n w c (fun j hj => absent j (Nat.zero_le j) hj)]
    exact a
  · have start := pivot_start hp hc' nonzero scanned
    obtain ⟨t,v,hv,elim⟩ := rows_many hp hc' n (by simp) start
    have zero := zero_many hp w (by simp) (zero_start elim)
    have advance := column_advance zero
    refine ⟨2+(5*w+1)+1+t+2+steps+2, u+1+v,by omega,?_⟩
    rw [trace_add,trace_add,trace_add,
      trace_add,trace_add,trace_add,
      reduceColumn_found A hp nonzero (fun j hj => first j (Nat.zero_le j) hj)]
    simpa only [Nat.add_assoc] using advance

/-- The same pivot operation, applied from column `c` to `c + count - 1`. -/
noncomputable def reduceColumns {F : Type*} [Field F] (n w : ℕ) (count : ℕ)
    (A : ℕ → ℕ → F) (c : ℕ) : ℕ → ℕ → F :=
  match count with
  | 0 => A
  | k+1 => reduceColumns n w k (reduceColumn A n w c) (c+1)

private theorem columns_run {F : Type*} [Field F] {s : State F} {n m w c ops : ℕ}
    {A : ℕ → ℕ → F} {rem : ℕ} (hw : m ≤ w) (r : c+rem=m)
    (h : AtColumn s n m w c 7 A ops) :
    ∃ t use, use ≤ rem*(n+1+n*(1+2*w)) ∧
      AtColumn (trace s t) n m w m 7 (reduceColumns n w rem A c) (ops+use) := by
  induction rem generalizing s c ops A with
  | zero =>
    have hcm : c=m := by omega
    subst c
    exact ⟨0,0,by simp,by simpa only [reduceColumns,Function.iterate_zero_apply,Nat.add_zero] using h⟩
  | succ rem ih =>
    have hc : c<m := by omega
    obtain ⟨t,u,hu,out⟩ := column_cost hc hw h
    obtain ⟨t',v,hv,result⟩ := ih (by omega) out
    refine ⟨t'+t,u+v,?_ ,?_⟩
    · rw [Nat.succ_mul]
      exact (Nat.add_comm u v).le.trans (Nat.add_le_add hv hu)
    · rw [trace_add]
      simpa only [reduceColumns,Nat.add_assoc] using result

private theorem finish {F : Type*} [Field F] {s : State F} {n m w ops : ℕ}
    {A : ℕ → ℕ → F} (h : AtColumn s n m w m 7 A ops) :
    let z := trace s 4
    z.status = .done ∧ z.naturals 0=0 ∧ z.naturals 1=n*w ∧ z.fieldOps=ops ∧
      Stores z n w A ∧ within z n w := by
  classical
  obtain ⟨⟨running,r0,r1,r3,r4,r5,r6,r12,r13⟩,pc,op,mem,sp⟩ := h
  dsimp only
  simp [trace,Function.iterate_succ_apply,step,rowReductionProgram,nextNat,pc,running,
    r0,r1,r3,r4,r5,r6,r12,r13,op,Stores,within]
  exact ⟨mem,by unfold within at sp; omega⟩

/-- Serialize the two adjacent row blocks in row-major order. -/
def flattenRows {F : Type*} (n w : ℕ) (A : ℕ → ℕ → F) : List F :=
  List.ofFn fun i : Fin (n*w) => A (i.val/w) (i.val%w)

private theorem flatten_at {F : Type*} (n w : ℕ) (A : ℕ → ℕ → F) {i j : ℕ}
    (hi : i<n) (hj : j<w) :
    (flattenRows n w A)[enc w i j]? = some (A i j) := by
  have b := addr_lt hi hj
  have hw : 0<w := by omega
  have div : enc w i j / w = i := by
    unfold enc
    rw [Nat.add_comm, Nat.mul_comm i w, Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt hj, zero_add]
  have mod : enc w i j % w = j := by
    unfold enc
    simp [Nat.add_mod, Nat.mod_eq_of_lt hj]
  simp [flattenRows,List.getElem?_ofFn,b,div,mod]

set_option maxHeartbeats 2200000 in
/-- Gaussian elimination for an arbitrary augmented matrix is carried out by a
single finite FieldRAM program. Its output is the augmented array after all
the prescribed column operations. The cost counts every test, inversion, and
row operation, and the program needs at most three extra field cells. -/
theorem rowReductionProgram_executes {F : Type*} [Field F] (A : ℕ → ℕ → F) (n m r : ℕ) :
    let w := m+r
    let I : Input F := ⟨[n,m,r],flattenRows n w A⟩
    let O : Output F := ⟨[],flattenRows n w (reduceColumns n w m A 0)⟩
    ComputesWithWorkspace rowReductionProgram I O (m*(n+1+n*(1+2*w))) 3 := by
  classical
  let w := m+r
  let I : Input F := ⟨[n,m,r],flattenRows n w A⟩
  let s := initial I
  have p : s.pc=0 := rfl
  have st : s.status=.running := rfl
  have r0 : s.naturals 0=n := rfl
  have r1 : s.naturals 1=m := rfl
  have r2 : s.naturals 2=r := rfl
  have exactSpace : s.fieldSpace=n*w := by simp [s,I,initial,flattenRows]
  have ops : s.fieldOps=0 := rfl
  have mem : Stores s n w A := by
    intro i hi j hj
    simp [s,I,initial,flatten_at n w A hi hj]
  let z := trace s 7
  have init : AtColumn z n m w 0 7 A 0 := by
    simp [z,trace,Function.iterate_succ_apply,step,rowReductionProgram,AtColumn,Frame,
      nextNat,p,st,r0,r1,r2,w,ops,Stores,within,exactSpace]
    intro i hi j hj
    exact mem i hi j hj
  obtain ⟨t,charged,chargeBound,matrix⟩ := columns_run (show m≤w by dsimp [w]; omega) (Nat.zero_add m) init
  have result := finish (by simpa only [Nat.zero_add] using matrix)
  obtain ⟨status,n0,n1,ops',mf,space⟩ := result
  let done := trace (trace z t) 4
  have run_eq (f : ℕ) : run rowReductionProgram I f = trace s f := by
    induction f with
    | zero => rfl
    | succ f ih =>
      rw [run,ih]
      exact (Function.iterate_succ_apply' ..).symm
  have run_final : run rowReductionProgram I (4+t+7)=done := by
    rw [run_eq,trace_add,trace_add]
  refine ⟨4+t+7,charged,done.fieldSpace,?_,chargeBound,?_⟩
  · unfold Executes
    rw [run_final]
    refine ⟨status,?_,ops',rfl⟩
    unfold readOutput
    change done.naturals 0=0 at n0
    change done.naturals 1=n*w at n1
    rw [n0,n1]
    simp only [List.ofFn_zero,Output.mk.injEq,true_and]
    unfold flattenRows
    congr 1
    funext i
    have ip : i.val<n*w := i.isLt
    have hw : 0<w := Nat.pos_of_ne_zero (fun e => by simpa [e] using ip)
    have ri := (Nat.div_lt_iff_lt_mul hw).mpr ip
    have rj := Nat.mod_lt i.val hw
    have same : enc w (i.val / w) (i.val % w)=i.val := by
      unfold enc
      rw [Nat.mul_comm]
      exact Nat.div_add_mod _ _
    have hval := mf _ ri _ rj
    rw [same] at hval
    exact hval
  · change done.fieldSpace ≤ (flattenRows n w A).length + 3
    change done.fieldSpace ≤ n*w+3 at space
    simpa only [flattenRows,List.length_ofFn] using space

open GaussianElimination

def columnMap {F : Type*} [Field F] {n m : ℕ} (Q : Matrix (Fin n) (Fin m) F)
    (j : ℕ) : (Fin n → F) →ₗ[F] F :=
  if h : j < m then (LinearMap.proj (⟨j,h⟩ : Fin m)).comp Q.vecMulLinear
  else if h : j - m < n then LinearMap.proj (⟨j-m,h⟩ : Fin n) else 0

def augment {F : Type*} [Field F] {n m : ℕ} (Q : Matrix (Fin n) (Fin m) F)
    (xs : List (Fin n → F)) (i j : ℕ) : F :=
  if h : i < xs.length then columnMap Q j xs[i] else 0

private theorem augment_get {F : Type*} [Field F] {n m : ℕ} (Q : Matrix (Fin n) (Fin m) F)
    {xs : List (Fin n → F)} {i : ℕ} (hi : i < xs.length) (j : ℕ) :
    augment Q xs i j = columnMap Q j xs[i] := by simp [augment,hi]

private theorem augment_when_large {F : Type*} [Field F] {n m : ℕ}
    (Q : Matrix (Fin n) (Fin m) F) (xs : List (Fin n → F)) (i j : ℕ) (hj : m+n ≤ j) :
    augment Q xs i j=0 := by
  simp [augment,columnMap,show ¬ j < m by omega,show ¬ j-m < n by omega]

private theorem elimination_length {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (xs : List (Fin n → F)) (L : (Fin n → F) →ₗ[F] F) :
    (eliminateColumn xs L).length = xs.length := by
  unfold eliminateColumn
  split <;> simp

private theorem reduceColumn_matches {F : Type*} [Field F] [DecidableEq F] {n m : ℕ}
    (Q : Matrix (Fin n) (Fin m) F) (xs : List (Fin n → F)) (hl : xs.length=n) (c : ℕ) :
    reduceColumn (augment Q xs) n (m+n) c = augment Q (eliminateColumn xs (columnMap Q c)) := by
  let L := columnMap Q c
  by_cases found : ∃ p, p<n ∧ augment Q xs p c≠0
  · let p := Nat.find found
    have hp : p<n := (Nat.find_spec found).1
    have nz : augment Q xs p c≠0 := (Nat.find_spec found).2
    have hp' : p<xs.length := by rw [hl]; exact hp
    have prev (i : ℕ) (hi : i<p) : augment Q xs i c=0 := by
      have no := Nat.find_min found hi
      by_contra hn
      exact no ⟨by omega,hn⟩
    let pivot := xs[p]
    have nonzero : L pivot ≠ 0 := by
      rw [augment_get Q hp' c] at nz
      exact nz
    have eqFind : xs.find? (fun q => decide (L q ≠ 0)) = some pivot := by
      apply List.find?_eq_some_iff_getElem.mpr
      refine ⟨by simpa using nonzero,p,hp',rfl,?_⟩
      intro i hi
      have hix : i<xs.length := by omega
      have eq := prev i hi
      rw [augment_get Q hix] at eq
      simp [L,eq]
    change _ = augment Q (eliminateColumn xs L)
    rw [reduceColumn_found (p:=p) _ hp nz prev,eliminateColumn,eqFind]
    funext i j
    by_cases hi : i<n
    · have hix : i<xs.length := by rwa [hl]
      have hxmap : i<(xs.map (clearPivot L pivot)).length := by simpa using hix
      have lhs : augment Q (xs.map (clearPivot L pivot)) i j =
          augment Q xs i j - (augment Q xs i c * (augment Q xs p c)⁻¹) * augment Q xs p j := by
        rw [augment_get Q hxmap,augment_get Q hix,augment_get Q hix,augment_get Q hp',augment_get Q hp']
        simp only [List.getElem_map,clearPivot,LinearMap.sub_apply,LinearMap.id_apply,
          LinearMap.smulRight_apply,LinearMap.smul_apply,map_sub,map_smul,smul_eq_mul]
        change _ = _ - (L xs[i] * (L pivot)⁻¹) * columnMap Q j pivot
        rw [mul_comm (L pivot)⁻¹ (L xs[i])]
      rw [lhs]
      by_cases ip : i=p
      · subst i
        by_cases hj : j<m+n
        · simp [afterPivot,hj,nz]
        · have z := augment_when_large Q xs p j (by omega)
          simp [afterPivot,afterRows,hj,z]
      · simp [afterPivot,afterRows,hi,ip]
    · have nip : i≠p := by omega
      have hix : ¬i<xs.length := by rwa [hl]
      simp [afterPivot,afterRows,hi,nip,augment,hix]
  · have no (i : ℕ) (hi : i<n) : augment Q xs i c=0 := by
      by_contra h
      exact found ⟨i,hi,h⟩
    have e : xs.find? (fun q => decide (L q ≠ 0)) = none := by
      apply List.find?_eq_none.mpr
      intro v hv
      obtain ⟨i,hi,hv'⟩ := List.mem_iff_getElem.mp hv
      have h := no i (by omega)
      rw [augment_get Q hi,hv'] at h
      simp [L,h]
    change _ = augment Q (eliminateColumn xs L)
    rw [reduceColumn_absent _ _ _ _ no,eliminateColumn,e]

private theorem reduceColumns_matches {F : Type*} [Field F] [DecidableEq F] {n m : ℕ}
    (Q : Matrix (Fin n) (Fin m) F) (xs : List (Fin n → F)) (hl : xs.length=n)
    (count c : ℕ) :
    reduceColumns n (m+n) count (augment Q xs) c =
      augment Q (eliminateColumns xs (List.ofFn fun i : Fin count => columnMap Q (c+i.val))) := by
  induction count generalizing xs c with
  | zero => simp [reduceColumns,eliminateColumns]
  | succ count ih =>
    rw [reduceColumns,reduceColumn_matches _ _ hl,ih _ (by simpa [elimination_length] using hl),
      List.ofFn_succ,eliminateColumns]
    congr 2
    apply congrArg List.ofFn
    funext i
    congr 1
    change c+1+i.val=c+(i.val+1)
    omega

/-- Place the input matrix next to the rows of the identity, so that
the right block starts as the coefficient vectors of the original
rows. -/
noncomputable def augmentedInput {F : Type*} [Field F] {n m : ℕ}
    (Q : Matrix (Fin n) (Fin m) F) : Input F :=
  ⟨[n,m,n], flattenRows n (m+n) (augment Q (coordinateRows F n))⟩

/-- Read the coefficient block of a row-reduced augmented matrix, omitting
its zero rows. -/
def survivingRightRows {F : Type*} [Zero F] (n m : ℕ) (out : Output F) :
    Set (Fin n → F) :=
  {v | v ≠ 0 ∧ ∃ i : Fin n, ∀ j : Fin n, out.fields[enc (m+n) i (m+j.val)]? = some (v j)}

private theorem reduce_matched {F : Type*} [Field F] [DecidableEq F] {n m : ℕ}
    (Q : Matrix (Fin n) (Fin m) F) :
    reduceColumns n (m+n) m (augment Q (coordinateRows F n)) 0 =
      augment Q (eliminateColumns (coordinateRows F n) (columnEquations Q)) := by
  rw [reduceColumns_matches _ _ (by simp [coordinateRows])]
  congr 2
  unfold columnEquations
  congr 1
  funext i
  simp [columnMap,i.isLt]

private theorem reduce_length {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (xs : List (Fin n → F)) (ls : List ((Fin n → F) →ₗ[F] F)) :
    (eliminateColumns xs ls).length=xs.length := by
  induction ls generalizing xs with
  | nil => rfl
  | cons a ls ih => simp [eliminateColumns,ih,elimination_length]

/-- Reading the right block of the augmented elimination in row order and dropping
zero vectors yields the ordered Gaussian basis, with no identified duplicates. -/
theorem gaussianRowList_of_reduced_rows {F : Type*} [Field F] [DecidableEq F] {n m : ℕ}
    (Q : Matrix (Fin n) (Fin m) F) (read : Fin n → Fin n → F)
    (hread : ∀ i j : Fin n,
      read i j = reduceColumns n (m+n) m (augment Q (coordinateRows F n)) 0 i.val (m+j.val)) :
    ((List.ofFn read).filter (fun v ↦ decide (v ≠ 0))) = gaussianRowList Q := by
  let xs := eliminateColumns (coordinateRows F n) (columnEquations Q)
  have hlen : xs.length = n := by simp [xs, reduce_length, coordinateRows]
  have hrows : List.ofFn read = xs := by
    apply List.ext_getElem
    · simpa only [List.length_ofFn] using hlen.symm
    · intro i hil hir
      have hi : i < n := by simpa only [List.length_ofFn] using hil
      rw [List.getElem_ofFn]
      funext j
      rw [hread (⟨i,hi⟩ : Fin n) j, reduce_matched Q, augment_get Q hir]
      simp [columnMap, show ¬m+j.val<m by omega, j.isLt]
  rw [hrows]
  rfl

private theorem right_rows_exact {F : Type*} [Field F] [DecidableEq F] {n m : ℕ}
    (Q : Matrix (Fin n) (Fin m) F) :
    let B := reduceColumns n (m+n) m (augment Q (coordinateRows F n)) 0
    survivingRightRows n m ⟨[],flattenRows n (m+n) B⟩ = (gaussianRowKernel Q : Set (Fin n → F)) := by
  let xs := eliminateColumns (coordinateRows F n) (columnEquations Q)
  have lengthXS : xs.length=n := by simp [xs,reduce_length,coordinateRows]
  dsimp only
  rw [reduce_matched Q]
  change survivingRightRows n m ⟨[],flattenRows n (m+n) (augment Q xs)⟩ = _
  have hlook (i j : Fin n) (hi : i.val<xs.length) :
      (flattenRows n (m+n) (augment Q xs))[enc (m+n) i (m+j.val)]? = some (xs[i.val] j) := by
    rw [flatten_at _ _ _ i.isLt (by omega),augment_get Q hi]
    simp [columnMap,show ¬m+j.val<m by omega,Nat.add_sub_cancel_left,j.isLt]
  ext v
  constructor
  · rintro ⟨nonzero,i,h⟩
    have hi : i.val<xs.length := by rw [lengthXS]; exact i.isLt
    have e : xs[i.val]=v := funext fun j => Option.some.inj ((hlook i j hi).symm.trans (h j))
    have mem : v ∈ xs := e ▸ List.getElem_mem hi
    simpa [gaussianRowKernel,xs,nonzero] using mem
  · intro h
    have hv : v ∈ xs ∧ v≠0 := by simpa [gaussianRowKernel,xs] using h
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hv.1
    have ip : i<n := by rw [←lengthXS]; exact hi
    refine ⟨hv.2,⟨i,ip⟩,fun j => ?_⟩
    simpa only [e] using hlook ⟨i,ip⟩ j hi

/-- The nonzero right rows of the actual Gaussian FieldRAM execution form
a basis of the left kernel of the input matrix. This is the elimination
phase of the Berlekamp algorithm once its Frobenius matrix is available. -/
theorem rowReductionProgram_basis {F : Type*} [Field F] {n m : ℕ}
    (Q : Matrix (Fin n) (Fin m) F) :
    ∃ out : Output F,
      ComputesWithWorkspace rowReductionProgram (augmentedInput Q) out
        (m*(n+1+n*(1+2*(m+n)))) 3 ∧
      LinearIndepOn F id (survivingRightRows n m out) ∧
      Submodule.span F (survivingRightRows n m out) = LinearMap.ker Q.vecMulLinear := by
  classical
  let A := augment Q (coordinateRows F n)
  let B := reduceColumns n (m+n) m A 0
  refine ⟨⟨[],flattenRows n (m+n) B⟩,rowReductionProgram_executes A n m n,?_⟩
  rw [right_rows_exact Q]
  exact gaussianRowKernel_basis Q
/-- For the square matrix used in Berlekamp's algorithm, elimination needs at
most seven times the cube of its dimension in field operations. Its extra
workspace consists of three field cells. -/
theorem rowReductionProgram_square_basis {F : Type*} [Field F] {d : ℕ}
    (Q : Matrix (Fin d) (Fin d) F) (hd : 0 < d) :
    ∃ out : Output F,
      ComputesWithWorkspace rowReductionProgram (augmentedInput Q) out (7*d^3) 3 ∧
      LinearIndepOn F id (survivingRightRows d d out) ∧
      Submodule.span F (survivingRightRows d d out) = LinearMap.ker Q.vecMulLinear := by
  obtain ⟨out,run,hrs,sp⟩ := rowReductionProgram_basis Q
  obtain ⟨fuel,use,space,execution,cost,workspace⟩ := run
  have two : d ≤ d*d := by
    simpa only [mul_one] using Nat.mul_le_mul_left d (show 1 ≤ d by omega)
  have three : d*d ≤ d*d*d := by
    simpa only [mul_one] using Nat.mul_le_mul_left (d*d) (show 1 ≤ d by omega)
  have cost' : d*(d+1+d*(1+2*(d+d))) ≤ 7*d^3 := by
    nlinarith only [two,three]
  exact ⟨out,⟨fuel,use,space,execution,cost.trans cost',workspace⟩,hrs,sp⟩

end ANTLocal.Ch20.Berlekamp.GaussianMachine

namespace ANTLocal.Ch20.Berlekamp.GaussianMachine

open ANTLocal.Computation.FieldRAM GaussianElimination

namespace IdentityAugmentation

/-- Fill the augmented matrix from the highest address down. A left-block
destination always lies at or above its source, so copying preserves every
source that is still needed. -/
def program : Program :=
  [ .natAdd 2 0 1, .natMul 3 0 2, .natAdd 4 3 8, .natConst 5 1,
    .branchNatEq 4 8 19 5, .natSub 4 4 5, .natDiv 6 4 2, .natMod 7 4 2,
    .branchNatLt 7 1 9 13, .natMul 9 6 1, .natAdd 9 9 7, .fieldMove 4 9, .jump 4,
    .natSub 9 7 1, .branchNatEq 9 6 15 17, .fieldConst 4 1, .jump 4,
    .fieldConst 4 0, .jump 4, .natConst 0 0, .natAdd 1 3 8, .halt ]

private noncomputable abbrev exec {F : Type*} [Field F] (s : State F) (steps : ℕ) : State F :=
  (step program)^[steps] s

private theorem exec_add {F : Type*} [Field F] (s : State F) (m n : ℕ) :
    exec s (m+n)=exec (exec s n) m := Function.iterate_add_apply _ _ _ _

/-- At the left block use the original entry, and at the right block use the
corresponding entry of the identity matrix. -/
private def expected {F : Type*} [Field F] (A : ℕ → ℕ → F) (n m a : ℕ) : F :=
  let row := a/(m+n)
  let col := a%(m+n)
  if col<m then A row col else if col-m=row then 1 else 0

private theorem src_le_dst (n m a : ℕ) :
    a/(m+n)*m+a%(m+n) ≤ a := by
  have le := Nat.mul_le_mul_left (a/(m+n)) (show m ≤ m+n by omega)
  have decomp := Nat.div_add_mod a (m+n)
  rw [Nat.mul_comm (m+n)] at decomp
  omega

private def atCell {F : Type*} [Field F] (s : State F) (A : ℕ → ℕ → F)
    (n m k : ℕ) (original : ℕ → F) : Prop :=
  s.pc=4 ∧ s.status=.running ∧ s.naturals 0=n ∧ s.naturals 1=m ∧ s.naturals 2=m+n ∧
  s.naturals 3=n*(m+n) ∧ s.naturals 4=k ∧ s.naturals 5=1 ∧ s.naturals 8=0 ∧
  s.fieldOps=0 ∧ s.fieldSpace ≤ n*(m+n) ∧
  ∀ a<n*(m+n), s.fields a = if k ≤ a then expected A n m a else original a

set_option maxHeartbeats 2400000 in
private theorem fill_one {F : Type*} [Field F] {s : State F} {A : ℕ → ℕ → F}
    {original : ℕ → F} {n m k : ℕ} (hk : k<n*(m+n))
    (h : atCell s A n m (k+1) original)
    (old : ∀ a<n, ∀ b<m, original (a*m+b)=A a b) :
    atCell (exec s 9) A n m k original := by
  classical
  obtain ⟨pc,act,r0,r1,r2,r3,r4,r5,r8,ops,sp,mem⟩ := h
  let row := k/(m+n)
  let col := k%(m+n)
  let t := exec s 4
  have first : t.pc=8 ∧ t.status=.running ∧ t.naturals 0=n ∧ t.naturals 1=m ∧ t.naturals 2=m+n ∧
      t.naturals 3=n*(m+n) ∧ t.naturals 4=k ∧ t.naturals 5=1 ∧ t.naturals 8=0 ∧
      t.naturals 6=row ∧ t.naturals 7=col ∧ t.fields=s.fields ∧ t.fieldOps=0 ∧ t.fieldSpace=s.fieldSpace := by
    simp [t,exec,Function.iterate_succ_apply,step,program,nextNat,
      pc,act,r0,r1,r2,r3,r4,r5,r8,ops,row,col]
  obtain ⟨tp,ta,t0,t1,t2,t3,t4,t5,t8,t6,t7,tf,to',tw⟩ := first
  let data := Function.update s.fields k (expected A n m k)
  have hbound : row < n := by
    have hw : 0 < m+n := by
      by_contra! hn
      have z : m+n=0 := by omega
      rw [z,Nat.mul_zero] at hk
      omega
    exact (Nat.div_lt_iff_lt_mul hw).mpr hk
  have src := src_le_dst n m k
  change row*m+col ≤ k at src
  have cells : (exec t 5).pc=4 ∧ (exec t 5).status=.running ∧
      (exec t 5).naturals 0=n ∧ (exec t 5).naturals 1=m ∧ (exec t 5).naturals 2=m+n ∧
      (exec t 5).naturals 3=n*(m+n) ∧ (exec t 5).naturals 4=k ∧ (exec t 5).naturals 5=1 ∧
      (exec t 5).naturals 8=0 ∧ (exec t 5).fieldOps=0 ∧ (exec t 5).fieldSpace ≤ n*(m+n) ∧
      (exec t 5).fields=data := by
    by_cases left : col < m
    · have left' : k % (m+n) < m := left
      have val : s.fields (row*m+col)=A row col := by
        rw [mem _ (by omega),if_neg (by omega)]
        exact old row hbound col left
      have val' : s.fields ((k/(m+n))*m+k%(m+n))=A (k/(m+n)) (k%(m+n)) := val
      simp [exec,Function.iterate_succ_apply,step,program,nextNat,nextField,touch,
        tp,ta,t0,t1,t2,t3,t4,t5,t6,t7,t8,to',tf,tw,left,left',val,val',data,expected,row,col]
      have addressOrder := src_le_dst n m k
      omega
    · have left' : ¬ k % (m+n) < m := left
      by_cases same : col-m=row
      · have same' : k % (m+n)-m=k/(m+n) := same
        simp [exec,Function.iterate_succ_apply,step,program,nextNat,nextField,touch,
          tp,ta,t0,t1,t2,t3,t4,t5,t6,t7,t8,to',tf,tw,left,left',same,same',data,expected,row,col]
        omega
      · have same' : k % (m+n)-m≠k/(m+n) := same
        simp [exec,Function.iterate_succ_apply,step,program,nextNat,nextField,touch,
          tp,ta,t0,t1,t2,t3,t4,t5,t6,t7,t8,to',tf,tw,left,left',same,same',data,expected,row,col]
        omega
  obtain ⟨p,a,z0,z1,z2,z3,z4,z5,z8,u,w,b⟩ := cells
  rw [show exec s 9 = exec t 5 from exec_add s 5 4]
  refine ⟨p,a,z0,z1,z2,z3,z4,z5,z8,u,w,?_⟩
  intro i hi
  rw [b]
  by_cases eq : i=k
  · subst i
    simp [data]
  · have test : (k ≤ i) ↔ (k + 1 ≤ i) := by omega
    simp only [data,Function.update_of_ne eq,mem i hi,test]

private theorem fill_all {F : Type*} [Field F] {s : State F} {A : ℕ → ℕ → F}
    {original : ℕ → F} {n m k : ℕ} (hk : k≤n*(m+n)) (h : atCell s A n m k original)
    (old : ∀ a<n, ∀ b<m, original (a*m+b)=A a b) :
    atCell (exec s (9*k)) A n m 0 original := by
  induction k generalizing s with
  | zero => simpa only [mul_zero,Function.iterate_zero_apply] using h
  | succ k ih =>
    rw [Nat.mul_succ,exec_add]
    exact ih (by omega) (fill_one (by omega) h old)

private theorem finish {F : Type*} [Field F] {s : State F} {A : ℕ → ℕ → F}
    {original : ℕ → F} {n m : ℕ} (h : atCell s A n m 0 original) :
    let z := exec s 4
    z.status=.done ∧ z.naturals 0=0 ∧ z.naturals 1=n*(m+n) ∧
      z.fieldOps=0 ∧ z.fieldSpace ≤ n*(m+n) ∧
      ∀ a<n*(m+n), z.fields a=expected A n m a := by
  classical
  obtain ⟨pc,act,r0,r1,r2,r3,r4,r5,r8,ops,sp,mem⟩ := h
  dsimp only
  simp [exec,Function.iterate_succ_apply,step,program,nextNat,pc,act,r0,r1,r2,r3,r4,r5,r8,ops,sp]
  intro a ha
  simpa using mem a ha

/-- The identity augmentation completes in one physical run. Every written
field cell is part of the output, and neither a field operation nor a
temporary field cell is needed. -/
theorem program_executes {F : Type*} [Field F] (n m : ℕ) (A : ℕ → ℕ → F) :
    let I : Input F := ⟨[n,m],flattenRows n m A⟩
    let O : Output F := ⟨[],flattenRows n (m+n) (fun i j =>
      if j<m then A i j else if j-m=i then 1 else 0)⟩
    ComputesWithin program I O 0 (n*(m+n)) := by
  classical
  let I : Input F := ⟨[n,m],flattenRows n m A⟩
  let s := initial I
  have p : s.pc=0 := rfl
  have st : s.status=.running := rfl
  have r0 : s.naturals 0=n := rfl
  have r1 : s.naturals 1=m := rfl
  have r8 : s.naturals 8=0 := rfl
  have exactSpace : s.fieldSpace=n*m := by simp [s,I,initial,flattenRows]
  have ops : s.fieldOps=0 := rfl
  let z := exec s 4
  have init : atCell z A n m (n*(m+n)) s.fields := by
    have cap := Nat.mul_le_mul_left n (show m ≤ m+n by omega)
    simp [z,exec,Function.iterate_succ_apply,step,program,atCell,
      nextNat,p,st,r0,r1,r8,ops,exactSpace,Nat.add_comm n m,cap]
    intro a ha done
    omega
  have original (i : ℕ) (hi : i<n) (j : ℕ) (hj : j<m) : s.fields (i*m+j)=A i j := by
    have e := flatten_at n m A hi hj
    simp [s,I,initial,enc] at e ⊢
    rw [e]
    rfl
  let mid := exec z (9*(n*(m+n)))
  have hs : atCell mid A n m 0 s.fields := fill_all le_rfl init original
  let done := exec mid 4
  obtain ⟨status,n0,n1,cost,space,f⟩ := finish hs
  have run_eq (t : ℕ) : run program I t = exec s t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [run,ih]
      exact (Function.iterate_succ_apply' ..).symm
  have run_final : run program I (4+9*(n*(m+n))+4)=done := by
    rw [run_eq,exec_add,exec_add]
  refine ⟨4+9*(n*(m+n))+4,0,done.fieldSpace,?_,le_rfl,space⟩
  unfold Executes
  rw [run_final]
  refine ⟨status,?_,cost,rfl⟩
  unfold readOutput
  change done.naturals 0=0 at n0
  change done.naturals 1=n*(m+n) at n1
  rw [n0,n1]
  simp only [List.ofFn_zero,Output.mk.injEq,true_and]
  unfold flattenRows
  congr 1
  funext a
  exact f _ a.isLt


/-- Prepare exactly the augmented field layout consumed by the elimination
program. The input is the original matrix without identity cells. -/
theorem prepares_elimination {F : Type*} [Field F] {n m : ℕ} (Q : Matrix (Fin n) (Fin m) F) :
    let A := fun i j : ℕ => if hi : i<n then if hj : j<m then Q ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0
    ComputesWithin program ⟨[n,m],flattenRows n m A⟩ ⟨[],(augmentedInput Q).fields⟩ 0 (n*(m+n)) := by
  classical
  let A := fun i j : ℕ => if hi : i<n then if hj : j<m then Q ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0
  change ComputesWithin program ⟨[n,m],flattenRows n m A⟩
    ⟨[],(augmentedInput Q).fields⟩ 0 (n*(m+n))
  have reduce : (augmentedInput Q).fields =
      flattenRows n (m+n) (fun i j => if j<m then A i j else if j-m=i then 1 else 0) := by
    unfold augmentedInput flattenRows
    simp only
    apply congrArg List.ofFn
    funext a
    let i := a.val/(m+n)
    let j := a.val%(m+n)
    have hw : 0<m+n := Nat.pos_of_ne_zero (fun e => by simpa [e] using a.isLt)
    have hi : i<n := (Nat.div_lt_iff_lt_mul hw).mpr a.isLt
    have hj : j<m+n := Nat.mod_lt a.val hw
    change augment Q (coordinateRows F n) i j = if j<m then A i j else if j-m=i then 1 else 0
    have hx : i<(coordinateRows F n).length := by simpa [coordinateRows] using hi
    rw [augment_get Q hx]
    have elem : (coordinateRows F n)[i]=Pi.single (⟨i,hi⟩ : Fin n) (1:F) := by
      unfold coordinateRows
      simp only [List.getElem_ofFn]
    rw [elem]
    by_cases left : j<m
    · simp [columnMap,left,A,hi,Matrix.single_one_vecMul]
    · have right : j-m<n := by omega
      simp [columnMap,left,right,Pi.single_apply,Fin.ext_iff,eq_comm]
  rw [reduce]
  exact program_executes n m A

end IdentityAugmentation

end ANTLocal.Ch20.Berlekamp.GaussianMachine

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.Sampling
open Polynomial

variable (F : Type*) [Field F] [Fintype F]

private theorem add_pow_card (A : Type*) [CommRing A] [Algebra F A] (a b : A) :
    (a+b)^Fintype.card F = a^Fintype.card F+b^Fintype.card F := by
  rcases subsingleton_or_nontrivial A with sub | live
  · exact Subsingleton.elim _ _
  · let p := ringChar F
    letI : CharP F p := ringChar.charP F
    letI : CharP A p := charP_of_injective_algebraMap (algebraMap F A).injective p
    obtain ⟨e, prime, h⟩ := FiniteField.card F p
    letI : Fact p.Prime := ⟨prime⟩
    rw [h]
    exact map_add (iterateFrobenius A p (e:ℕ)) a b

/-- The fixed subalgebra of the cardinality Frobenius with checked closure
proofs, available for any commutative algebra over the finite base field. -/
noncomputable def fixedPowerSubalgebra (A : Type*) [CommRing A] [Algebra F A] :
    Subalgebra F A where
  carrier := {x | x^Fintype.card F = x}
  zero_mem' := zero_pow Fintype.card_pos.ne'
  one_mem' := one_pow _
  add_mem' {a b} ha hb := by
    change a^Fintype.card F=a at ha
    change b^Fintype.card F=b at hb
    change (a+b)^Fintype.card F=a+b
    rw [add_pow_card F A,ha,hb]
  mul_mem' {a b} ha hb := by
    change a^Fintype.card F=a at ha
    change b^Fintype.card F=b at hb
    change (a*b)^Fintype.card F=a*b
    rw [mul_pow,ha,hb]
  algebraMap_mem' a := by
    change (algebraMap F A a)^Fintype.card F = algebraMap F A a
    rw [← map_pow,FiniteField.pow_card]

/-- In any extension field the fixed points of the base-cardinality
Frobenius are exactly the base-field constants. -/
theorem fixed_power_iff_constant (E : Type*) [Field E] [Algebra F E] (a : E) :
    a ^ Fintype.card F = a ↔ ∃ x : F, algebraMap F E x = a := by
  classical
  constructor
  · intro ha
    let q := Fintype.card F
    let P : E[X] := X^q-X
    have q1 : 1<q := Fintype.one_lt_card
    have d : P.natDegree=q := by
      change (X^q - (X:E[X])).natDegree=q
      exact FiniteField.X_pow_card_sub_X_natDegree_eq E q1
    have ne : P≠0 := by
      intro h; rw [h,natDegree_zero] at d; omega
    let S := Finset.univ.image (algebraMap F E)
    have card : S.card=q := Finset.card_image_of_injective _ (algebraMap F E).injective
    have all : S ⊆ P.roots.toFinset := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset,mem_roots ne]
      simp [P,IsRoot,eval_sub,← map_pow,FiniteField.pow_card,q]
    have hroot : a∈P.roots.toFinset := by
      rw [Multiset.mem_toFinset,mem_roots ne]
      simp [P,IsRoot,eval_sub,q,ha]
    have hS : a∈S := by
      by_contra miss
      have count := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hroot,all⟩)
      rw [Finset.card_insert_of_notMem miss,card] at count
      have bound : P.roots.toFinset.card ≤ q :=
        (Multiset.toFinset_card_le _).trans ((card_roots' P).trans_eq d)
      omega
    obtain ⟨x,_,eq⟩ := Finset.mem_image.mp hS
    exact ⟨x,eq⟩
  · rintro ⟨x,rfl⟩
    rw [← map_pow,FiniteField.pow_card]

/-- The fixed subalgebra of a product of distinct irreducible factors has
one independent base-field coordinate per factor. The proof uses the CRT
equivalence of polynomial quotients and the finite-field root count. -/
theorem fixed_power_coordinates {ι : Type*} [Fintype ι] (g : ι → F[X])
    (irred : ∀ i, Irreducible (g i))
    (cop : ∀ i j, i≠j → IsCoprime (g i) (g j)) :
    Nonempty ((ι → F) ≃ₗ[F] fixedPowerSubalgebra F (AdjoinRoot (∏ i, g i))) := by
  classical
  letI (i : ι) : Fact (Irreducible (g i)) := ⟨irred i⟩
  let A := AdjoinRoot (∏ i, g i)
  let E := fun i => AdjoinRoot (g i)
  have ideals := Ideal.iInf_span_singleton cop
  let e : A ≃ₐ[F] (∀ i, E i) :=
    (Ideal.quotientEquivAlgOfEq F ideals.symm).trans (EdFComplexity.crtAlgEquiv F g cop)
  let coord : (ι → F) →ₗ[F] (∀ i, E i) :=
    LinearMap.pi fun i => (Algebra.linearMap F (E i)).comp (LinearMap.proj i)
  let inner : (ι → F) →ₗ[F] A := e.symm.toLinearEquiv.toLinearMap.comp coord
  have eval (c : ι → F) (i : ι) : e (inner c) i = algebraMap F (E i) (c i) := by
    change e (e.symm (coord c)) i = _
    simp [coord]
  have fixed (c : ι → F) : inner c ∈ fixedPowerSubalgebra F A := by
    change (inner c)^Fintype.card F=inner c
    apply e.injective
    rw [map_pow]
    funext i
    change (e (inner c) i)^Fintype.card F=e (inner c) i
    rw [eval,← map_pow,FiniteField.pow_card]
  let lift := inner.codRestrict (fixedPowerSubalgebra F A).toSubmodule fixed
  refine ⟨LinearEquiv.ofBijective lift ⟨?_,?_⟩⟩
  · intro c d h
    funext i
    have eq : inner c=inner d := congrArg Subtype.val h
    exact (algebraMap F (E i)).injective
      (by rw [← eval c i,← eval d i,eq])
  · intro x
    have xp : (x.val : A)^Fintype.card F=x.val := x.property
    have each (i : ι) : (e x.val i)^Fintype.card F=e x.val i := by
      have eq := congrArg e xp
      rw [map_pow] at eq
      exact congrFun eq i
    choose c hc using fun i => (fixed_power_iff_constant F (E i) (e x.val i)).mp (each i)
    refine ⟨c,Subtype.ext (e.injective ?_)⟩
    funext i
    change e (inner c) i = e x.val i
    rw [eval,hc]

/-- Its dimension is therefore the exact number of CRT factors. -/
theorem fixed_power_finrank {ι : Type*} [Fintype ι] (g : ι → F[X])
    (irred : ∀ i, Irreducible (g i))
    (cop : ∀ i j, i≠j → IsCoprime (g i) (g j)) :
    Module.finrank F (fixedPowerSubalgebra F (AdjoinRoot (∏ i, g i))) = Fintype.card ι := by
  obtain ⟨e⟩ := fixed_power_coordinates F g irred cop
  rw [← e.finrank_eq,Module.finrank_pi_fintype]
  simp

noncomputable def CheckedBasis {F : Type*} [Field F] [Fintype F] {r : ℕ}
    (f : F[X]) (g : Fin r → F[X]) : Prop :=
  ∃ b : Module.Basis (Fin r) F (fixedPowerSubalgebra F (AdjoinRoot f)),
    ∀ i, (g i).degree < f.degree ∧ AdjoinRoot.mk f (g i) = (b i : AdjoinRoot f)

end ANTLocal.Ch20.Berlekamp.Sampling
end

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp
open Polynomial

/-- Matrix rows may be formed by successive powers of the single residue
of the cardinality Frobenius, with the diagonal term subtracted. -/
theorem b1_row_coefficients {F : Type*} [Field F] [Fintype F]
    (f a : F[X]) (hf : f.Monic)
    (ha : AdjoinRoot.mk f a = (AdjoinRoot.root f) ^ Fintype.card F)
    (i j : Fin f.natDegree) :
    matrixQ f i j = ((a ^ i.val - X ^ i.val) %ₘ f).coeff j.val := by
  classical
  have hpow :
      AdjoinRoot.mk f ((X : F[X]) ^ (Fintype.card F * i.val)) =
        AdjoinRoot.mk f (a ^ i.val) := by
    rw [map_pow, map_pow, AdjoinRoot.mk_X, ha, pow_mul]
  have hsub :
      AdjoinRoot.mk f ((X : F[X]) ^ (Fintype.card F * i.val) - X ^ i.val) =
        AdjoinRoot.mk f (a ^ i.val - X ^ i.val) := by simp only [map_sub, hpow]
  simpa only [matrixQ, AdjoinRoot.modByMonicHom_mk] using
    congrArg (fun x => (AdjoinRoot.modByMonicHom hf x).coeff j.val) hsub

end ANTLocal.Ch20.Berlekamp
end

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp

open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM

/-- Each input bank contains the reduced Frobenius power for one row.
The matrix entry is its coefficient with the matching diagonal removed. -/
theorem b1_residue_row {F : Type*} [Field F] [Fintype F]
    (f a : F[X]) (hf : f.Monic)
    (ha : AdjoinRoot.mk f a = (AdjoinRoot.root f)^Fintype.card F)
    (i j : Fin f.natDegree) :
    matrixQ f i j = (rowPower f a i.val).coeff j.val -
        (if j.val=i.val then 1 else 0) := by
  have bound : ((X : F[X])^i.val).degree < f.degree := by
    rw [degree_X_pow,degree_eq_natDegree hf.ne_zero]
    exact WithBot.coe_lt_coe.mpr i.isLt
  have same : ((X:F[X])^i.val)%ₘ f=(X:F[X])^i.val :=
    (modByMonic_eq_self_iff hf).mpr bound
  have diff : (a^i.val-X^i.val)%ₘ f=(a^i.val)%ₘ f-(X^i.val)%ₘ f := by
    simp only [← AdjoinRoot.modByMonicHom_mk hf,map_sub]
  rw [b1_row_coefficients f a hf ha i j,diff,same,coeff_sub]
  simp [rowPower,coeff_X_pow,eq_comm]

namespace RowEmission

/-- Copy exactly one dense row and subtract one in the diagonal field.
The source residue, the shared unit cell, and other rows are read-only. -/
def emitCode (entry ret : ℕ) : Program :=
  [.natConst 80 0,.branchNatLt 80 81 (entry+2) ret,
   .natAdd 85 82 80,.natAdd 86 83 80,
   .branchNatEq 80 84 (entry+5) (entry+7),
   .fieldSub 86 85 87,.jump (entry+9),.fieldMove 86 85,.jump (entry+9),
   .natAdd 80 80 88,.jump (entry+1)]

theorem emitCode_length (entry ret : ℕ) : (emitCode entry ret).length=11 := rfl

structure EmitRegisters {F : Type*} (s : State F) (w src dst row one : ℕ) : Prop where
  width : s.naturals 81=w
  source : s.naturals 82=src
  dest : s.naturals 83=dst
  diagonal : s.naturals 84=row
  unit : s.naturals 87=one
  increment : s.naturals 88=1

private noncomputable abbrev exec {F : Type*} [Field F] (code : Program)
    (fuel : ℕ) (state : State F) := (step code)^[fuel] state

private theorem exec_append {F : Type*} [Field F] (code : Program)
    (a b : ℕ) (s : State F) :
    exec code (a+b) s=exec code b (exec code a s) := by
  rw [Nat.add_comm]
  exact Function.iterate_add_apply ..

private theorem exec_run {F : Type*} [Field F] (code : Program) (inpt : Input F)
    (t fuel : ℕ) : run code inpt (t+fuel)=exec code fuel (run code inpt t) := by
  induction fuel with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ,run,ih]
    exact (Function.iterate_succ_apply' _ _ _).symm

private theorem registers_keep {F : Type*} {s t : State F} {w src dst row one : ℕ}
    (r : EmitRegisters s w src dst row one)
    (same : ∀ i, i ≠ 80 → i ≠ 85 → i ≠ 86 → t.naturals i=s.naturals i) :
    EmitRegisters t w src dst row one := by
  exact ⟨(same 81 (by decide) (by decide) (by decide)).trans r.width,
    (same 82 (by decide) (by decide) (by decide)).trans r.source,
    (same 83 (by decide) (by decide) (by decide)).trans r.dest,
    (same 84 (by decide) (by decide) (by decide)).trans r.diagonal,
    (same 87 (by decide) (by decide) (by decide)).trans r.unit,
    (same 88 (by decide) (by decide) (by decide)).trans r.increment⟩

set_option maxHeartbeats 1200000 in
-- Keep the symbolic eight-instruction iteration at separate field and control updates.
private theorem emit_column {F : Type*} [Field F] (code : Program)
    (s : State F) (entry ret w src dst row one j : ℕ)
    (fetch : ∀ i < 11, code[entry+i]?=(emitCode entry ret)[i]?)
    (pc : s.pc=entry+1) (live : s.status=.running)
    (regs : EmitRegisters s w src dst row one) (count : s.naturals 80=j) (small : j < w)
    (apart : src+w ≤ dst) (unitpos : one < dst) :
    let z := exec code 8 s
    z.pc=entry+1 ∧ z.status=.running ∧ z.naturals 80=j+1 ∧
      (∀ r, r ≠ 80 → r ≠ 85 → r ≠ 86 → z.naturals r=s.naturals r) ∧
      z.fields=Function.update s.fields (dst+j)
        (s.fields (src+j)-if j=row then s.fields one else 0) ∧
      z.fieldOps=s.fieldOps+(if j=row then 1 else 0) ∧
      z.fieldSpace ≤ max s.fieldSpace (dst+j+1) := by
  let a := {s with pc:=entry+2}
  let b := nextNat a 85 (src+j)
  let c := nextNat b 86 (dst+j)
  let d := {c with pc:=if j=row then entry+5 else entry+7}
  have sn : code[entry+1]?=some (.branchNatLt 80 81 (entry+2) ret) := fetch 1 (by decide)
  have sa : code[entry+2]?=some (.natAdd 85 82 80) := fetch 2 (by decide)
  have sb : code[entry+3]?=some (.natAdd 86 83 80) := fetch 3 (by decide)
  have sc : code[entry+4]?=some (.branchNatEq 80 84 (entry+5) (entry+7)) := fetch 4 (by decide)
  have sd : code[entry+5]?=some (.fieldSub 86 85 87) := fetch 5 (by decide)
  have se : code[entry+6]?=some (.jump (entry+9)) := fetch 6 (by decide)
  have sf : code[entry+7]?=some (.fieldMove 86 85) := fetch 7 (by decide)
  have sg : code[entry+8]?=some (.jump (entry+9)) := fetch 8 (by decide)
  have sh : code[entry+9]?=some (.natAdd 80 80 88) := fetch 9 (by decide)
  have si : code[entry+10]?=some (.jump (entry+1)) := fetch 10 (by decide)
  have oneStep : step code s=a := by
    simp [step,pc,live,sn,count,regs.width,small,a]
  have twoStep : step code a=b := by
    simp [step,a,live,sa,regs.source,count,b]
  have threeStep : step code b=c := by
    simp [step,b,a,nextNat,live,sb,regs.dest,count,c]
  have fourStep : step code c=d := by
    simp [step,c,b,a,nextNat,live,sc,count,regs.diagonal,d]
  let write := fun i : ℕ => s.fields (src+j) - (if i=row then s.fields one else 0)
  let charge := if j=row then 1 else 0
  let writeState := { c with
    pc := entry+9
    fields := Function.update s.fields (dst+j) (write j)
    fieldOps := s.fieldOps+charge
    fieldSpace := max s.fieldSpace (dst+j+1) }
  have spaceSrc : src+j+1 ≤ dst+j+1 := by omega
  have spaceOne : one+1 ≤ dst+j+1 := by omega
  have max1 : max (max s.fieldSpace (dst+j+1)) (src+j+1) =
      max s.fieldSpace (dst+j+1) :=
    max_eq_left (spaceSrc.trans (le_max_right _ _))
  have max2 : max (max s.fieldSpace (dst+j+1)) (one+1) =
      max s.fieldSpace (dst+j+1) :=
    max_eq_left (spaceOne.trans (le_max_right _ _))
  have fieldSteps : exec code 2 d=writeState := by
    rw [show (2:ℕ)=1+1 from rfl,exec_append]
    simp only [exec,Function.iterate_one]
    by_cases h : j=row
    · have short : step code d =
          { c with
             pc := entry+6
             fields := Function.update s.fields (dst+j) (write j)
             fieldOps := s.fieldOps+charge
             fieldSpace := max s.fieldSpace (dst+j+1) } := by
        simp [step,d,c,b,a,nextNat,nextField,touch,live,sd,regs.unit,h,write,charge]
        rw [max_eq_left (show src≤dst by omega),max_eq_left (show one≤dst+row by omega)]
      rw [short]
      simp [step,c,b,a,nextNat,live,se,writeState]
    · have short : step code d =
          { c with
            pc := entry+8
            fields := Function.update s.fields (dst+j) (write j)
            fieldOps := s.fieldOps+charge
            fieldSpace := max s.fieldSpace (dst+j+1) } := by
        simp [step,d,c,b,a,nextNat,nextField,touch,live,sf,h,write,charge,max1]
      rw [short]
      simp [step,c,b,a,nextNat,live,sg,writeState]
  let up := nextNat writeState 80 (j+1)
  have incStep : step code writeState=up := by
    simp [step,writeState,c,b,a,nextNat,live,sh,count,regs.increment,up]
  have jumpStep : step code up={up with pc:=entry+1} := by
    simp [step,up,nextNat,writeState,c,b,a,live,si]
  have ran : exec code 8 s={up with pc:=entry+1} := by
    rw [show 8=1+(1+(1+(1+(2+(1+1))))) by decide]
    simp only [exec_append]
    simp only [exec,Function.iterate_one,oneStep,twoStep,threeStep,fourStep]
    change step code (step code (exec code 2 d))=_
    rw [fieldSteps,incStep,jumpStep]
  dsimp only
  rw [ran]
  refine ⟨rfl,live,by simp [up,nextNat],?_,rfl,rfl,le_rfl⟩
  intro i a' b' c'
  simp [up,writeState,c,b,a,nextNat,Function.update_of_ne a',Function.update_of_ne b',
    Function.update_of_ne c']

private theorem cursor_cost (row j : ℕ) :
    (if row < j then 1 else 0)+(if j=row then 1 else 0)=(if row < j+1 then 1 else 0) := by
  by_cases a : j=row
  · subst row; simp
  · by_cases b : row < j
    · simp [a,b,show row < j+1 by omega]
    · simp [a,b,show ¬ row < j+1 by omega]

private structure EmitCursor {F : Type*} [Field F] (origin s : State F)
    (w src dst row one entry j : ℕ) : Prop where
  pc : s.pc=entry+1
  live : s.status=.running
  index : s.naturals 80=j
  regs : EmitRegisters s w src dst row one
  nats : ∀ i, i ≠ 80 → i ≠ 85 → i ≠ 86 → s.naturals i=origin.naturals i
  done : ∀ i < j, s.fields (dst+i)=origin.fields (src+i)-(if i=row then origin.fields one else 0)
  memory : ∀ i, i < dst ∨ dst+j ≤ i → s.fields i=origin.fields i
  cost : s.fieldOps=origin.fieldOps+(if row < j then 1 else 0)
  room : s.fieldSpace ≤ max origin.fieldSpace (dst+j)

private theorem cursor_next {F : Type*} [Field F] (code : Program)
    (origin s : State F) (entry ret w src dst row one j : ℕ)
    (fetch : ∀ i < 11, code[entry+i]?=(emitCode entry ret)[i]?)
    (h : EmitCursor origin s w src dst row one entry j) (small : j < w)
    (apart : src+w ≤ dst) (unitpos : one < dst) :
    EmitCursor origin (exec code 8 s) w src dst row one entry (j+1) := by
  obtain ⟨pc,live,index,nats,fields,cost,room⟩ :=
    emit_column code s entry ret w src dst row one j fetch h.pc h.live h.regs h.index small apart unitpos
  refine ⟨pc,live,index,registers_keep h.regs nats,fun i a b c => (nats i a b c).trans (h.nats i a b c),
    ?_,?_,?_,?_⟩
  · intro i advance
    by_cases t : i=j
    · subst i
      rw [fields,Function.update_self,h.memory (src+j) (Or.inl (by omega)),
        h.memory one (Or.inl unitpos)]
    · rw [fields,Function.update_of_ne (by omega)]
      exact h.done i (by omega)
  · intro i outside
    rw [fields,Function.update_of_ne (by omega)]
    exact h.memory i (by omega)
  · rw [cost,h.cost,Nat.add_assoc,cursor_cost]
  · exact room.trans (max_le
      (h.room.trans (max_le_max_left _ (by omega))) (le_max_right _ _))

private theorem cursor_iterate {F : Type*} [Field F] (code : Program)
    (origin start : State F) (entry ret w src dst row one : ℕ)
    (fetch : ∀ i < 11, code[entry+i]?=(emitCode entry ret)[i]?)
    (first : EmitCursor origin start w src dst row one entry 0)
    (apart : src+w ≤ dst) (unitpos : one < dst) :
    ∀ j ≤ w, EmitCursor origin (exec code (8*j) start) w src dst row one entry j := by
  intro j
  induction j with
  | zero =>
    intro _
    change EmitCursor origin start w src dst row one entry 0
    exact first
  | succ j ih =>
    intro hj
    rw [show 8*(j+1)=8*j+8 by omega,exec_append]
    exact cursor_next code origin _ entry ret w src dst row one j fetch (ih (by omega))
      (by omega) apart unitpos

attribute [local irreducible] run

/-- One actual row emission has one charged field subtraction if the
diagonal lies inside the row. The field output frame is exact outside the row. -/
theorem emitRow_correct {F : Type*} [Field F] (code : Program) (input : Input F)
    (time entry ret w src dst row one : ℕ)
    (fetch : ∀ i < 11, code[entry+i]?=(emitCode entry ret)[i]?)
    (pc : (run code input time).pc=entry) (live : (run code input time).status=.running)
    (regs : EmitRegisters (run code input time) w src dst row one)
    (apart : src+w ≤ dst) (unitpos : one < dst) :
    let s := run code input time
    let z := run code input (time+(8*w+2))
    z.pc=ret ∧ z.status=.running ∧
      (∀ i, i ≠ 80 → i ≠ 85 → i ≠ 86 → z.naturals i=s.naturals i) ∧
      (∀ i < w, z.fields (dst+i)=s.fields (src+i)-(if i=row then s.fields one else 0)) ∧
      (∀ i, i < dst ∨ dst+w ≤ i → z.fields i=s.fields i) ∧
      z.fieldOps=s.fieldOps+(if row < w then 1 else 0) ∧
      z.fieldSpace ≤ max s.fieldSpace (dst+w) := by
  let s := run code input time
  let start := nextNat s 80 0
  have startInst : code[entry]?=some (.natConst 80 0) := by
    simpa [emitCode] using fetch 0 (by decide)
  have test : code[entry+1]?=some (.branchNatLt 80 81 (entry+2) ret) := fetch 1 (by decide)
  have entered : step code s=start := by
    simp [step,show s.pc=entry from pc,show s.status=.running from live,startInst,start]
  have same (i : ℕ) (h80 : i ≠ 80) (b : i ≠ 85) (c : i ≠ 86) :
      start.naturals i=s.naturals i := Function.update_of_ne h80 _ _
  have first : EmitCursor s start w src dst row one entry 0 :=
    ⟨by simp [start,nextNat,show s.pc=entry from pc],live,by simp [start,nextNat],
      registers_keep regs same,same,fun _ h => (Nat.not_lt_zero _ h).elim,
      fun _ _ => rfl,by simp [start,nextNat],by simp [start,nextNat]⟩
  let last :=  exec code (8*w) start
  have checked : EmitCursor s last w src dst row one entry w :=
    cursor_iterate code s start entry ret w src dst row one fetch first apart unitpos w le_rfl
  have leave : step code last={last with pc:=ret} := by
    simp [step,checked.live,checked.pc,test,checked.index,checked.regs.width]
  have sameRun : run code input (time+(8*w+2))={last with pc:=ret} := by
    rw [exec_run,show 8*w+2=1+(8*w+1) by omega,exec_append,exec_append]
    change step code (exec code (8*w) (step code s))=_
    rw [entered]
    exact leave
  dsimp only
  rw [sameRun]
  exact ⟨rfl,checked.live,checked.nats,checked.done,checked.memory,checked.cost,checked.room⟩

/-- With the reduced Frobenius power already in the source bank, the same
execution writes the corresponding Berlekamp matrix row. -/
theorem emit_matrix_row {F : Type*} [Field F] [Fintype F] (code : Program) (input : Input F)
    (time entry ret src dst one : ℕ) (f a : F[X]) (hf : f.Monic)
    (ha : AdjoinRoot.mk f a=(AdjoinRoot.root f)^Fintype.card F) (row : Fin f.natDegree)
    (fetch : ∀ i < 11, code[entry+i]?=(emitCode entry ret)[i]?)
    (pc : (run code input time).pc=entry) (live : (run code input time).status=.running)
    (regs : EmitRegisters (run code input time) f.natDegree src dst row.val one)
    (apart : src+f.natDegree ≤ dst) (unitpos : one < dst)
    (srcData : ∀ j < f.natDegree, (run code input time).fields (src+j)=(rowPower f a row.val).coeff j)
    (unitValue : (run code input time).fields one=1) :
    let z := run code input (time+(8*f.natDegree+2))
    z.pc=ret ∧ z.status=.running ∧ (∀ j : Fin f.natDegree, z.fields (dst+j.val)=matrixQ f row j) ∧
      z.fieldOps=(run code input time).fieldOps+1 ∧
      z.fieldSpace ≤ max (run code input time).fieldSpace (dst+f.natDegree) := by
  obtain ⟨p,l,_,data,_,cost,room⟩ :=
    emitRow_correct code input time entry ret f.natDegree src dst row.val one fetch pc live regs apart unitpos
  refine ⟨p,l,?_,by simpa only [if_pos row.isLt] using cost,room⟩
  intro j
  rw [data _ j.isLt,srcData _ j.isLt,unitValue,b1_residue_row f a hf ha row j]

end RowEmission
end ANTLocal.Ch20.Berlekamp
end

public section
namespace ANTLocal.Ch20.Berlekamp
open Polynomial

/-- The next Frobenius row is obtained by multiplying the current reduced
power by the reduced Frobenius generator and reducing once. -/
theorem b1_rowPower_succ {F : Type*} [Field F] (f a : F[X])
    (hf : f.Monic) (i : ℕ) :
    rowPower f a (i+1) = (rowPower f a i * (a %ₘ f)) %ₘ f := by
  have same (p : F[X]) : AdjoinRoot.mk f (p %ₘ f) = AdjoinRoot.mk f p := by
    rw [← AdjoinRoot.modByMonicHom_mk hf, AdjoinRoot.mk_leftInverse hf]
  change (a ^ (i+1)) %ₘ f = ((a^i) %ₘ f * (a %ₘ f)) %ₘ f
  rw [pow_succ, ← AdjoinRoot.modByMonicHom_mk hf, ← AdjoinRoot.modByMonicHom_mk hf]
  congr 1
  simp only [map_mul, same]

end ANTLocal.Ch20.Berlekamp
end


@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.GaussianMachine
open ANTLocal.Computation.FieldRAM

theorem rowReductionProgram_length : rowReductionProgram.length = 44 := rfl

set_option maxHeartbeats 1200000 in
/-- The running checkpoint just before the standalone Gaussian halt. It
already contains the output dimensions and the final reduced augmented
matrix. The use of this checkpoint allows a caller to jump instead of
letting the standalone routine take over the machine. -/
theorem rowReduction_beforeHalt {F : Type*} [Field F] (s : State F)
    (A : ℕ → ℕ → F) (n m r : ℕ)
    (hp : s.pc = 0) (live : s.status = .running)
    (r0 : s.naturals 0 = n) (r1 : s.naturals 1 = m) (r2 : s.naturals 2 = r)
    (room : s.fieldSpace ≤ n * (m + r) + 3)
    (stores : ∀ i < n, ∀ j < m + r, s.fields (enc (m + r) i j) = A i j) :
    ∃ fuel, let z := (step rowReductionProgram)^[fuel] s
      z.pc = 43 ∧ z.status = .running ∧ z.naturals 0 = 0 ∧ z.naturals 1 = n * (m + r) ∧
      (∀ i < n, ∀ j < m + r, z.fields (enc (m + r) i j) = reduceColumns n (m + r) m A 0 i j) ∧
      z.fieldOps ≤ s.fieldOps + m * (n + 1 + n * (1 + 2 * (m + r))) ∧
      z.fieldSpace ≤ n * (m + r) + 3 := by
  classical
  let w := m + r
  let a := trace s 7
  have init : AtColumn a n m w 0 7 A s.fieldOps := by
    simp [a, Function.iterate_succ_apply, step, rowReductionProgram, AtColumn, Frame,
      nextNat, hp, live, r0, r1, r2, w, Stores, within, room]
    exact stores
  obtain ⟨k, used, budget, ready⟩ :=
    columns_run (show m ≤ w by dsimp [w]; omega) (Nat.zero_add m) init
  let b := trace a k
  have reduced : AtColumn b n m w m 7 (reduceColumns n w m A 0) (s.fieldOps + used) := by
    simpa only using ready
  obtain ⟨⟨blive, b0, b1, b3, b4, b5, b6, b12, b13⟩, bpc, bops, bmem, bspace⟩ := reduced
  let c := trace b 3
  have facts :
      c.pc = 43 ∧ c.status = .running ∧ c.naturals 0 = 0 ∧ c.naturals 1 = n * w ∧
      c.fields = b.fields ∧ c.fieldOps = b.fieldOps ∧ c.fieldSpace = b.fieldSpace := by
    simp [c, Function.iterate_succ_apply, step, rowReductionProgram, nextNat,
      bpc, blive, b1, b4, b6]
  obtain ⟨cp, cl, c0, c1, cf, co, cs⟩ := facts
  have each (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < w) :
      c.fields (enc w i j) = reduceColumns n w m A 0 i j :=
    (congrFun cf (enc w i j)).trans (bmem i hi j hj)
  have timeline : (step rowReductionProgram)^[3 + k + 7] s = c := by
    change trace s (3 + k + 7) = c
    rw [trace_add, trace_add]
  refine ⟨3 + k + 7, ?_⟩
  dsimp only
  rw [timeline]
  exact ⟨cp, cl, c0, c1, each, (co.trans bops).le.trans (Nat.add_le_add_left budget _),
    cs.le.trans bspace⟩

end ANTLocal.Ch20.Berlekamp.GaussianMachine
end

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.GaussianMachine
open ANTLocal.Computation.FieldRAM ANTLocal.Ch20.FrobeniusTestMachine

/-- Relocate the Gaussian block, changing its final halt to a direct jump. -/
def rowReductionLinkedCode (entry resume : ℕ) : Program :=
  rowReductionProgram.map (comparisonRelocate entry resume)

theorem rowReductionLinkedCode_length (entry resume : ℕ) :
    (rowReductionLinkedCode entry resume).length = 44 := rfl

private def gaussianBias {F : Type*} (mem : ℕ) (s : State F) : State F :=
  {s with fieldSpace := max s.fieldSpace mem}

private theorem gaussian_fold_bias (addresses : List ℕ) (mem bias : ℕ) :
    addresses.foldl (fun high a => max high (a + 1)) (max mem bias) =
      max (addresses.foldl (fun high a => max high (a + 1)) mem) bias := by
  induction addresses generalizing mem with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.foldl_cons]
    rw [max_right_comm mem bias (a + 1), ih]

private theorem gaussian_touch_bias {F : Type*} (s : State F) (addresses : List ℕ) (mem : ℕ) :
    touch (gaussianBias mem s) addresses = gaussianBias mem (touch s addresses) := by
  simp [touch, gaussianBias, gaussian_fold_bias]

private theorem gaussian_nextField_bias {F : Type*} (s : State F) (dst : ℕ) (v : F)
    (addresses : List ℕ) (ops mem : ℕ) :
    nextField (gaussianBias mem s) dst v addresses ops =
      gaussianBias mem (nextField s dst v addresses ops) := by
  unfold nextField
  rw [← gaussian_touch_bias]
  rfl

private theorem gaussian_step_bias {F : Type*} [Field F] (code : Program) (s : State F) (mem : ℕ) :
    step code (gaussianBias mem s) = gaussianBias mem (step code s) := by
  classical
  by_cases live : s.status = .running
  · cases hget : code[s.pc]? with
    | none => simp [step, gaussianBias, live, hget]
    | some instr =>
      cases instr <;> simp [step, live, hget, gaussianBias, nextNat, nextField, touch,
        gaussian_fold_bias, max_right_comm]
      all_goals split_ifs <;> simp_all [gaussianBias, nextField, touch, gaussian_fold_bias, max_right_comm]
  · simp [step, gaussianBias, live]

private theorem gaussian_live_previous {F : Type*} [Field F] (code : Program) (s : State F)
    (hs : (step code s).status = .running) : s.status = .running := by
  by_contra h
  simpa [step, h] using hs

private theorem gaussian_link_prefix {F : Type*} [Field F] (code : Program)
    (entry resume mem fuel : ℕ) (s : State F)
    (fetch : ∀ j < 44, code[entry + j]? = (rowReductionLinkedCode entry resume)[j]?)
    (live : ((step rowReductionProgram)^[fuel] s).status = .running) :
    (step code)^[fuel] (comparisonLinkedState entry resume (gaussianBias mem s)) =
      comparisonLinkedState entry resume (gaussianBias mem ((step rowReductionProgram)^[fuel] s)) := by
  induction fuel with
  | zero => rfl
  | succ k ih =>
    let t := (step rowReductionProgram)^[k] s
    have finish : (step rowReductionProgram t).status = .running := by
      simpa only [Function.iterate_succ_apply'] using live
    have running : t.status = .running := gaussian_live_previous _ _ finish
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih running]
    change step code (comparisonLinkedState entry resume (gaussianBias mem t)) =
      comparisonLinkedState entry resume (gaussianBias mem (step rowReductionProgram t))
    cases get : rowReductionProgram[t.pc]? with
    | none =>
      have impossible : Status.fault = Status.running := by simpa [step, running, get] using finish
      exact False.elim (by cases impossible)
    | some i =>
      have len : rowReductionProgram.length = 44 := rfl
      have inRange : t.pc < 44 := by
        have inList : t.pc < rowReductionProgram.length := by
          by_contra n
          rw [List.getElem?_eq_none (Nat.le_of_not_gt n)] at get
          contradiction
        simpa only [len] using inList
      have actual : code[entry + t.pc]? = some (comparisonRelocate entry resume i) := by
        rw [fetch t.pc inRange, rowReductionLinkedCode, List.getElem?_map, get]
        rfl
      have bias := gaussian_step_bias rowReductionProgram t mem
      have liveBias : (gaussianBias mem t).status = .running := running
      have nextBias : (step rowReductionProgram (gaussianBias mem t)).status = .running := by
        rw [bias]
        exact finish
      have transported := comparisonRelocate_step code rowReductionProgram entry resume
        (gaussianBias mem t) i liveBias get actual nextBias
      rw [bias] at transported
      have resultLive : (gaussianBias mem (step rowReductionProgram t)).status = .running := finish
      simpa only [comparisonLinkedState, liveBias, resultLive, reduceCtorEq, if_false] using transported

private def gaussian_naturalWriteBelow : Instr → Bool
  | .natConst dst _ | .natAdd dst _ _ | .natSub dst _ _
  | .natMul dst _ _ | .natDiv dst _ _ | .natMod dst _ _ | .natLoad dst _ =>
    decide (dst < 18)
  | .natStore _ _ => false
  | _ => true

private theorem gaussian_step_natFrame {F : Type*} [Field F] (s : State F)
    (j : ℕ) (hj : 18 ≤ j) : (step rowReductionProgram s).naturals j = s.naturals j := by
  classical
  by_cases live : s.status = .running
  · cases get : rowReductionProgram[s.pc]? with
    | none => simp [step, live, get]
    | some i =>
      have statics : rowReductionProgram.all gaussian_naturalWriteBelow = true := by decide
      have low := List.all_eq_true.mp statics i (List.mem_of_getElem? get)
      cases i <;> simp [gaussian_naturalWriteBelow, step, live, get, nextNat, nextField, touch] at low ⊢ <;>
        first | rfl | (apply Function.update_of_ne; omega) | (split_ifs <;> rfl)
  · simp [step, live]

private theorem gaussian_trace_natFrame {F : Type*} [Field F] (s : State F)
    (fuel j : ℕ) (hj : 18 ≤ j) :
    ((step rowReductionProgram)^[fuel] s).naturals j = s.naturals j := by
  induction fuel with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', gaussian_step_natFrame _ j hj, ih]

private theorem gaussian_touch_mono (xs : List ℕ) (base : ℕ) :
    base ≤ xs.foldl (fun acc a => max acc (a + 1)) base := by
  induction xs generalizing base with
  | nil => exact le_rfl
  | cons x rest ih =>
    exact (le_max_left base (x + 1)).trans (ih _)

private theorem gaussian_stateTouch_mono {F : Type*} (s : State F) (xs : List ℕ) :
    s.fieldSpace ≤ (touch s xs).fieldSpace :=
  gaussian_touch_mono xs s.fieldSpace

private theorem gaussian_field_mono {F : Type*} (s : State F) (dst : ℕ) (x : F)
    (reads : List ℕ) (charge : ℕ) :
    s.fieldSpace ≤ (nextField s dst x reads charge).fieldSpace :=
  gaussian_touch_mono (dst :: reads) s.fieldSpace

private theorem gaussian_step_space_mono {F : Type*} [Field F] (code : Program) (s : State F) :
    s.fieldSpace ≤ (step code s).fieldSpace := by
  classical
  by_cases live : s.status = .running
  · cases get : code[s.pc]? with
    | none => simp [step, live, get]
    | some i =>
      cases i <;> simp only [step, live, ne_self_iff_false, if_false, get] <;>
        first | exact le_rfl | exact gaussian_field_mono .. |
          exact gaussian_stateTouch_mono .. | exact le_max_left _ _ |
          (split_ifs <;> first | exact le_rfl | exact gaussian_field_mono ..)
  · simp [step, live]

/-- Field workspace is a high-water mark along a machine run. -/
theorem fieldSpace_run_mono {F : Type*} [Field F] (code : Program) (input : Input F)
    (time fuel : ℕ) : (run code input time).fieldSpace ≤ (run code input (time + fuel)).fieldSpace := by
  induction fuel with
  | zero => exact le_rfl
  | succ fuel ih =>
    exact ih.trans (gaussian_step_space_mono code (run code input (time + fuel)))

private theorem gaussian_nextField_preserves {F : Type*} (s : State F) (dst : ℕ) (x : F)
    (reads : List ℕ) (charge bound j : ℕ)
    (space : (nextField s dst x reads charge).fieldSpace ≤ bound) (index : bound ≤ j) :
    (nextField s dst x reads charge).fields j = s.fields j := by
  have atLeast : dst + 1 ≤ (nextField s dst x reads charge).fieldSpace :=
    (le_max_right s.fieldSpace (dst + 1)).trans (gaussian_touch_mono reads _)
  have ne : j ≠ dst := by omega
  exact Function.update_of_ne ne _ _

private theorem gaussian_step_fieldFrame {F : Type*} [Field F] (code : Program) (s : State F)
    (bound j : ℕ) (space : (step code s).fieldSpace ≤ bound) (hj : bound ≤ j) :
    (step code s).fields j = s.fields j := by
  classical
  by_cases live : s.status = .running
  · cases get : code[s.pc]? with
    | none => simp [step, live, get]
    | some i =>
      cases i <;> simp only [step, live, ne_self_iff_false, if_false, get] at space ⊢ <;>
        first | rfl | exact gaussian_nextField_preserves _ _ _ _ _ _ _ space hj |
          (split_ifs at space ⊢ <;>
            first | rfl | exact gaussian_nextField_preserves _ _ _ _ _ _ _ space hj)
  · simp [step, live]

private theorem gaussian_trace_fieldFrame {F : Type*} [Field F] (code : Program) (s : State F)
    (fuel bound j : ℕ) (space : ((step code)^[fuel] s).fieldSpace ≤ bound) (hj : bound ≤ j) :
    ((step code)^[fuel] s).fields j = s.fields j := by
  induction fuel with
  | zero => rfl
  | succ k ih =>
    let t := (step code)^[k] s
    rw [Function.iterate_succ_apply'] at space ⊢
    exact (gaussian_step_fieldFrame code t bound j space hj).trans
      (ih ((gaussian_step_space_mono code t).trans space))

end ANTLocal.Ch20.Berlekamp.GaussianMachine
end


@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.GaussianMachine
open ANTLocal.Computation.FieldRAM ANTLocal.Ch20.FrobeniusTestMachine
  ANTLocal.Ch20.Berlekamp.GaussianElimination

attribute [local irreducible] ANTLocal.Computation.FieldRAM.run

private theorem gaussian_run_add {F : Type*} [Field F] (code : Program) (input : Input F)
    (time fuel : ℕ) : run code input (time + fuel) = (step code)^[fuel] (run code input time) := by
  induction fuel with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ, run, ih]
    exact (Function.iterate_succ_apply' ..).symm

set_option maxHeartbeats 1500000 in
/-- Execute Gaussian elimination inside a larger program. The caller keeps
the accumulated field counters and all registers outside the Gaussian
workspace, and execution is ready at the supplied continuation. -/
theorem rowReductionLinked_executes {F : Type*} [Field F]
    (code : Program) (input : Input F) (time entry resume n m r : ℕ) (A : ℕ → ℕ → F)
    (fetch : ∀ j < 44, code[entry + j]? = (rowReductionLinkedCode entry resume)[j]?) :
    let w := m + r
    let s := run code input time
    s.pc = entry → s.status = .running → s.naturals 0 = n → s.naturals 1 = m →
    s.naturals 2 = r → n * w ≤ s.fieldSpace →
    (∀ i < n, ∀ j < w, s.fields (enc w i j) = A i j) →
      ∃ fuel, let z := run code input (time + fuel)
        z.pc = resume ∧ z.status = .running ∧ z.naturals 0 = 0 ∧ z.naturals 1 = n * w ∧
        (∀ i < n, ∀ j < w, z.fields (enc w i j) = reduceColumns n w m A 0 i j) ∧
        z.fieldOps ≤ s.fieldOps + m * (n + 1 + n * (1 + 2 * w)) ∧
        z.fieldSpace ≤ max s.fieldSpace (n * w + 3) ∧
        (∀ j, 18 ≤ j → z.naturals j = s.naturals j) ∧
        (∀ j, n * w + 3 ≤ j → z.fields j = s.fields j) := by
  intro w s pc live r0 r1 r2 room stores
  let shadow := {s with pc := 0, fieldSpace := n * w}
  obtain ⟨fuel, stopped⟩ := rowReduction_beforeHalt shadow A n m r rfl live r0 r1 r2
    (Nat.le_add_right _ _) stores
  dsimp only at stopped
  obtain ⟨checkpoint, alive, zero, width, matrix, used, bounded⟩ := stopped
  let v := (step rowReductionProgram)^[fuel] shadow
  have same : comparisonLinkedState entry resume (gaussianBias s.fieldSpace shadow) = s := by
    simp [shadow, comparisonLinkedState, gaussianBias, live, max_eq_right room]
    rw [← pc, ← live]
  have traceEq : (step code)^[fuel] s =
      comparisonLinkedState entry resume (gaussianBias s.fieldSpace v) := by
    calc
      _ = (step code)^[fuel] (comparisonLinkedState entry resume (gaussianBias s.fieldSpace shadow)) :=
        congrArg _ same.symm
      _ = _ := gaussian_link_prefix code entry resume s.fieldSpace fuel shadow fetch alive
  let linked := comparisonLinkedState entry resume (gaussianBias s.fieldSpace v)
  have actualHalt : code[entry + 43]? = some (.jump resume) := by
    rw [fetch 43 (by decide)]
    rfl
  have obs : step code linked = {gaussianBias s.fieldSpace v with pc := resume} := by
    have vpc : v.pc = 43 := checkpoint
    have vlive : v.status = .running := alive
    simp [linked, step, comparisonLinkedState, gaussianBias, vlive, vpc, actualHalt]
  let t := run code input (time + (fuel + 1))
  have physical : t = {gaussianBias s.fieldSpace v with pc := resume} := by
    calc
      t = (step code)^[fuel + 1] s := gaussian_run_add code input time (fuel + 1)
      _ = step code linked := by rw [Function.iterate_succ_apply', traceEq]
      _ = _ := obs
  have tp : t.pc = resume := by rw [physical]
  have ts : t.status = .running := by rw [physical]; exact alive
  have tn : t.naturals = v.naturals := by rw [physical]; rfl
  have tf : t.fields = v.fields := by rw [physical]; rfl
  have tc : t.fieldOps = v.fieldOps := by rw [physical]; rfl
  have tm : t.fieldSpace = max v.fieldSpace s.fieldSpace := by rw [physical]; rfl
  refine ⟨fuel + 1, tp, ts, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tn]; exact zero
  · rw [tn]; exact width
  · intro i hi j hj
    rw [tf]
    exact matrix i hi j hj
  · rw [tc]
    exact used
  · rw [tm, max_comm]
    exact max_le_max le_rfl bounded
  · intro j hj
    rw [tn]
    exact gaussian_trace_natFrame shadow fuel j hj
  · intro j hj
    rw [tf]
    exact gaussian_trace_fieldFrame rowReductionProgram shadow fuel (n * w + 3) j bounded hj

set_option maxHeartbeats 1100000 in
/-- From the actual live square augmented matrix, run the Gaussian block
and identify the nonzero right rows with the left kernel of the original
matrix, retaining the caller's field and natural-register frames. -/
theorem rowReductionLinked_square_basis {F : Type*} [Field F] {d : ℕ}
    (code : Program) (input : Input F) (time entry resume : ℕ)
    (Q : Matrix (Fin d) (Fin d) F) (hd : 0 < d)
    (fetch : ∀ j < 44, code[entry + j]? = (rowReductionLinkedCode entry resume)[j]?) :
    let s := run code input time
    s.pc = entry → s.status = .running → s.naturals 0 = d → s.naturals 1 = d →
    s.naturals 2 = d → d * (d + d) ≤ s.fieldSpace →
    (∀ i < d, ∀ j < d + d,
      s.fields (enc (d + d) i j) = augment Q (coordinateRows F d) i j) →
      ∃ fuel, let z := run code input (time + fuel)
        z.pc = resume ∧ z.status = .running ∧
        LinearIndepOn F id (survivingRightRows d d (readOutput z)) ∧
        Submodule.span F (survivingRightRows d d (readOutput z)) = LinearMap.ker Q.vecMulLinear ∧
        z.fieldOps ≤ s.fieldOps + 7 * d ^ 3 ∧
        z.fieldSpace ≤ max s.fieldSpace (d * (d + d) + 3) ∧
        (∀ j, 18 ≤ j → z.naturals j = s.naturals j) ∧
        (∀ j, d * (d + d) + 3 ≤ j → z.fields j = s.fields j) ∧
        z.naturals 0 = 0 ∧ z.naturals 1 = d * (d + d) ∧
        (∀ i < d, ∀ j < d + d, z.fields (enc (d + d) i j) =
          reduceColumns d (d + d) d (augment Q (coordinateRows F d)) 0 i j) := by
  classical
  intro s pc live r0 r1 r2 room stores
  let A := augment Q (coordinateRows F d)
  let B := reduceColumns d (d + d) d A 0
  obtain ⟨fuel, pc', live', h0, h1, hb, cost, space, naturals, fields⟩ :=
    rowReductionLinked_executes code input time entry resume d d d A fetch pc live r0 r1 r2 room stores
  let z := run code input (time + fuel)
  have output : readOutput z = ⟨[], flattenRows d (d + d) B⟩ := by
    unfold readOutput
    change z.naturals 0 = 0 at h0
    change z.naturals 1 = d * (d + d) at h1
    rw [h0, h1]
    simp only [List.ofFn_zero, Output.mk.injEq, true_and]
    unfold flattenRows
    congr 1
    funext i
    have dw : 0 < d + d := by omega
    have row := (Nat.div_lt_iff_lt_mul dw).mpr i.isLt
    have col := Nat.mod_lt i.val dw
    have repr : enc (d + d) (i.val / (d + d)) (i.val % (d + d)) = i.val := by
      unfold enc
      rw [Nat.mul_comm]
      exact Nat.div_add_mod _ _
    have here := hb _ row _ col
    rw [repr] at here
    exact here
  have two : d ≤ d * d := by
    simpa only [mul_one] using Nat.mul_le_mul_left d (show 1 ≤ d by omega)
  have three : d * d ≤ d * d * d := by
    simpa only [mul_one] using Nat.mul_le_mul_left (d * d) (show 1 ≤ d by omega)
  have total : d * (d + 1 + d * (1 + 2 * (d + d))) ≤ 7 * d ^ 3 := by
    nlinarith only [two, three]
  have basis := gaussianRowKernel_basis Q
  refine ⟨fuel, pc', live', ?_, ?_, cost.trans (Nat.add_le_add_left total _),
    space, naturals, fields, h0, h1, hb⟩
  · rw [output, right_rows_exact Q]
    exact basis.1
  · rw [output, right_rows_exact Q]
    exact basis.2

end ANTLocal.Ch20.Berlekamp.GaussianMachine
end


@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.GaussianElimination

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private def distinctNonzeroRows (xs : List V) : Prop :=
  ∀ i j : ℕ, ∀ hi : i < xs.length, ∀ hj : j < xs.length,
    xs[i] ≠ 0 → xs[i] = xs[j] → i = j

private theorem eliminateColumn_distinct [DecidableEq F] (xs : List V) (L : V →ₗ[F] F)
    (independent : LinearIndepOn F id (liveCandidates xs))
    (noDuplicates : distinctNonzeroRows xs) :
    distinctNonzeroRows (eliminateColumn xs L) := by
  classical
  unfold eliminateColumn
  split
  next => exact noDuplicates
  next p h =>
    have hp : L p ≠ 0 := by
      simpa using List.find?_some (p := fun q : V => decide (L q ≠ 0)) h
    have hp0 : p ≠ 0 := fun e => hp (by simp [e])
    have hpS : p ∈ liveCandidates xs := ⟨List.mem_of_find?_eq_some h, hp0⟩
    let T := liveCandidates xs \ {p}
    have absent : p ∉ Submodule.span F T := by
      simpa [T] using independent.notMem_span hpS
    have noKernel : Disjoint (Submodule.span F T) (LinearMap.ker (clearPivot L p)) := by
      rw [Submodule.disjoint_def]
      intro x hx hx0
      change clearPivot L p x = 0 at hx0
      rw [clearPivot_apply, sub_eq_zero] at hx0
      by_cases scale : L x / L p = 0
      · simpa [scale] using hx0
      · exact False.elim (absent (((Submodule.span F T).smul_mem_iff scale).mp (hx0 ▸ hx)))
    intro i j hi hj nonzero same
    have hi' : i < xs.length := by simpa only [List.length_map] using hi
    have hj' : j < xs.length := by simpa only [List.length_map] using hj
    simp only [List.getElem_map] at nonzero same
    have inT (a : V) (mem : a ∈ xs) (ha : clearPivot L p a ≠ 0) : a ∈ T := by
      refine ⟨⟨mem, ?_⟩, ?_⟩
      · intro e
        exact ha (by rw [e, map_zero])
      · intro e
        have eq : a = p := e
        exact ha (by rw [eq, clearPivot_apply]; simp [hp])
    have first : xs[i] ∈ T := inT xs[i] (List.getElem_mem hi') nonzero
    have second : xs[j] ∈ T := inT xs[j] (List.getElem_mem hj') (by rw [← same]; exact nonzero)
    have inSpan : xs[i] - xs[j] ∈ Submodule.span F T :=
      sub_mem (Submodule.subset_span first) (Submodule.subset_span second)
    have inKernel : xs[i] - xs[j] ∈ LinearMap.ker (clearPivot L p) := by
      rw [LinearMap.mem_ker, map_sub, same, sub_self]
    have diff : xs[i] - xs[j] = 0 := (Submodule.disjoint_def.mp noKernel) _ inSpan inKernel
    exact noDuplicates i j hi' hj' first.1.2 (sub_eq_zero.mp diff)

private theorem eliminateColumns_distinct [DecidableEq F] (xs : List V) (ls : List (V →ₗ[F] F))
    (independent : LinearIndepOn F id (liveCandidates xs))
    (noDuplicates : distinctNonzeroRows xs) :
    distinctNonzeroRows (eliminateColumns xs ls) := by
  induction ls generalizing xs with
  | nil => exact noDuplicates
  | cons L ls ih =>
    exact ih _ (eliminateColumn_independent xs L independent)
      (eliminateColumn_distinct xs L independent noDuplicates)

/-- A nonzero Gaussian right row occurs at exactly one physical row index. -/
theorem gaussianNonzeroRows_distinct [DecidableEq F] {n m : ℕ}
    (Q : Matrix (Fin n) (Fin m) F) :
    let xs := eliminateColumns (coordinateRows F n) (columnEquations Q)
    ∀ i j : ℕ, ∀ hi : i < xs.length, ∀ hj : j < xs.length,
      xs[i] ≠ 0 → xs[i] = xs[j] → i = j := by
  apply eliminateColumns_distinct
  · have hi := (Pi.basisFun F (Fin n)).linearIndependent.linearIndepOn_id
    rw [← coordinateRows_set] at hi
    exact hi.mono (fun _ h => h.1)
  · intro i j hi hj _ same
    have hi' : i < n := by simpa [coordinateRows] using hi
    have hj' : j < n := by simpa [coordinateRows] using hj
    have repr : Pi.basisFun F (Fin n) ⟨i, hi'⟩ = Pi.basisFun F (Fin n) ⟨j, hj'⟩ := by
      simpa [coordinateRows, List.getElem_ofFn, Pi.basisFun_apply] using same
    exact congrArg Fin.val ((Pi.basisFun F (Fin n)).injective repr)

end ANTLocal.Ch20.Berlekamp.GaussianElimination
end

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.GaussianMachine
open ANTLocal.Ch20.Berlekamp.GaussianElimination

/-- Distinct surviving nonzero right rows in the exact reduced square array.
The physical output can therefore emit every nonzero row without a duplicate
filter or any additional field equality search. -/
theorem reducedNonzeroRightRows_distinct {F : Type*} [Field F] {d : ℕ}
    (Q : Matrix (Fin d) (Fin d) F) (i j : Fin d) :
    let B := reduceColumns d (d + d) d (augment Q (coordinateRows F d)) 0
    let row (u : Fin d) : Fin d → F := fun k => B u.val (d + k.val)
    row i ≠ 0 → row i = row j → i = j := by
  classical
  intro B row nz eq
  let xs := eliminateColumns (coordinateRows F d) (columnEquations Q)
  have length : xs.length = d := by simp [xs, reduce_length, coordinateRows]
  have hi : i.val < xs.length := by rw [length]; exact i.isLt
  have hj : j.val < xs.length := by rw [length]; exact j.isLt
  have math (u : Fin d) (hu : u.val < xs.length) : row u = xs[u.val] := by
    funext k
    change (reduceColumns d (d + d) d (augment Q (coordinateRows F d)) 0) u.val (d + k.val) =
      xs[u.val] k
    rw [reduce_matched Q, augment_get Q hu]
    simp [columnMap, show ¬d + k.val < d by omega, Nat.add_sub_cancel_left, k.isLt]
  rw [math i hi] at nz
  rw [math i hi, math j hj] at eq
  exact Fin.ext (gaussianNonzeroRows_distinct Q i.val j.val hi hj nz eq)

end ANTLocal.Ch20.Berlekamp.GaussianMachine
end


@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.GaussianMachine
open ANTLocal.Computation.FieldRAM ANTLocal.Ch20.Berlekamp.GaussianElimination

/-- Entrywise equality between the source augmented matrix and the adjacent
coefficient and identity blocks prepared by the caller. -/
theorem augment_coordinateRows_entry {F : Type*} [Field F] {n m : ℕ}
    (Q : Matrix (Fin n) (Fin m) F) (i j : ℕ) (hi : i < n) (hj : j < m + n) :
    augment Q (coordinateRows F n) i j =
      if h : j < m then Q ⟨i, hi⟩ ⟨j, h⟩ else if j = m + i then 1 else 0 := by
  classical
  have ix : i < (coordinateRows F n).length := by simpa [coordinateRows] using hi
  simp only [augment, dif_pos ix]
  have input : (coordinateRows F n)[i] = Pi.single (⟨i, hi⟩ : Fin n) (1 : F) := by
    simp [coordinateRows]
  rw [input]
  by_cases left : j < m
  · simp [columnMap, left]
  · have right : j - m < n := by omega
    have eq : j - m = i ↔ j = m + i := by omega
    have eq' : i = j - m ↔ j = m + i := by omega
    simp [columnMap, left, right, Pi.single_apply, Fin.ext_iff, eq, eq']

/-- Read the right-row coordinates directly from the returned live state.
The abstract basis set used by the source theorem is precisely the values of
these physical nonzero rows. -/
theorem survivingRightRows_eq_liveFields {F : Type*} [Zero F] (s : State F) (n m : ℕ)
    (width : s.naturals 1 = n * (m + n)) :
    survivingRightRows n m (readOutput s) =
      {v | v ≠ 0 ∧ ∃ i : Fin n, (fun j : Fin n => s.fields (enc (m + n) i (m + j.val))) = v} := by
  have look (i j : Fin n) :
      (readOutput s).fields[enc (m + n) i (m + j.val)]? =
        some (s.fields (enc (m + n) i (m + j.val))) := by
    unfold readOutput
    simp only [width]
    have inside : enc (m + n) i (m + j.val) < n * (m + n) :=
      addr_lt i.isLt (by omega)
    rw [List.getElem?_ofFn, dif_pos inside]
    rfl
  ext v
  simp only [survivingRightRows, Set.mem_setOf_eq, look, Option.some.injEq]
  constructor
  · rintro ⟨nz, i, eq⟩
    exact ⟨nz, i, funext eq⟩
  · rintro ⟨nz, i, eq⟩
    exact ⟨nz, i, fun j => congrFun eq j⟩

/-- At the same physical Gaussian exit, selected nonzero rows have unique
indices. This uses their exact reduced contents, with no equality scans. -/
theorem liveNonzeroRightRows_distinct {F : Type*} [Field F] {d : ℕ}
    (Q : Matrix (Fin d) (Fin d) F) (s : State F)
    (fields : ∀ i < d, ∀ j < d + d, s.fields (enc (d + d) i j) =
      reduceColumns d (d + d) d (augment Q (coordinateRows F d)) 0 i j)
    (i j : Fin d) :
    let row (u : Fin d) : Fin d → F := fun k => s.fields (enc (d + d) u.val (d + k.val))
    row i ≠ 0 → row i = row j → i = j := by
  intro row nz eq
  let B := reduceColumns d (d + d) d (augment Q (coordinateRows F d)) 0
  have formula (u : Fin d) : row u = fun k : Fin d => B u.val (d + k.val) :=
    funext fun k => fields u.val u.isLt (d + k.val) (by omega)
  rw [formula i] at nz
  rw [formula i, formula j] at eq
  exact reducedNonzeroRightRows_distinct Q i j nz eq

end ANTLocal.Ch20.Berlekamp.GaussianMachine
end

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.B1Machine
open Polynomial ANTLocal.Computation FieldRAM FrobeniusMachine

theorem fetchPart (a b c : Program) (j : ℕ) (hj : j < b.length) :
    (a ++ b ++ c)[a.length+j]? = b[j]? := by
  rw [List.append_assoc, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, List.getElem?_append_left hj]

theorem evolve {F : Type*} [Ring F] (code : Program) (input : Input F) (t : ℕ) :
    run code input (t+1) = step code (run code input t) := rfl

attribute [local irreducible] run

def mulSetup : Program :=
  [.natConst 13 0, .natAdd 8 17 13, .natAdd 0 17 13, .natConst 4 0,
   .natAdd 9 18 13, .natAdd 10 21 13, .natAdd 11 93 13, .natAdd 5 20 13]

def mulRecycle : Program :=
  [.natConst 13 0, .natAdd 9 18 13, .natAdd 10 93 13,
   .natAdd 11 19 13, .natAdd 12 93 13]

def rowMultiplyCode (e : ℕ) : Program :=
  mulSetup ++ modularProductCode (e+8) ++ mulRecycle ++ moveBanksCode (e+56)

theorem rowMultiplyCode_length (e : ℕ) : (rowMultiplyCode e).length = 68 := by
  simp [rowMultiplyCode, mulSetup, modularProductCode, schoolbookMulCode, schoolbookRowCode,
    mulReductionRegisters, monicReductionCode, mulRecycle, moveBanksCode]

def productFuel (d : ℕ) := d*(12+7*d)+1+5+3+d*(11+7*d)+1

abbrev rowMultiplyFuel (d : ℕ) : ℕ := 8+productFuel d+5+(2+10*d+1)

structure RowControls {F : Type*} (s : State F) (d : ℕ) : Prop where
  width : s.naturals 17=d
  accumulator : s.naturals 18=3*d+1
  work : s.naturals 19=5*d+1
  scratch : s.naturals 20=9*d+1
  generator : s.naturals 21=d+1
  product : s.naturals 93=6*d+1

theorem RowControls.keep {F : Type*} {s z : State F} {d : ℕ}
    (h : RowControls s d) (frame : PreservesHigh s z) : RowControls z d :=
  ⟨(frame 17 (by decide)).trans h.width, (frame 18 (by decide)).trans h.accumulator,
   (frame 19 (by decide)).trans h.work, (frame 20 (by decide)).trans h.scratch,
   (frame 21 (by decide)).trans h.generator, (frame 93 (by decide)).trans h.product⟩

private theorem mulProduct_len (e : ℕ) : (modularProductCode e).length = 43 := by
  simp [modularProductCode, schoolbookMulCode, schoolbookRowCode,
    mulReductionRegisters, monicReductionCode]

private theorem get_mul (code : Program) (e : ℕ)
    (fetch : ∀ j<68, code[e+j]?=(rowMultiplyCode e)[j]?) :
    ∀ j<43, code[(e+8)+j]?=(modularProductCode (e+8))[j]? := by
  intro j hj
  rw [Nat.add_assoc, fetch _ (by omega)]
  change (mulSetup ++ modularProductCode (e+8) ++
      (mulRecycle ++ moveBanksCode (e+56)))[8+j]? = _
  exact fetchPart mulSetup _ _ j (by simpa [mulProduct_len] using hj)

private theorem get_recycle (code : Program) (e : ℕ)
    (fetch : ∀ j<68, code[e+j]?=(rowMultiplyCode e)[j]?) :
    ∀ j<5, code[(e+51)+j]?=mulRecycle[j]? := by
  intro j hj
  rw [Nat.add_assoc, fetch _ (by omega), rowMultiplyCode]
  change ((mulSetup ++ modularProductCode (e+8)) ++ mulRecycle ++
      moveBanksCode (e+56))[51+j]? = _
  have h : (mulSetup ++ modularProductCode (e+8)).length=51 := by
    simp [mulSetup,mulProduct_len]
  rw [← h]
  exact fetchPart _ _ _ j hj

private theorem get_move (code : Program) (e : ℕ)
    (fetch : ∀ j<68, code[e+j]?=(rowMultiplyCode e)[j]?) :
    ∀ j<12, code[(e+56)+j]?=(moveBanksCode (e+56))[j]? := by
  intro j hj
  rw [Nat.add_assoc, fetch _ (by omega), rowMultiplyCode]
  have h : (mulSetup ++ modularProductCode (e+8) ++ mulRecycle).length=56 := by
    simp [mulSetup,mulProduct_len,mulRecycle]
  rw [List.getElem?_append_right (by rw [h]; omega),h,Nat.add_sub_cancel_left]

set_option maxHeartbeats 1500000 in
private theorem setup_works {F : Type*} [Ring F] (code : Program) (input : Input F)
    (t e d : ℕ) (fetch : ∀ j<68,code[e+j]?=(rowMultiplyCode e)[j]?)
    (pc : (run code input t).pc=e) (live : (run code input t).status=.running)
    (r : RowControls (run code input t) d) :
    let s := run code input t
    let z := run code input (t+8)
    z.pc=e+8 ∧ z.status=.running ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace ∧
      z.fields=s.fields ∧ PreservesHigh s z ∧
      z.naturals 8=d ∧ z.naturals 0=d ∧ z.naturals 4=0 ∧
      z.naturals 9=3*d+1 ∧ z.naturals 10=d+1 ∧
      z.naturals 11=6*d+1 ∧ z.naturals 5=9*d+1 := by
  have g (i : ℕ) (hi : i<8) : code[e+i]?=mulSetup[i]? := by
    rw [fetch i (by omega),rowMultiplyCode]
    simp only [List.append_assoc]
    exact List.getElem?_append_left hi
  have s0 : code[e]?=some (.natConst 13 0) := (g 0 (by decide)).trans (by rfl)
  have s1 : code[e+1]?=some (.natAdd 8 17 13) := g 1 (by decide)
  have s2 : code[e+2]?=some (.natAdd 0 17 13) := g 2 (by decide)
  have s3 : code[e+3]?=some (.natConst 4 0) := g 3 (by decide)
  have s4 : code[e+4]?=some (.natAdd 9 18 13) := g 4 (by decide)
  have s5 : code[e+5]?=some (.natAdd 10 21 13) := g 5 (by decide)
  have s6 : code[e+6]?=some (.natAdd 11 93 13) := g 6 (by decide)
  have s7 : code[e+7]?=some (.natAdd 5 20 13) := g 7 (by decide)
  have clock : t+8=t+1+1+1+1+1+1+1+1 := by omega
  simp only [clock,evolve,step,pc,live,s0,s1,s2,s3,s4,s5,s6,s7,nextNat,Nat.reduceAdd,
    ← Nat.add_assoc, ne_eq,not_true_eq_false,ite_false, Function.update_self,
    Function.update_of_ne (by decide : 17 ≠ 13), Function.update_of_ne (by decide : 17 ≠ 8),
    r.width]
  simp [r.accumulator, r.generator, r.product, r.scratch, PreservesHigh]
  intro j hj
  repeat rw [Function.update_of_ne (by omega)]

set_option maxHeartbeats 1500000 in
private theorem recycle_works {F : Type*} [Ring F] (code : Program) (input : Input F)
    (t e d : ℕ) (fetch : ∀ j<68,code[e+j]?=(rowMultiplyCode e)[j]?)
    (pc : (run code input t).pc=e+51) (live : (run code input t).status=.running)
    (r8 : (run code input t).naturals 8=d) (r : RowControls (run code input t) d) :
    let s := run code input t
    let z := run code input (t+5)
    z.pc=e+56 ∧ z.status=.running ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace ∧
      z.fields=s.fields ∧ PreservesHigh s z ∧ z.naturals 8=d ∧
      z.naturals 9=3*d+1 ∧ z.naturals 10=6*d+1 ∧
      z.naturals 11=5*d+1 ∧ z.naturals 12=6*d+1 := by
  have g := get_recycle code e fetch
  have s0 : code[e+51]?=some (.natConst 13 0) := (g 0 (by decide)).trans (by rfl)
  have s1 : code[e+52]?=some (.natAdd 9 18 13) := by
    rw [← show e+51+1=e+52 from by omega]
    exact g 1 (by decide)
  have s2 : code[e+53]?=some (.natAdd 10 93 13) := by
    rw [← show e+51+2=e+53 from by omega]
    exact g 2 (by decide)
  have s3 : code[e+54]?=some (.natAdd 11 19 13) := by
    rw [← show e+51+3=e+54 from by omega]
    exact g 3 (by decide)
  have s4 : code[e+55]?=some (.natAdd 12 93 13) := by
    rw [← show e+51+4=e+55 from by omega]
    exact g 4 (by decide)
  have clock : t+5=t+1+1+1+1+1 := by omega
  simp only [clock,evolve,step,pc,live,s0,s1,s2,s3,s4,nextNat,Nat.reduceAdd,Nat.add_assoc,
    ne_eq,not_true_eq_false,ite_false, Function.update_self]
  simp [r8,r.accumulator,r.work,r.product,PreservesHigh]
  intro j hj
  repeat rw [Function.update_of_ne (by omega)]

set_option maxHeartbeats 2200000 in
/-- One physical row update multiplies the current residue by the Frobenius generator
and recycles the product bank. Coefficients beyond the arithmetic workspace survive. -/
theorem rowMultiply_correct {F : Type*} [Field F]
    (code : Program) (input : Input F) (t e d : ℕ) (f a x : F[X])
    (fetch : ∀ j<68,code[e+j]?=(rowMultiplyCode e)[j]?)
    (pc : (run code input t).pc=e) (live : (run code input t).status=.running)
    (r : RowControls (run code input t) d)
    (mf : f.Monic) (df : f.natDegree=d) (hd : 0<d)
    (ax : a.natDegree<d) (xx : x.natDegree<d)
    (acc : ∀ k<d,(run code input t).fields (3*d+1+k)=x.coeff k)
    (base : ∀ k<d,(run code input t).fields (d+1+k)=a.coeff k)
    (modulus : ∀ k<d,(run code input t).fields k=f.coeff k)
    (zero : ∀ k<2*d,(run code input t).fields (6*d+1+k)=0) :
    let s := run code input t
    let z := run code input (t+rowMultiplyFuel d)
    z.pc=e+68 ∧ z.status=.running ∧ z.fieldOps=s.fieldOps+4*d*d ∧
      z.fieldSpace≤max s.fieldSpace (9*d+3) ∧ PreservesHigh s z ∧
      (∀ k<d,z.fields (3*d+1+k)=((x*a)%ₘ f).coeff k) ∧
      (∀ k<2*d,z.fields (6*d+1+k)=0) ∧
      (∀ j, (j<3*d+1 ∨ 3*d+1+d≤j) → (j<5*d+1 ∨ 6*d+1+2*d≤j) →
        j≠9*d+1 → j≠9*d+2 → z.fields j=s.fields j) := by
  obtain ⟨pc1,l1,o1,s1,f1,n1,r8,r0,r4,r9,r10,r11,r5⟩ :=
    setup_works code input t e d fetch pc live r
  try dsimp only at pc1 l1 o1 s1 f1 n1 r8 r0 r4 r9 r10 r11 r5 ⊢
  generalize tt : t+8=u at *
  have mget := get_mul code e fetch
  obtain ⟨pc2,l2,o2,s2,output,frame,rr8,_,_,_,_,_⟩ :=
    modularProduct_correct code input u (e+8) d (3*d+1) (d+1) (6*d+1) (9*d+1) x a f
      mget pc1 l1 r8 r0 r4 r9 r10 r11 r5 (by omega) (by omega) (by omega)
      (by omega) xx ax mf df (by simpa only [f1] using acc)
      (by simpa only [f1] using base) (by simpa only [f1] using modulus) (by simpa only [f1] using zero)
  have high := modularProduct_preservesHigh code input u (e+8) d (3*d+1) (d+1) (6*d+1) (9*d+1)
    mget pc1 l1 r8 r0 r4 r9 r10 r11 r5 (by omega) (by omega) (by omega) (by omega)
  try dsimp only at pc2 l2 o2 s2 output frame rr8 high
  generalize hv : u+d*(12+7*d)+1+5+3+d*(11+7*d)+1=v at *
  have pc2' : (run code input v).pc=e+51 := by simpa only [Nat.add_assoc,Nat.reduceAdd] using pc2
  obtain ⟨pc3,l3,o3,s3,f3,n3,j8,j9,j10,j11,j12⟩ :=
    recycle_works code input v e d fetch pc2' l2 rr8 ((r.keep n1).keep high)
  try dsimp only at pc3 l3 o3 s3 f3 n3 j8 j9 j10 j11 j12
  generalize hw : v+5=w at *
  obtain ⟨pc4,l4,o4,s4,dst,cl1,cl2,fr4,n4⟩ :=
    moveBanks_correct code input w (e+56) d (3*d+1) (6*d+1) (5*d+1) (6*d+1)
      (get_move code e fetch) pc3 l3 j8 j9 j10 j11 j12 (by omega) (by omega) (Or.inr rfl)
  try dsimp only at pc4 l4 o4 s4 dst cl1 cl2 fr4 n4
  have final : t+rowMultiplyFuel d=w+2+10*d+1 := by
    simp only [rowMultiplyFuel,productFuel]
    omega
  rw [final]
  refine ⟨by simpa only [Nat.add_assoc,Nat.reduceAdd] using pc4,l4,by rw [o4,o3,o2,o1],?_,?_,?_,?_,?_⟩
  · rw [s3] at s4
    rw [s1] at s2
    refine s4.trans (max_le ?_ ?_)
    · simpa only [Nat.add_assoc,Nat.reduceAdd] using s2
    · exact le_max_of_le_right (by omega)
  · intro j hj
    rw [n4 j hj,n3 j hj,high j hj,n1 j hj]
  · intro k hk
    rw [dst k hk,f3]
    exact output k (by omega)
  · intro k hk
    by_cases h : k<d
    · exact cl2 k h
    · rw [fr4 _ (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)),f3,output k hk]
      apply coeff_eq_zero_of_natDegree_lt
      have nz : f ≠ 1 := by intro he; simp [he] at df; omega
      have degree := natDegree_modByMonic_lt (x*a) mf nz
      omega
  · intro j hj hwork hT hT'
    rw [fr4 j hj (by omega) (by omega),f3,frame j hT (by omega) (by omega),f1]

end ANTLocal.Ch20.Berlekamp.B1Machine
end

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.B1Machine
open Polynomial ANTLocal.Computation FieldRAM FrobeniusMachine IPTInput
open GaussianMachine

attribute [local irreducible] run

def matrixBase (d : ℕ) := 2*d*d+9*d+4

def blockEnd (d i : ℕ) := matrixBase d+2*d*i

noncomputable def expectedAugmented {F : Type*} [Field F] {d : ℕ}
    (Q : Matrix (Fin d) (Fin d) F) (i j : ℕ) : F :=
  if hi : i<d then
    if hj : j<d then Q ⟨i,hi⟩ ⟨j,hj⟩ else if j=d+i then 1 else 0
  else 0

def writeDiagonal : Program :=
  [.natAdd 90 83 81, .natAdd 91 90 84, .fieldConst 91 1]

def nextRow (e : ℕ) : Program :=
  [.natAdd 84 84 88, .natAdd 83 83 92, .jump e]

def rowLoopCode (e exit : ℕ) : Program :=
  [.branchNatLt 84 81 (e+1) exit] ++
    RowEmission.emitCode (e+1) (e+12) ++ writeDiagonal ++ rowMultiplyCode (e+15) ++ nextRow e

theorem rowLoopCode_length (e exit : ℕ) : (rowLoopCode e exit).length=86 := by
  simp [rowLoopCode,RowEmission.emitCode_length,writeDiagonal,rowMultiplyCode_length,nextRow]

private structure RowFetch (code : Program) (e exit : ℕ) : Prop where
  gate : code[e]? = some (.branchNatLt 84 81 (e+1) exit)
  emit : ∀ j<11,code[e+1+j]?=(RowEmission.emitCode (e+1) (e+12))[j]?
  diag0 : code[e+12]?= some (.natAdd 90 83 81)
  diag1 : code[e+13]?= some (.natAdd 91 90 84)
  diag2 : code[e+14]?= some (.fieldConst 91 1)
  mul : ∀ j<68,code[e+15+j]?=(rowMultiplyCode (e+15))[j]?
  next0 : code[e+83]?=some (.natAdd 84 84 88)
  next1 : code[e+84]?=some (.natAdd 83 83 92)
  next2 : code[e+85]?=some (.jump e)

private theorem rowFetch (code : Program) (e exit : ℕ)
    (fetch : ∀ j<86,code[e+j]?=(rowLoopCode e exit)[j]?) : RowFetch code e exit := by
  constructor
  · simpa only [Nat.add_zero] using (fetch 0 (by decide)).trans (by rfl)
  · intro j hj
    rw [Nat.add_assoc,fetch _ (by omega)]
    change ([.branchNatLt 84 81 (e+1) exit] ++
        RowEmission.emitCode (e+1) (e+12) ++ (writeDiagonal ++ rowMultiplyCode (e+15) ++ nextRow e))[1+j]? = _
    exact fetchPart _ _ _ _ (by simpa only [RowEmission.emitCode_length] using hj)
  · exact (fetch 12 (by decide)).trans (by rfl)
  · exact (fetch 13 (by decide)).trans (by rfl)
  · exact (fetch 14 (by decide)).trans (by rfl)
  · intro j hj
    rw [Nat.add_assoc,fetch _ (by omega)]
    have hp : ([.branchNatLt 84 81 (e+1) exit] ++ RowEmission.emitCode (e+1) (e+12) ++ writeDiagonal :
        Program).length=15 := by simp [RowEmission.emitCode_length,writeDiagonal]
    rw [← hp]
    exact fetchPart _ _ _ _ (by simpa only [rowMultiplyCode_length] using hj)
  · exact (fetch 83 (by decide)).trans (by rfl)
  · exact (fetch 84 (by decide)).trans (by rfl)
  · exact (fetch 85 (by decide)).trans (by rfl)

structure RowRegs {F : Type*} (s : State F) (d i : ℕ) : Prop where
  width : s.naturals 81=d
  source : s.naturals 82=3*d+1
  dest : s.naturals 83=blockEnd d i
  row : s.naturals 84=i
  unit : s.naturals 87=2*d+1
  one : s.naturals 88=1
  double : s.naturals 92=2*d

private theorem RowRegs.keep {F : Type*} {s z : State F} {d i : ℕ}
    (h : RowRegs s d i) (same : ∀ j, j=81 ∨ j=82 ∨ j=83 ∨ j=84 ∨ j=87 ∨ j=88 ∨ j=92 →
      z.naturals j=s.naturals j) : RowRegs z d i where
  width := (same 81 (by decide)).trans h.width
  source := (same 82 (by decide)).trans h.source
  dest := (same 83 (by decide)).trans h.dest
  row := (same 84 (by decide)).trans h.row
  unit := (same 87 (by decide)).trans h.unit
  one := (same 88 (by decide)).trans h.one
  double := (same 92 (by decide)).trans h.double

private theorem RowRegs.emit {F : Type*} {s : State F} {d i : ℕ}
    (h : RowRegs s d i) : RowEmission.EmitRegisters s d (3*d+1) (blockEnd d i) i (2*d+1) :=
  ⟨h.width,h.source,h.dest,h.row,h.unit,h.one⟩

private theorem gate {F : Type*} [Ring F] (code : Program) (I : Input F)
    (t e exit d i : ℕ) (fetch : RowFetch code e exit)
    (pc : (run code I t).pc=e) (live : (run code I t).status=.running)
    (regs : RowRegs (run code I t) d i) :
    run code I (t+1) = {run code I t with pc := if i<d then e+1 else exit} := by
  simp [evolve,step,pc,live,fetch.gate,regs.width,regs.row]

private theorem diagonal {F : Type*} [Ring F] (code : Program) (I : Input F)
    (t e exit d i : ℕ) (fetch : RowFetch code e exit)
    (pc : (run code I t).pc=e+12) (live : (run code I t).status=.running)
    (regs : RowRegs (run code I t) d i) :
    let s := run code I t
    let z := run code I (t+3)
    z.pc=e+15 ∧ z.status=.running ∧ z.fieldOps=s.fieldOps ∧
      z.fieldSpace=max s.fieldSpace (blockEnd d i+d+i+1) ∧
      (∀ j, j≠90 → j≠91 → z.naturals j=s.naturals j) ∧
      z.fields=Function.update s.fields (blockEnd d i+d+i) 1 := by
  have clock : t+3=t+1+1+1 := by omega
  simp only [clock,evolve,step,pc,live,fetch.diag0,fetch.diag1,fetch.diag2,
    nextNat,nextField,touch,Nat.add_assoc,Nat.reduceAdd,ne_eq,not_true_eq_false,ite_false]
  simp [regs.dest,regs.width,regs.row,Function.update_of_ne,Nat.add_assoc]
  intro j h90 h91
  simp [Function.update_of_ne h90,Function.update_of_ne h91]

private theorem advance {F : Type*} [Ring F] (code : Program) (I : Input F)
    (t e exit d i : ℕ) (fetch : RowFetch code e exit)
    (pc : (run code I t).pc=e+83) (live : (run code I t).status=.running)
    (regs : RowRegs (run code I t) d i) :
    let s := run code I t
    let z := run code I (t+3)
    z.pc=e ∧ z.status=.running ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace ∧ z.fields=s.fields ∧
      RowRegs z d (i+1) ∧ (∀ j, j≠83 → j≠84 → z.naturals j=s.naturals j) := by
  have clock : t+3=t+1+1+1 := by omega
  have address : blockEnd d (i+1) = blockEnd d i + 2*d := by simp [blockEnd,Nat.mul_add,Nat.add_assoc]
  simp only [clock,evolve,step,pc,live,fetch.next0,fetch.next1,fetch.next2,nextNat,
    Nat.add_assoc,Nat.reduceAdd,ne_eq,not_true_eq_false,ite_false]
  simp only [regs.dest, regs.row, regs.one, regs.double, Function.update_of_ne (by decide : (83:ℕ)≠84),
    Function.update_of_ne (by decide : (92:ℕ)≠84), true_and]
  constructor
  · exact ⟨regs.width,regs.source,address.symm,rfl,regs.unit,regs.one,regs.double⟩
  · intro j h83 h84
    simp [Function.update_of_ne h83,Function.update_of_ne h84]

structure RowState {F : Type*} [Field F] [Fintype F] (s : State F) (f a : F[X])
    (e i cost : ℕ) : Prop where
  pc : s.pc=e
  live : s.status=.running
  controls : RowControls s f.natDegree
  regs : RowRegs s f.natDegree i
  ops : s.fieldOps=cost
  space : s.fieldSpace≤blockEnd f.natDegree i
  unit : s.fields (2*f.natDegree+1)=1
  modulus : ∀ j<f.natDegree,s.fields j=f.coeff j
  base : ∀ j<f.natDegree,s.fields (f.natDegree+1+j)=a.coeff j
  acc : ∀ j<f.natDegree,s.fields (3*f.natDegree+1+j)=(rowPower f a i).coeff j
  clear : ∀ j<2*f.natDegree,s.fields (6*f.natDegree+1+j)=0
  stored : ∀ k < i, ∀ j < 2*f.natDegree,
    s.fields (blockEnd f.natDegree k+j)=expectedAugmented (matrixQ f) k j

theorem previous_row {d i k j : ℕ} (hk : k < i) (hj : j<2*d) :
    blockEnd d k+j < blockEnd d i := by
  have smaller : k + 1 ≤ i := by omega
  have h := Nat.mul_le_mul_left (2*d) smaller
  simp only [Nat.mul_add,Nat.mul_one] at h
  unfold blockEnd
  omega

theorem blockEnd_succ (d i : ℕ) : blockEnd d (i+1)=blockEnd d i+2*d := by
  simp [blockEnd,Nat.mul_add,Nat.add_assoc]

def rowLoopFuel (d : ℕ) := 1+(8*d+2)+3+rowMultiplyFuel d+3


private theorem blockEnd_ge (d i : ℕ) : 9*d+4 ≤ blockEnd d i := by
  unfold blockEnd matrixBase
  omega

private theorem rowPower_lt {F : Type*} [Field F] (f a : F[X])
    (mf : f.Monic) (hd : 0<f.natDegree) (i : ℕ) :
    (rowPower f a i).natDegree<f.natDegree := by
  have nz : f≠1 := by intro e; simp [e] at hd
  exact natDegree_modByMonic_lt (a^i) mf nz

set_option maxHeartbeats 2500000 in
theorem stepRow {F : Type*} [Field F] [Fintype F] (code : Program) (I : Input F)
    (t e exit i cost : ℕ) (f a : F[X]) (mf : f.Monic)
    (ha : AdjoinRoot.mk f a=(AdjoinRoot.root f)^Fintype.card F)
    (arem : a %ₘ f = a) (alow : a.natDegree<f.natDegree) (hi : i<f.natDegree)
    (inp : I.fields.length ≤ matrixBase f.natDegree)
    (fetch : ∀ j<86,code[e+j]?=(rowLoopCode e exit)[j]?)
    (h : RowState (run code I t) f a e i cost) :
    RowState (run code I (t+rowLoopFuel f.natDegree)) f a e (i+1)
      (cost+1+4*f.natDegree*f.natDegree) := by
  classical
  let d := f.natDegree
  let row : Fin f.natDegree := ⟨i,hi⟩
  have hd : 0<d := by omega
  change i<d at hi
  have controls : RowControls (run code I t) d := h.controls
  have regs : RowRegs (run code I t) d i := h.regs
  have room : (run code I t).fieldSpace≤blockEnd d i := h.space
  have big := blockEnd_ge d i
  have top := blockEnd_succ d i
  have fc := rowFetch code e exit fetch
  have start := gate code I t e exit d i fc h.pc h.live regs
  rw [if_pos hi] at start
  have pc1 : (run code I (t+1)).pc=e+1 := by rw [start]
  have live1 : (run code I (t+1)).status=.running := by rw [start]; exact h.live
  have regs1 : RowRegs (run code I (t+1)) d i := by
    rw [start]
    exact ⟨regs.width,regs.source,regs.dest,regs.row,regs.unit,regs.one,regs.double⟩
  obtain ⟨pc2,live2,n2,coeff,frame,o2,sp2⟩ :=
    RowEmission.emitRow_correct code I (t+1) (e+1) (e+12) d (3*d+1) (blockEnd d i)
       i (2*d+1) fc.emit pc1 live1 regs1.emit (by omega) (by omega)
  have oldNats : ∀ j, j≠80 → j≠85 → j≠86 →
      (run code I (t+1+(8*d+2))).naturals j=(run code I t).naturals j := by
    intro j h80 h85 h86
    rw [n2 j h80 h85 h86,start]
  have regs2 : RowRegs (run code I (t+1+(8*d+2))) d i :=
    regs.keep (fun j hj => oldNats j (by omega) (by omega) (by omega))
  generalize ht2 : t+1+(8*d+2)=u at *
  obtain ⟨pc3,l3,o3,sp3,n3,f3⟩ := diagonal code I u e exit d i fc pc2 live2 regs2
  have n03 : ∀ j, j≠80 → j≠85 → j≠86 → j≠90 → j≠91 →
      (run code I (u+3)).naturals j=(run code I t).naturals j := by
    intro j h80 h85 h86 h90 h91
    exact (n3 j h90 h91).trans (oldNats j h80 h85 h86)
  have controls3 : RowControls (run code I (u+3)) d := by
    constructor <;> first
      | exact (n03 17 (by decide) (by decide) (by decide) (by decide) (by decide)).trans controls.width
      | exact (n03 18 (by decide) (by decide) (by decide) (by decide) (by decide)).trans controls.accumulator
      | exact (n03 19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans controls.work
      | exact (n03 20 (by decide) (by decide) (by decide) (by decide) (by decide)).trans controls.scratch
      | exact (n03 21 (by decide) (by decide) (by decide) (by decide) (by decide)).trans controls.generator
      | exact (n03 93 (by decide) (by decide) (by decide) (by decide) (by decide)).trans controls.product
  have preserve3 (j : ℕ) (hj : j<blockEnd d i) :
      (run code I (u+3)).fields j=(run code I t).fields j := by
    rw [f3, Function.update_of_ne (by omega : j≠blockEnd d i+d+i), frame j (Or.inl hj),start]
  have rowData (j : ℕ) (hj : j<2*d) :
      (run code I (u+3)).fields (blockEnd d i+j)=expectedAugmented (matrixQ f) i j := by
    change _ = @expectedAugmented F _ d (matrixQ f) i j
    by_cases left : j<d
    · rw [f3,Function.update_of_ne (by omega : blockEnd d i+j≠blockEnd d i+d+i),coeff j left,start,
        h.acc j left,h.unit]
      have eq := b1_residue_row f a mf ha row ⟨j,left⟩
      change matrixQ f ⟨i,hi⟩ ⟨j,left⟩ = _ at eq
      simp only [expectedAugmented, dif_pos hi, dif_pos left]
      exact eq.symm
    · by_cases eqa : j=d+i
      · rw [eqa,f3,show blockEnd d i+(d+i)=blockEnd d i+d+i by omega,Function.update_self]
        simp [expectedAugmented,hi,show ¬ d+i<d by omega]
      · rw [f3,Function.update_of_ne (by omega : blockEnd d i+j≠blockEnd d i+d+i),
          frame _ (Or.inr (by omega)),start]
        have outside : (run code I t).fieldSpace ≤ blockEnd d i+j := room.trans (by omega)
        rw [FrobeniusTestMachine.field_run_preserves_above code I t _ outside]
        have bound : I.fields.length ≤ blockEnd d i+j := by
          have b : matrixBase d ≤ blockEnd d i := Nat.le_add_right ..
          exact inp.trans (b.trans (Nat.le_add_right ..))
        simp [initial,List.getElem?_eq_none_iff.mpr bound,expectedAugmented,hi,left,eqa]
  have acc3 : ∀ j<d,(run code I (u+3)).fields (3*d+1+j)=(rowPower f a i).coeff j := fun j hj =>
    (preserve3 _ (by omega)).trans (h.acc j hj)
  have base3 : ∀ j<d,(run code I (u+3)).fields (d+1+j)=a.coeff j := fun j hj =>
    (preserve3 _ (by omega)).trans (h.base j hj)
  have mod3 : ∀ j<d,(run code I (u+3)).fields j=f.coeff j := fun j hj =>
    (preserve3 _ (by omega)).trans (h.modulus j hj)
  have clear3 : ∀ j<2*d,(run code I (u+3)).fields (6*d+1+j)=0 := fun j hj =>
    (preserve3 _ (by omega)).trans (h.clear j hj)
  have sp3' : (run code I (u+3)).fieldSpace≤blockEnd d (i+1) := by
    rw [sp3]
    apply max_le
    · refine sp2.trans (max_le ?_ (by omega))
      rw [start]
      exact room.trans (by omega)
    · omega
  have regs3 : RowRegs (run code I (u+3)) d i := regs.keep (fun j hj =>
    n03 j (by omega) (by omega) (by omega) (by omega) (by omega))
  generalize ht3 : u+3=v at *
  obtain ⟨pc4,l4,o4,sp4,n4,out4,zero4,f4⟩ := rowMultiply_correct code I v (e+15) d f a
      (rowPower f a i) fc.mul pc3 l3 controls3 mf rfl hd alow (rowPower_lt f a mf hd i)
      acc3 base3 mod3 clear3
  have pc4' : (run code I (v+rowMultiplyFuel d)).pc=e+83 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd] using pc4
  have regs4 : RowRegs (run code I (v+rowMultiplyFuel d)) d i :=
    regs3.keep (fun j hj => n4 j (by omega))
  generalize ht4 : v+rowMultiplyFuel d=w at *
  obtain ⟨p5,l5,o5,sp5,f5,r5,n5⟩ := advance code I w e exit d i fc pc4' l4 regs4
  have clock : t+rowLoopFuel d=w+3 := by
    unfold rowLoopFuel
    omega
  rw [clock]
  refine ⟨p5,l5,?_,r5,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have ctl := controls3.keep n4
    exact ⟨(n5 17 (by decide) (by decide)).trans ctl.width,
      (n5 18 (by decide) (by decide)).trans ctl.accumulator,
      (n5 19 (by decide) (by decide)).trans ctl.work,
      (n5 20 (by decide) (by decide)).trans ctl.scratch,
      (n5 21 (by decide) (by decide)).trans ctl.generator,
      (n5 93 (by decide) (by decide)).trans ctl.product⟩
  · rw [o5,o4,o3,o2,if_pos hi,start,h.ops]
  · rw [sp5]
    have bound : 9*d+3≤blockEnd d (i+1) := (by omega : 9*d+3≤9*d+4) |>.trans (blockEnd_ge d (i+1))
    exact sp4.trans (max_le sp3' bound)
  · rw [f5, f4 _ (Or.inl (by omega)) (Or.inl (by omega)) (by omega) (by omega),
      preserve3 _ (by omega)]
    exact h.unit
  · intro j hj
    rw [f5, f4 j (Or.inl (by omega)) (Or.inl (by omega)) (by omega) (by omega)]
    exact mod3 j hj
  · intro j hj
    rw [f5, f4 _ (Or.inl (by omega)) (Or.inl (by omega)) (by omega) (by omega)]
    exact base3 j hj
  · intro j hj
    rw [f5,out4 j hj,b1_rowPower_succ f a mf i,arem]
  · intro j hj
    rw [f5]
    exact zero4 j hj
  · intro k hk j hj
    have high := blockEnd_ge d k
    change (run code I (w+3)).fields (blockEnd d k+j) = @expectedAugmented F _ d (matrixQ f) k j
    rw [f5,f4 (blockEnd d k+j) (Or.inr (by omega)) (Or.inr (by omega)) (by omega) (by omega)]
    by_cases eq : k=i
    · simpa only [eq] using rowData j hj
    · have smaller : k < i := by omega
      rw [preserve3 (blockEnd d k+j) (previous_row smaller hj)]
      exact h.stored k smaller j hj

theorem rowsComplete {F : Type*} [Field F] [Fintype F] (code : Program) (I : Input F)
    (t e exit cost : ℕ) (f a : F[X]) (mf : f.Monic)
    (ha : AdjoinRoot.mk f a=(AdjoinRoot.root f)^Fintype.card F)
    (arem : a %ₘ f = a) (alow : a.natDegree<f.natDegree)
    (inp : I.fields.length ≤ matrixBase f.natDegree)
    (fetch : ∀ j<86,code[e+j]?=(rowLoopCode e exit)[j]?)
    (h : RowState (run code I t) f a e 0 cost) :
    let d := f.natDegree
    let z := run code I (t+d*rowLoopFuel d+1)
    z.pc=exit ∧ z.status=.running ∧ z.fieldOps=cost+d*(1+4*d*d) ∧
      z.fieldSpace≤blockEnd d d ∧
      RowRegs z d d ∧
      (∀ i<d,∀ j<2*d,z.fields (blockEnd d i+j)=expectedAugmented (matrixQ f) i j) := by
  let d := f.natDegree
  have iter (i : ℕ) (hi : i≤d) :
      RowState (run code I (t+i*rowLoopFuel d)) f a e i (cost+i*(1+4*d*d)) := by
    induction i with
    | zero => simpa only [Nat.zero_mul,Nat.add_zero] using h
    | succ i IH =>
      have s := stepRow code I (t+i*rowLoopFuel d) e exit i (cost+i*(1+4*d*d)) f a mf
        ha arem alow (by omega : i<d) inp fetch (IH (by omega))
      simpa only [Nat.succ_mul,Nat.add_assoc] using s
  have last := iter d le_rfl
  have leave := gate code I (t+d*rowLoopFuel d) e exit d d (rowFetch code e exit fetch)
    last.pc last.live last.regs
  rw [if_neg (Nat.lt_irrefl d)] at leave
  dsimp only
  rw [leave]
  exact ⟨rfl,last.live,last.ops,last.space,
    ⟨last.regs.width,last.regs.source,last.regs.dest,last.regs.row,last.regs.unit,last.regs.one,last.regs.double⟩,
    last.stored⟩

end ANTLocal.Ch20.Berlekamp.B1Machine
end

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.B1Machine
open Polynomial ANTLocal.Computation FieldRAM FrobeniusMachine IPTInput

attribute [local irreducible] run

def copyArgs (src dst len : ℕ) : Program :=
  [.natConst 52 0,.natAdd 49 src 52,.natAdd 50 dst 52,.natAdd 51 len 52]

def initCopy (entry src dst len : ℕ) : Program :=
  copyArgs src dst len ++ copyBankCode (entry+4)

theorem initCopy_length (e src dst len : ℕ) : (initCopy e src dst len).length=12 := by
  simp [initCopy,copyArgs,copyBankCode]

theorem initCopy_correct {F : Type*} [Ring F] (code : Program) (I : Input F)
    (t e src dst len srcAddr destAddr count : ℕ)
    (fetch : ∀ j<12,code[e+j]?=(initCopy e src dst len)[j]?)
    (pc : (run code I t).pc=e) (live : (run code I t).status=.running)
    (hfrom : (run code I t).naturals src=srcAddr)
    (hto : (run code I t).naturals dst=destAddr) (hlen : (run code I t).naturals len=count)
    (hsrc : src≠52) (hdst : dst≠52 ∧ dst≠49)
    (hcount : len≠52 ∧ len≠49 ∧ len≠50)
    (disjoint : srcAddr+count≤destAddr ∨ destAddr+count≤srcAddr) :
    let s := run code I t
    let z := run code I (t+4+2+6*count+1)
    z.pc=e+12 ∧ z.status=.running ∧ z.fieldOps=s.fieldOps ∧
      z.fieldSpace≤max s.fieldSpace (max (srcAddr+count) (destAddr+count)) ∧
      (∀ j, j≠49 → j≠50 → j≠51 → j≠52 → j≠54 → j≠55 → z.naturals j=s.naturals j) ∧
      (∀ j<count,z.fields (destAddr+j)=s.fields (srcAddr+j)) ∧
      (∀ j,j<destAddr ∨ destAddr+count≤j → z.fields j=s.fields j) := by
  obtain ⟨hd0,hd1⟩ := hdst
  obtain ⟨hl0,hl1,hl2⟩ := hcount
  have s0 : code[e]?=some (.natConst 52 0) := (fetch 0 (by decide)).trans (by rfl)
  have s1 : code[e+1]?=some (.natAdd 49 src 52) := (fetch 1 (by decide)).trans (by rfl)
  have s2 : code[e+2]?=some (.natAdd 50 dst 52) := (fetch 2 (by decide)).trans (by rfl)
  have s3 : code[e+3]?=some (.natAdd 51 len 52) := (fetch 3 (by decide)).trans (by rfl)
  have clock : t+4=t+1+1+1+1 := by omega
  have prep :
      let s := run code I t
      let z := run code I (t+4)
      z.pc=e+4 ∧ z.status=.running ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace ∧
        z.fields=s.fields ∧ z.naturals 49=srcAddr ∧ z.naturals 50=destAddr ∧ z.naturals 51=count ∧
        (∀ j, j≠49 → j≠50 → j≠51 → j≠52 → z.naturals j=s.naturals j) := by
    simp [clock,evolve,step,pc,live,s0,s1,s2,s3,nextNat,Nat.add_assoc,Function.update_of_ne,
      hsrc,hd0,hd1,hl0,hl1,hl2,hfrom,hto,hlen]
    intro j h49 h50 h51 h52
    simp [Function.update_of_ne h49,Function.update_of_ne h50,Function.update_of_ne h51,
      Function.update_of_ne h52]
  obtain ⟨p,l,o,sp,fields,rf,rt,rc,high⟩ := prep
  have get : ∀ j<8,code[e+4+j]?=(copyBankCode (e+4))[j]? := by
    intro j hj
    rw [Nat.add_assoc,fetch _ (by omega),initCopy,List.getElem?_append_right (by
      change 4≤4+j; omega)]
    rw [show (copyArgs src dst len).length=4 by rfl,Nat.add_sub_cancel_left]
  obtain ⟨p',l',ops,space,nats,copy,frame⟩ :=
    copyBank_correct (code:=code) (input:=I) get (t+4) srcAddr destAddr count disjoint p l rf rt rc
  refine ⟨by simpa only [Nat.add_assoc,Nat.reduceAdd] using p',l',ops.trans o,?_,?_,?_,?_⟩
  · simpa only [sp] using space
  · intro j h49 h50 h51 h52 h54 h55
    exact (nats j h49 h50 h51 h54 h55).trans (high j h49 h50 h51 h52)
  · intro j hj
    rw [copy j hj,fields]
  · intro j hj
    rw [frame j hj,fields]

def initControls : Program :=
  [.natConst 89 0,.natAdd 81 17 89,.natAdd 82 18 89,.natConst 84 0,
   .natAdd 87 22 89,.natConst 88 1,.natAdd 92 17 17,.natAdd 93 19 17,
   .natMul 94 92 17,.natAdd 83 94 20,.natConst 89 3,.natAdd 83 83 89]

def seedRows : Program := initCopy 173 18 21 17 ++ initCopy 185 22 18 17 ++ initControls

def seedRowsFuel (d : ℕ) := (4+2+6*d+1)+(4+2+6*d+1)+12

theorem seedRows_length : seedRows.length=36 := by
  simp [seedRows,initCopy_length,initControls]

private theorem controls_ready {F : Type*} [Ring F] (code : Program) (I : Input F)
    (t e d q : ℕ)
    (fetch : ∀ j<12,code[e+j]?=initControls[j]?)
    (pc : (run code I t).pc=e) (live : (run code I t).status=.running)
    (r : PowerRegs (run code I t) d q 0) :
    let s := run code I t
    let z := run code I (t+12)
    z.pc=e+12 ∧ z.status=.running ∧ z.fields=s.fields ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace ∧ RowControls z d ∧ RowRegs z d 0 := by
  have s0 : code[e]?=some (.natConst 89 0) := (fetch 0 (by decide)).trans (by rfl)
  have s1 : code[e+1]?=some (.natAdd 81 17 89) := fetch 1 (by decide)
  have s2 : code[e+2]?=some (.natAdd 82 18 89) := fetch 2 (by decide)
  have s3 : code[e+3]?=some (.natConst 84 0) := fetch 3 (by decide)
  have s4 : code[e+4]?=some (.natAdd 87 22 89) := fetch 4 (by decide)
  have s5 : code[e+5]?=some (.natConst 88 1) := fetch 5 (by decide)
  have s6 : code[e+6]?=some (.natAdd 92 17 17) := fetch 6 (by decide)
  have s7 : code[e+7]?=some (.natAdd 93 19 17) := fetch 7 (by decide)
  have s8 : code[e+8]?=some (.natMul 94 92 17) := fetch 8 (by decide)
  have s9 : code[e+9]?=some (.natAdd 83 94 20) := fetch 9 (by decide)
  have s10 : code[e+10]?=some (.natConst 89 3) := fetch 10 (by decide)
  have s11 : code[e+11]?=some (.natAdd 83 83 89) := fetch 11 (by decide)
  have clock : t+12=t+1+1+1+1+1+1+1+1+1+1+1+1 := by omega
  simp [clock,evolve,step,pc,live,s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,nextNat,Nat.add_assoc]
  constructor <;> constructor <;>
    simp [r.width, r.acc, r.work, r.scratch, r.base, r.one,
      Function.update_of_ne, Nat.add_assoc, matrixBase, blockEnd] <;> ring_nf <;> simp

private theorem controls_preserved {F : Type*} {s z : State F} {d q : ℕ}
    (r : PowerRegs s d q 0)
    (keep : ∀ j, j<49 → z.naturals j=s.naturals j) : PowerRegs z d q 0 :=
  ⟨(keep 14 (by decide)).trans r.exp,(keep 15 (by decide)).trans r.mask,(keep 17 (by decide)).trans r.width,
   (keep 18 (by decide)).trans r.acc,(keep 19 (by decide)).trans r.work,(keep 20 (by decide)).trans r.scratch,
   (keep 21 (by decide)).trans r.base,(keep 22 (by decide)).trans r.one,(keep 23 (by decide)).trans r.pick,
   (keep 24 (by decide)).trans r.out⟩

set_option maxHeartbeats 2000000 in
theorem seed_rows {F : Type*} [Field F] [Fintype F]
    (code : Program) (I : Input F) (t q cost : ℕ) (f a : F[X]) (mf : f.Monic)
    (hd : 0<f.natDegree) (pc : (run code I t).pc=173) (live : (run code I t).status=.running)
    (ops : (run code I t).fieldOps=cost) (space : (run code I t).fieldSpace≤9*f.natDegree+3)
    (r : PowerRegs (run code I t) f.natDegree q 0)
    (b : PowerBanks (run code I t) f.natDegree f X a)
    (fetch : ∀ j<36,code[173+j]?=seedRows[j]?) :
    RowState (run code I (t+seedRowsFuel f.natDegree)) f a 209 0 cost := by
  let d := f.natDegree
  change 0<d at hd
  have g1 : ∀ j<12,code[173+j]?=(initCopy 173 18 21 17)[j]? := by
    intro j hj
    rw [fetch j (by omega),seedRows,List.append_assoc,List.getElem?_append_left (by
      simpa only [initCopy_length] using hj)]
  have g2 : ∀ j<12,code[185+j]?=(initCopy 185 22 18 17)[j]? := by
    intro j hj
    rw [show 185+j=173+(12+j) by omega,fetch _ (by omega),seedRows]
    have h : (initCopy 173 18 21 17).length=12 := initCopy_length ..
    rw [← h]
    exact fetchPart _ _ _ j (by simpa only [initCopy_length] using hj)
  have g3 : ∀ j<12,code[197+j]?=initControls[j]? := by
    intro j hj
    rw [show 197+j=173+(24+j) by omega,fetch _ (by omega),seedRows]
    have h : (initCopy 173 18 21 17 ++ initCopy 185 22 18 17).length=24 := by
      simp [initCopy_length]
    rw [List.getElem?_append_right (by rw [h]; omega),h,Nat.add_sub_cancel_left]
  obtain ⟨p1,l1,o1,sp1,n1,d1,f1⟩ := initCopy_correct code I t 173 18 21 17 (3*d+1) (d+1) d
    g1 pc live r.acc r.base r.width (by decide) (by decide) (by decide) (by omega)
  generalize h1 : t+4+2+6*d+1=u at *
  have r1 := controls_preserved r (fun j hj => n1 j (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega))
  obtain ⟨p2,l2,o2,sp2,n2,d2,f2⟩ := initCopy_correct code I u 185 22 18 17 (2*d+1) (3*d+1) d
    g2 p1 l1 r1.one r1.acc r1.width (by decide) (by decide) (by decide) (by omega)
  generalize h2 : u+4+2+6*d+1=v at *
  have r2 := controls_preserved r1 (fun j hj => n2 j (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega))
  obtain ⟨p3,l3,f3,o3,sp3,cs,regs⟩ := controls_ready code I v 197 d q g3 p2 l2 r2
  have clock : t+seedRowsFuel d=v+12 := by
    unfold seedRowsFuel
    omega
  change RowState (run code I (t+seedRowsFuel d)) f a 209 0 cost
  rw [clock]
  have bEnd : 9*d+4≤blockEnd d 0 := by unfold blockEnd matrixBase; omega
  have firstPower : rowPower f a 0=1 := by
    unfold rowPower
    rw [pow_zero]
    apply (modByMonic_eq_self_iff mf).mpr
    rw [degree_one,degree_eq_natDegree mf.ne_zero]
    exact_mod_cast hd
  refine ⟨p3,l3,cs,regs,(o3.trans o2).trans (o1.trans ops),?_,?_,?_,?_,?_,?_,?_⟩
  · have b1 : (run code I u).fieldSpace≤9*d+3 :=
      sp1.trans (max_le space (max_le (by omega) (by omega)))
    have b2 : (run code I v).fieldSpace≤9*d+3 :=
      sp2.trans (max_le b1 (max_le (by omega) (by omega)))
    rw [sp3]
    exact b2.trans ((by omega : 9*d+3≤9*d+4).trans bEnd)
  · rw [f3,f2 _ (by omega),f1 _ (by omega)]
    simpa using b.unit 0 hd
  · intro j hj
    rw [f3,f2 _ (by omega),f1 _ (by omega)]
    exact b.modulus j (by omega)
  · intro j hj
    rw [f3,f2 _ (by omega),d1 j hj]
    exact b.acc j hj
  · intro j hj
    rw [f3,d2 j hj,f1 _ (by omega),firstPower]
    exact b.unit j hj
  · intro j hj
    rw [f3,f2 _ (by omega),f1 _ (by omega)]
    by_cases low : j<d
    · rw [show 6*d+1+j=5*d+1+(d+j) by omega]
      exact b.workZero _ (by omega)
    · rw [show 6*d+1+j=7*d+1+(j-d) by omega]
      exact b.outZero _ (by omega)
  · intro k hk
    exact (Nat.not_lt_zero k hk).elim

end ANTLocal.Ch20.Berlekamp.B1Machine
end

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.B1Machine
open Polynomial ANTLocal.Computation FieldRAM FrobeniusMachine IPTInput GaussianMachine

attribute [local irreducible] run

def bufferSize (d : ℕ) := 2*d*d

def transferArgs : Program :=
  [.natMul 51 81 92, .natSub 49 83 51, .natConst 50 0]

def eliminationArgs : Program :=
  [.natMul 89 81 92, .natConst 95 1, .natSub 89 89 95, .fieldMove 89 89,
   .natConst 89 0, .natAdd 0 81 89, .natAdd 1 81 89, .natAdd 2 81 89, .natAdd 18 81 89]

def matrixTransfer (e : ℕ) : Program :=
  transferArgs ++ copyBankCode (e+3) ++ eliminationArgs

theorem matrixTransfer_length (e : ℕ) : (matrixTransfer e).length=20 := by
  simp [matrixTransfer,transferArgs,copyBankCode,eliminationArgs]

private theorem entry_copy {F : Type*} [Ring F] (code : Program) (I : Input F)
    (t e d : ℕ) (fetch : ∀ j<20,code[e+j]?=(matrixTransfer e)[j]?)
    (pc : (run code I t).pc=e) (live : (run code I t).status=.running)
    (r : RowRegs (run code I t) d d) :
    let s := run code I t
    let z := run code I (t+3)
    z.pc=e+3 ∧ z.status=.running ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace ∧
      z.fields=s.fields ∧ z.naturals 49=matrixBase d ∧ z.naturals 50=0 ∧
      z.naturals 51=bufferSize d ∧ z.naturals 81=d ∧ z.naturals 92=2*d := by
  have f0 : code[e]?=some (.natMul 51 81 92) := (fetch 0 (by decide)).trans (by rfl)
  have f1 : code[e+1]?=some (.natSub 49 83 51) := (fetch 1 (by decide)).trans (by rfl)
  have f2 : code[e+2]?=some (.natConst 50 0) := (fetch 2 (by decide)).trans (by rfl)
  have clock : t+3=t+1+1+1 := by omega
  have sub : blockEnd d d-d*(2*d)=matrixBase d := by
    simp [blockEnd,Nat.mul_comm, Nat.mul_assoc,Nat.mul_left_comm]
  have mul : d*(2*d)=bufferSize d := by unfold bufferSize; ring
  rw [mul] at sub
  simp [clock,evolve,step,pc,live,f0,f1,f2,nextNat,r.width,r.dest,r.double,Nat.add_assoc,sub,mul]

private theorem elimination_ready {F : Type*} [Ring F] (code : Program) (I : Input F)
    (t e d : ℕ) (fetch : ∀ j<9,code[e+j]?=eliminationArgs[j]?)
    (pc : (run code I t).pc=e) (live : (run code I t).status=.running)
    (w : (run code I t).naturals 81=d) (ww : (run code I t).naturals 92=2*d)
    (hd : 0<d) :
    let s := run code I t
    let z := run code I (t+9)
    z.pc=e+9 ∧ z.status=.running ∧ z.fieldOps=s.fieldOps ∧
      z.fieldSpace=max s.fieldSpace (bufferSize d) ∧ z.fields=s.fields ∧
      z.naturals 0=d ∧ z.naturals 1=d ∧ z.naturals 2=d ∧ z.naturals 18=d := by
  have f0 : code[e]?=some (.natMul 89 81 92) := (fetch 0 (by decide)).trans (by rfl)
  have f1 : code[e+1]?=some (.natConst 95 1) := fetch 1 (by decide)
  have f2 : code[e+2]?=some (.natSub 89 89 95) := fetch 2 (by decide)
  have f3 : code[e+3]?=some (.fieldMove 89 89) := fetch 3 (by decide)
  have f4 : code[e+4]?=some (.natConst 89 0) := fetch 4 (by decide)
  have f5 : code[e+5]?=some (.natAdd 0 81 89) := fetch 5 (by decide)
  have f6 : code[e+6]?=some (.natAdd 1 81 89) := fetch 6 (by decide)
  have f7 : code[e+7]?=some (.natAdd 2 81 89) := fetch 7 (by decide)
  have f8 : code[e+8]?=some (.natAdd 18 81 89) := fetch 8 (by decide)
  have clk : t+9=t+1+1+1+1+1+1+1+1+1 := by omega
  have mul : d*(2*d)=bufferSize d := by unfold bufferSize; ring
  have pos : 0<d*(2*d) := Nat.mul_pos hd (by omega)
  have eq : d*(2*d)-1+1=bufferSize d := by omega
  simp [clk,evolve,step,pc,live,f0,f1,f2,f3,f4,f5,f6,f7,f8,nextNat,nextField,touch,w,ww,
    Nat.add_assoc,eq,Function.update_eq_self]

def transferFuel (d : ℕ) := 3+2+6*bufferSize d+1+9

theorem matrixTransfer_correct {F : Type*} [Field F] (code : Program) (I : Input F)
    (t e d : ℕ) (Q : Matrix (Fin d) (Fin d) F)
    (fetch : ∀ j<20,code[e+j]?=(matrixTransfer e)[j]?)
    (pc : (run code I t).pc=e) (live : (run code I t).status=.running)
    (r : RowRegs (run code I t) d d) (hd : 0<d)
    (room : (run code I t).fieldSpace≤blockEnd d d)
    (data : ∀ i<d,∀ j<2*d,(run code I t).fields (blockEnd d i+j)=expectedAugmented Q i j) :
    let s := run code I t
    let z := run code I (t+transferFuel d)
    z.pc=e+20 ∧ z.status=.running ∧ z.fieldOps=s.fieldOps ∧
      bufferSize d≤z.fieldSpace ∧ z.fieldSpace≤blockEnd d d ∧
      z.naturals 0=d ∧ z.naturals 1=d ∧ z.naturals 2=d ∧ z.naturals 18=d ∧
      ∀ i<d,∀ j<2*d,z.fields (enc (2*d) i j)=expectedAugmented Q i j := by
  have g1 : ∀ j<8,code[e+3+j]?=(copyBankCode (e+3))[j]? := by
    intro j hj
    rw [Nat.add_assoc,fetch _ (by omega),matrixTransfer]
    exact fetchPart _ _ _ j (by simpa [copyBankCode] using hj)
  have g2 : ∀ j<9,code[e+11+j]?=eliminationArgs[j]? := by
    intro j hj
    rw [Nat.add_assoc,fetch _ (by omega),matrixTransfer]
    have n : (transferArgs ++ copyBankCode (e+3)).length=11 := by simp [transferArgs,copyBankCode]
    rw [List.getElem?_append_right (by rw [n]; omega),n,Nat.add_sub_cancel_left]
  have base : bufferSize d≤matrixBase d := by unfold matrixBase bufferSize; omega
  have cap : blockEnd d d=matrixBase d+bufferSize d := rfl
  obtain ⟨p,l,o,sp,fields,n49,n50,n51,n81,n92⟩ := entry_copy code I t e d fetch pc live r
  obtain ⟨p1,l1,o1,sp1,n1,d1,f1⟩ := copyBank_correct (code:=code) (input:=I) g1
    (t+3) (matrixBase d) 0 (bufferSize d) (Or.inr (by omega)) p l n49 n50 n51
  generalize ht : t+3+2+6*bufferSize d+1=u at *
  have ri81 := (n1 81 (by decide) (by decide) (by decide) (by decide) (by decide)).trans n81
  have ri92 := (n1 92 (by decide) (by decide) (by decide) (by decide) (by decide)).trans n92
  obtain ⟨p2,l2,o2,sp2,f2,z0,z1,z2,z81⟩ := elimination_ready code I u (e+11) d g2 p1 l1 ri81 ri92 hd
  have clk : t+transferFuel d=u+9 := by unfold transferFuel; omega
  dsimp only
  rw [clk]
  refine ⟨by simpa only [Nat.add_assoc,Nat.reduceAdd] using p2,l2,by rw [o2,o1,o],
    by rw [sp2]; exact le_max_right _ _,?_,z0,z1,z2,z81,?_⟩
  · rw [sp2]
    apply max_le
    · refine sp1.trans (max_le ?_ (max_le ?_ ?_))
      · rwa [sp]
      · rw [cap]
      · omega
    · omega
  · intro i hi j hj
    have h := Nat.mul_le_mul_left (2*d) (show i+1≤d from by omega)
    rw [Nat.mul_add,Nat.mul_one] at h
    have eq : enc (2*d) i j < bufferSize d := by
      unfold enc bufferSize
      have mul : d*(2*d)=2*d*d := by ring
      rw [← mul, Nat.mul_comm i (2*d)]
      omega
    have address : matrixBase d+enc (2*d) i j=blockEnd d i+j := by
      unfold enc blockEnd
      ring
    rw [f2,show enc (2*d) i j=0+enc (2*d) i j by simp,d1 _ eq,fields,address]
    exact data i hi j hj

end ANTLocal.Ch20.Berlekamp.B1Machine
end

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.B1Machine
open Polynomial ANTLocal.Computation FieldRAM

def placeInstr (entry : ℕ) : Instr → Instr
  | .branchNatEq a b yes no => .branchNatEq a b (entry+yes) (entry+no)
  | .branchNatLt a b yes no => .branchNatLt a b (entry+yes) (entry+no)
  | .branchFieldZero a yes no => .branchFieldZero a (entry+yes) (entry+no)
  | .jump dest => .jump (entry+dest)
  | ins => ins

def placeState {F : Type*} (entry : ℕ) (s : State F) : State F :=
  { s with pc := entry+s.pc }

private theorem ram_zero {F : Type*} [Ring F] (code : Program) (input : Input F) :
    run code input 0=initial input := rfl

attribute [local irreducible] run

private theorem ram_tick {F : Type*} [Ring F] (code : Program) (input : Input F) (t : ℕ) :
    run code input (t+1) = step code (run code input t) := by rw [run]

private theorem touches_place {F : Type*} (base : ℕ) (s : State F) (cells : List ℕ) :
    touch (placeState base s) cells = placeState base (touch s cells) := rfl

private theorem write_place {F : Type*} (base : ℕ) (s : State F)
    (dst : ℕ) (val : F) (sources : List ℕ) (ops : ℕ) :
    nextField (placeState base s) dst val sources ops =
      placeState base (nextField s dst val sources ops) := by
  simp [placeState,nextField,touch,Nat.add_assoc]

private theorem stepPlace {F : Type*} [Ring F] (code sub : Program)
    (e : ℕ) (s : State F)
    (fetch : ∀ i ins,sub[i]?=some ins → code[e+i]?=some (placeInstr e ins))
    (safe : (step sub s).status≠.fault) :
    step code (placeState e s) = placeState e (step sub s) := by
  classical
  by_cases live : s.status=.running
  · cases h : sub[s.pc]? with
    | none =>
      exact (safe (by simp [step,live,h])).elim
    | some ins =>
      have g := fetch s.pc ins h
      have p : (placeState e s).pc=e+s.pc := rfl
      have r : (placeState e s).status=.running := live
      simp only [step,live,p,r,h,g,not_true_eq_false,ite_false]
      cases ins <;> simp [placeInstr,placeState,nextNat,nextField,touch,Nat.add_assoc] <;>
        split <;> simp_all [placeState,Nat.add_assoc]
  · simp [step,placeState,live]

theorem runPlace {F : Type*} [Ring F] (code sub : Program)
    (I : Input F) (time entry fuel : ℕ)
    (fetch : ∀ i ins, sub[i]?=some ins → code[entry+i]?=some (placeInstr entry ins))
    (start : run code I time=placeState entry (initial I))
    (safe : (run sub I fuel).status≠.fault) :
    run code I (time+fuel)=placeState entry (run sub I fuel) := by
  induction fuel with
  | zero => simpa only [Nat.add_zero,ram_zero] using start
  | succ fuel ih =>
    have old : (run sub I fuel).status≠.fault := by
      intro f
      apply safe
      rw [ram_tick]
      simp [step,f]
    rw [show time+(fuel+1)=time+fuel+1 by omega,ram_tick,ih old,ram_tick]
    exact stepPlace code sub entry _ fetch (by rwa [← ram_tick])

def linearCode : Program :=
  [.natConst 0 2,.natConst 1 1,.natConst 2 1,.natConst 3 1,
   .natConst 4 0,.fieldConst 4 1,.halt]

def b1Program (body : Program) : Program :=
  [.natConst 108 2,.branchNatEq 1 108 (3+body.length) 2,.natConst 108 0] ++
    body.map (placeInstr 3) ++ linearCode

theorem first_dispatch {F : Type*} [Field F] (f : F[X]) (q : ℕ) (body : Program)
    (nonlinear : f.natDegree≠1) :
    run (b1Program body) (polynomialInput [q] [f]) 3 =
      placeState 3 (initial (polynomialInput [q] [f])) := by
  classical
  let I := polynomialInput [q] [f]
  have h1 : (initial I).naturals 1=f.natDegree+1 := rfl
  have zero : (initial I).naturals 108=0 := rfl
  have mid : (initial I).naturals 1≠2 := by rw [h1]; omega
  change run (b1Program body) I (0+1+1+1)=_
  rw [ram_tick,ram_tick,ram_tick,ram_zero]
  have e0 : (b1Program body)[0]?=some (.natConst 108 2) := rfl
  have e1 : (b1Program body)[1]?=some (.branchNatEq 1 108 (3+body.length) 2) := rfl
  have e2 : (b1Program body)[2]?=some (.natConst 108 0) := rfl
  have hs : (initial I).status=.running := rfl
  have hp : (initial I).pc=0 := rfl
  have stable : Function.update (initial I).naturals 108 0=(initial I).naturals := by
    rw [← zero, Function.update_eq_self]
  change step (b1Program body) (step (b1Program body) (step (b1Program body) (initial I))) =
    placeState 3 (initial I)
  simp [step,e0,e1,e2,nextNat,placeState,mid,hs,hp,Function.update_of_ne,stable]

theorem b1Program_body {F : Type*} [Field F] (f : F[X]) (q : ℕ) (body : Program)
    (nonlinear : f.natDegree≠1) (fuel : ℕ)
    (safe : (run body (polynomialInput [q] [f]) fuel).status≠.fault) :
    run (b1Program body) (polynomialInput [q] [f]) (3+fuel) =
      placeState 3 (run body (polynomialInput [q] [f]) fuel) := by
  apply runPlace _ body _ 3 3 fuel ?_ (first_dispatch f q body nonlinear) safe
  intro i ins hi
  have bound : i<body.length := (List.getElem?_eq_some_iff.mp hi).1
  let prefixCode : Program :=
    [.natConst 108 2,.branchNatEq 1 108 (3+body.length) 2,.natConst 108 0]
  have len : prefixCode.length=3 := rfl
  change (prefixCode ++ body.map (placeInstr 3) ++ linearCode)[3+i]?=some (placeInstr 3 ins)
  rw [List.getElem?_append_left (by simpa [len] using bound :
    3+i<(prefixCode ++ body.map (placeInstr 3)).length),
    List.getElem?_append_right (by rw [len]; omega),len,Nat.add_sub_cancel_left,List.getElem?_map,hi]
  rfl

private theorem natConst_step {F : Type*} [Ring F] (code : Program) (s : State F) (r v : ℕ)
    (h : s.status=.running) (ins : code[s.pc]?=some (.natConst r v)) :
    step code s=nextNat s r v := by simp [step,h,ins]

set_option maxHeartbeats 2200000 in
theorem b1Program_linear {F : Type*} [Field F] (f : F[X]) (q : ℕ) (body : Program)
    (linear : f.natDegree=1) :
    ComputesWithWorkspace (b1Program body) (polynomialInput [q] [f]) ⟨[1,1],[1]⟩ 0 0 := by
  classical
  let I := polynomialInput [q] [f]
  let code := b1Program body
  let b := 3+body.length
  let s := initial I
  have h1 : s.naturals 1=2 := by change f.natDegree+1=2; omega
  have length : I.fields.length=2 := by simp [I,polynomialInput,polynomialCoefficients,linear]
  let a0 : State F := {nextNat s 108 2 with pc:=b}
  have start : run code I 2=a0 := by
    have r0 : code[0]?=some (.natConst 108 2) := rfl
    have r1 : code[1]?=some (.branchNatEq 1 108 b 2) := rfl
    have h0 : step code s=nextNat s 108 2 := natConst_step code s 108 2 rfl r0
    have hbranch : step code (nextNat s 108 2)=a0 := by
      change step code (nextNat s 108 2)={nextNat s 108 2 with pc:=b}
      have sp : (nextNat s 108 2).pc=1 := rfl
      have ht : (nextNat s 108 2).status=.running := rfl
      have hs : s.status=.running := rfl
      have pc0 : s.pc=0 := rfl
      simp [step,nextNat,hs,pc0,r1,h1]
    change run code I (0+1+1)=a0
    rw [ram_tick,ram_tick,ram_zero]
    change step code (step code s)=a0
    rw [h0,hbranch]
  have block (j : ℕ) : code[b+j]?=linearCode[j]? := by
    change (b1Program body)[b+j]?=_
    unfold b1Program
    have hl : ([(.natConst 108 2 : Instr),.branchNatEq 1 108 b 2,.natConst 108 0] ++
        body.map (placeInstr 3)).length = b := by simp [b]; omega
    rw [List.getElem?_append_right (by exact hl ▸ Nat.le_add_right ..), hl,Nat.add_sub_cancel_left]
  let a1 := nextNat a0 0 2
  let a2 := nextNat a1 1 1
  let a3 := nextNat a2 2 1
  let a4 := nextNat a3 3 1
  let a5 := nextNat a4 4 0
  let a6 := nextField a5 0 1 [] 0
  have e0 : code[a0.pc]?=some (.natConst 0 2) := (block 0).trans (by rfl)
  have e1 : code[a1.pc]?=some (.natConst 1 1) := block 1
  have e2 : code[a2.pc]?=some (.natConst 2 1) := block 2
  have e3 : code[a3.pc]?=some (.natConst 3 1) := block 3
  have e4 : code[a4.pc]?=some (.natConst 4 0) := block 4
  have e5 : code[a5.pc]?=some (.fieldConst 4 1) := block 5
  have e6 : code[a6.pc]?=some .halt := block 6
  have t1 : run code I (2+1)=a1 := by rw [ram_tick,start]; exact natConst_step code a0 0 2 rfl e0
  have t2 : run code I (3+1)=a2 := by rw [ram_tick,t1]; exact natConst_step code a1 1 1 rfl e1
  have t3 : run code I (4+1)=a3 := by rw [ram_tick,t2]; exact natConst_step code a2 2 1 rfl e2
  have t4 : run code I (5+1)=a4 := by rw [ram_tick,t3]; exact natConst_step code a3 3 1 rfl e3
  have t5 : run code I (6+1)=a5 := by rw [ram_tick,t4]; exact natConst_step code a4 4 0 rfl e4
  have t6 : run code I (7+1)=a6 := by
    rw [ram_tick,t5]
    have r : a5.status=.running := rfl
    have v : a5.naturals 4=0 := rfl
    simp [step,r,e5,v,a6]
  let done := {a6 with status:=Status.done,fieldSpace:=max a6.fieldSpace (a6.naturals 1)}
  have t7 : run code I (8+1)=done := by
    rw [ram_tick,t6]
    have r : a6.status=.running := rfl
    simp [step,r,e6,done]
  obtain ⟨n0,n1,n2,n3,f0,ops⟩ : done.naturals 0=2 ∧ done.naturals 1=1 ∧ done.naturals 2=1 ∧
      done.naturals 3=1 ∧ done.fields 0=1 ∧ done.fieldOps=0 := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have nspace : done.fieldSpace=2 := by
    change max (max I.fields.length 1) 1=2
    rw [length]
    decide
  have read : readOutput done=⟨[1,1],[1]⟩ := by simp [readOutput,n0,n1,n2,n3,f0,List.ofFn_succ]
  have h : Executes code I ⟨[1,1],[1]⟩ 9 0 2 := by
    unfold Executes
    rw [show (9:ℕ)=8+1 from rfl,t7]
    exact ⟨rfl,read,ops,nspace⟩
  exact ⟨9,0,2,h,le_rfl,by rw [length]⟩

end ANTLocal.Ch20.Berlekamp.B1Machine
end

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.B1Machine
open Polynomial ANTLocal.Computation FieldRAM FrobeniusMachine IPTInput GaussianMachine GaussianElimination

attribute [local irreducible] run

theorem firstFrobenius_length : firstFrobeniusCode.length=173 := by
  rw [firstFrobeniusCode,List.length_append,modularPowerCode_length]
  rfl

def b1Prefix (tail : Program) : Program := firstFrobeniusCode ++
  (seedRows ++ rowLoopCode 209 295 ++ matrixTransfer 295 ++ rowReductionLinkedCode 315 359 ++ tail)

private theorem seedFetch (tail : Program) :
    ∀ j<36,(b1Prefix tail)[173+j]?=seedRows[j]? := by
  intro j hj
  have eq : b1Prefix tail=firstFrobeniusCode ++ seedRows ++
      (rowLoopCode 209 295 ++ matrixTransfer 295 ++ rowReductionLinkedCode 315 359 ++ tail) := by
    simp only [b1Prefix,List.append_assoc]
  rw [eq,← firstFrobenius_length]
  exact fetchPart _ _ _ j (by simpa only [seedRows_length] using hj)

private theorem loopFetch (tail : Program) :
    ∀ j<86,(b1Prefix tail)[209+j]?=(rowLoopCode 209 295)[j]? := by
  intro j hj
  let left := firstFrobeniusCode ++ seedRows
  have len : left.length=209 := by simp [left,firstFrobenius_length,seedRows_length]
  have eq : b1Prefix tail=left ++ rowLoopCode 209 295 ++
      (matrixTransfer 295 ++ rowReductionLinkedCode 315 359 ++ tail) := by
    simp [b1Prefix,left,List.append_assoc]
  rw [eq,← len]
  exact fetchPart _ _ _ j (by simpa only [rowLoopCode_length] using hj)

private theorem transferFetch (tail : Program) :
    ∀ j<20,(b1Prefix tail)[295+j]?=(matrixTransfer 295)[j]? := by
  intro j hj
  let left := firstFrobeniusCode ++ seedRows ++ rowLoopCode 209 295
  have len : left.length=295 := by simp [left,firstFrobenius_length,seedRows_length,rowLoopCode_length]
  have eq : b1Prefix tail=left ++ matrixTransfer 295 ++ (rowReductionLinkedCode 315 359 ++ tail) := by
    simp [b1Prefix,left,List.append_assoc]
  rw [eq,← len]
  exact fetchPart _ _ _ j (by simpa only [matrixTransfer_length] using hj)

private theorem gaussFetch (tail : Program) :
    ∀ j<44,(b1Prefix tail)[315+j]?=(rowReductionLinkedCode 315 359)[j]? := by
  intro j hj
  let left := firstFrobeniusCode ++ seedRows ++ rowLoopCode 209 295 ++ matrixTransfer 295
  have len : left.length=315 := by
    simp [left,firstFrobenius_length,seedRows_length,rowLoopCode_length,matrixTransfer_length]
  have eq : b1Prefix tail=left ++ rowReductionLinkedCode 315 359 ++ tail := by
    simp [b1Prefix,left,List.append_assoc]
  rw [eq,← len]
  exact fetchPart _ _ _ j (by simpa only [rowReductionLinkedCode_length] using hj)

theorem tailFetch (tail : Program) (j : ℕ) :
    (b1Prefix tail)[359+j]?=tail[j]? := by
  let left := firstFrobeniusCode ++ seedRows ++ rowLoopCode 209 295 ++
    matrixTransfer 295 ++ rowReductionLinkedCode 315 359
  have len : left.length=359 := by
    simp [left,firstFrobenius_length,seedRows_length,rowLoopCode_length,
      matrixTransfer_length,rowReductionLinkedCode_length]
  have eq : b1Prefix tail=left ++ tail := by simp [b1Prefix,left,List.append_assoc]
  rw [eq,List.getElem?_append_right (by rw [len]; omega),len,Nat.add_sub_cancel_left]

theorem init_input_len {F : Type*} [Field F] (f : F[X]) (q : ℕ) :
    (polynomialInput [q] [f]).fields.length=f.natDegree+1 := by
  simp [polynomialInput,polynomialCoefficients]

def b1WorkingOps (d q : ℕ) := Nat.size q*(8*d*d)+d*(1+4*d*d)+7*d^3

set_option maxHeartbeats 2500000 in
theorem prepareAndReduce {F : Type*} [Field F] [Fintype F] (f : F[X]) (mf : f.Monic)
    (hd : 2≤f.natDegree) (tail : Program) :
    let d := f.natDegree
    let q := Fintype.card F
    let Q := matrixQ f
    let I := polynomialInput [q] [f]
    ∃ t, let s := run (b1Prefix tail) I t
      s.pc=359 ∧ s.status=.running ∧ s.naturals 18=d ∧
      s.fieldOps≤b1WorkingOps d q ∧ s.fieldSpace≤blockEnd d d ∧ d*(d+d)≤s.fieldSpace ∧
      (∀ i<d,∀ j<d+d,s.fields (enc (d+d) i j)=
        reduceColumns d (d+d) d (augment Q (coordinateRows F d)) 0 i j) := by
  classical
  let d := f.natDegree
  let q := Fintype.card F
  let I := polynomialInput [q] [f]
  let a := iptFrobeniusResidue q f 1
  let code := b1Prefix tail
  let t := firstFrobeniusFuel d q
  have dp : 0<d := by exact (by decide : 0<2).trans_le hd
  have hp : 0<q := Fintype.card_pos
  have wone : f≠1 := by intro eq; simp [eq] at hd
  have xdeg : (X : F[X]).degree < f.degree := by
    rw [degree_X,degree_eq_natDegree mf.ne_zero]
    exact_mod_cast (show 1 < f.natDegree from by omega)
  have Xrem : (X:F[X])%ₘ f=X := (modByMonic_eq_self_iff mf).mpr xdeg
  have aa : a=((X:F[X])^q)%ₘ f := by simp [a,iptFrobeniusResidue,Xrem]
  have am : AdjoinRoot.mk f a=(AdjoinRoot.root f)^q := by
    rw [aa,← AdjoinRoot.modByMonicHom_mk mf,AdjoinRoot.mk_leftInverse mf,map_pow,AdjoinRoot.mk_X]
  have al : a.natDegree<d := aa ▸ natDegree_modByMonic_lt (X^q) mf wone
  have ar : a%ₘ f=a := (modByMonic_eq_self_iff mf).mpr (by
    rw [degree_eq_natDegree mf.ne_zero]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr al))
  have inp : I.fields.length≤matrixBase d := by rw [init_input_len]; unfold matrixBase; omega
  obtain ⟨pc,l,regs,banks,ops,space,_⟩ := firstFrobenius_correct f mf hd q hp
      (seedRows ++ rowLoopCode 209 295 ++ matrixTransfer 295 ++ rowReductionLinkedCode 315 359 ++ tail)
  change (run code I t).pc=173 at pc
  have start := seed_rows code I t q (Nat.size q*(8*d*d)) f a mf dp pc l ops space regs banks (seedFetch tail)
  let u := t+seedRowsFuel d
  obtain ⟨pc1,l1,ops1,sp1,regs1,data1⟩ := rowsComplete code I u 209 295 _ f a mf am ar al inp (loopFetch tail) start
  let v := u+d*rowLoopFuel d+1
  obtain ⟨pc2,l2,ops2,space0,space1,h0,h1,h2,h18,data2⟩ :=
    matrixTransfer_correct code I v 295 d (matrixQ f) (transferFetch tail) pc1 l1 regs1 dp sp1 data1
  let w := v+transferFuel d
  have ww : 2*d=d+d := by omega
  have mul : d*(d+d)=bufferSize d := by unfold bufferSize; ring
  have H : ∀ i<d,∀ j<d+d,(run code I w).fields (enc (d+d) i j)=
      augment (matrixQ f) (coordinateRows F d) i j := by
    intro i hi j hj
    rw [← ww, data2 i hi j (by omega)]
    simpa only [expectedAugmented,dif_pos hi] using
      (augment_coordinateRows_entry (matrixQ f) i j hi hj).symm
  obtain ⟨fuel,pc3,l3,_,_,c3,s3,nats,_,_,_,data3⟩ := rowReductionLinked_square_basis code I w 315 359
    (matrixQ f) dp (gaussFetch tail) pc2 l2 h0 h1 h2 (mul.symm ▸ space0) H
  refine ⟨w+fuel,pc3,l3,(nats 18 (by decide)).trans h18,?_,?_,?_,data3⟩
  · exact c3.trans_eq (by rw [ops2,ops1,b1WorkingOps])
  · have low : d*(d+d)+3≤blockEnd d d := by
      unfold blockEnd matrixBase
      rw [mul]
      unfold bufferSize
      omega
    exact s3.trans (max_le space1 low)
  · exact (mul.symm ▸ space0).trans (fieldSpace_run_mono code I w fuel)

end ANTLocal.Ch20.Berlekamp.B1Machine
end

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.B1Machine
open Polynomial ANTLocal.Computation FieldRAM GaussianMachine GaussianElimination

universe b1u

def B1Result (code : Program) : Prop :=
  ∀ (F : Type b1u) [Field F] [Fintype F], ∀ f : F[X],
    f.Monic → Squarefree f → 0<f.natDegree →
    ∃ out : Output F, BasisOutput f out ∧
      ComputesWithWorkspace code (polynomialInput [Fintype.card F] [f]) out
        (32*(f.natDegree^3+f.natDegree^2*Nat.size (Fintype.card F)))
        (32*(f.natDegree+1)^2)

private theorem widen {F : Type*} [Field F] {code : Program} {I : Input F} {o : Output F}
    {c d s t : ℕ} (h : ComputesWithWorkspace code I o c s) (cost : c≤d) (space : s≤t) :
    ComputesWithWorkspace code I o d t := by
  obtain ⟨fuel,ops,room,exec,oc,rs⟩ := h
  exact ⟨fuel,ops,room,exec,oc.trans cost,rs.trans (Nat.add_le_add_left space _)⟩

private theorem advance_run {F : Type*} [Ring F] (code : Program) (I : Input F) (t n : ℕ) :
    run code I (t+n)=(step code)^[n] (run code I t) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ,evolve,ih,Function.iterate_succ_apply']

theorem b1WorkingOps_le (d q : ℕ) (hd : 0<d) :
    b1WorkingOps d q+d*d≤32*(d^3+d^2*Nat.size q) := by
  have hd' : 1≤d := hd
  have dd : d≤d*d := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left d hd'
  have ddd : d*d≤d^3 := by
    simpa only [Nat.mul_one,pow_succ,pow_zero,one_mul] using Nat.mul_le_mul_left (d*d) hd'
  unfold b1WorkingOps
  nlinarith only [dd,ddd]

theorem b1WorkingSpace_le (d : ℕ) : blockEnd d d≤32*(d+1)^2 := by
  unfold blockEnd matrixBase
  nlinarith

/-- A serializer must finish the very same run, with the right block read
from the reduced tape rather than supplied outside the program. -/
def FinishesB1 (tail : Program) : Prop :=
  ∀ (F : Type b1u) [Field F] [Fintype F], ∀ f : F[X], f.Monic → 2≤f.natDegree →
    let d := f.natDegree
    let code := b1Prefix tail
    ∀ s : State F, s.pc=359 → s.status=.running → s.naturals 18=d → d*(d+d)≤s.fieldSpace →
      (∀ i<d,∀ j<d+d,s.fields (enc (d+d) i j)=
        reduceColumns d (d+d) d (augment (matrixQ f) (coordinateRows F d)) 0 i j) →
      ∃ n, let z := (step code)^[n] s
      z.status=.done ∧ BasisOutput f (readOutput z) ∧
        z.fieldSpace=s.fieldSpace ∧ z.fieldOps≤s.fieldOps+d*d

set_option maxHeartbeats 1800000 in
theorem b1_from_serializer (tail : Program) (terminal : FinishesB1.{b1u} tail)
    (linear : ∀ (F : Type b1u) [Field F] [Fintype F], ∀ f : F[X],
      f.Monic → f.natDegree=1 → BasisOutput f (⟨[1,1],[1]⟩ : Output F)) :
    B1Result.{b1u} (b1Program (b1Prefix tail)) := by
  classical
  intro F _ _ f mf _ hd
  let d := f.natDegree
  let q := Fintype.card F
  let I := polynomialInput [q] [f]
  let body := b1Prefix tail
  by_cases linearDegree : f.natDegree=1
  · refine ⟨_,linear F f mf linearDegree,?_⟩
    exact widen (b1Program_linear f q body linearDegree) (Nat.zero_le _) (Nat.zero_le _)
  · obtain ⟨t,pc,live,deg,used,space,needed,rows⟩ := prepareAndReduce f mf (by omega) tail
    let s := run body I t
    obtain ⟨n,hl,hb,hs,ho⟩ := terminal F f mf (by omega) s pc live deg needed rows
    let done := (step body)^[n] s
    have eq : run body I (t+n)=done := advance_run body I t n
    have safe : (run body I (t+n)).status ≠ .fault := by rw [eq,hl]; decide
    have same := b1Program_body f q body linearDegree (t+n) safe
    refine ⟨readOutput done,hb,3+(t+n),done.fieldOps,done.fieldSpace,?_,?_,?_⟩
    · unfold Executes
      change (let z := run (b1Program body) I (3+(t+n)); _)
      rw [same,eq]
      exact ⟨hl,rfl,rfl,rfl⟩
    · exact ho.trans ((Nat.add_le_add_right used _).trans (b1WorkingOps_le d q hd))
    · rw [hs]
      exact space.trans ((b1WorkingSpace_le d).trans (Nat.le_add_left _ _))

end ANTLocal.Ch20.Berlekamp.B1Machine
end


@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.GaussianMachine

open ANTLocal.Computation.FieldRAM

/-- Find the active width of a right-block coefficient row without writing a field cell. -/
def b1ScanWidthCode (entry zero nonzero : ℕ) : Program :=
  [.branchNatEq 3 6 zero (entry+1), .natSub 9 3 7, .natAdd 9 4 9,
   .branchFieldZero 9 (entry+4) nonzero, .natSub 3 3 7, .jump entry]

/-- Move the nonzero row's dense coefficient prefix to the next output slot.
The row's right-block source is above the disjoint compacted destination. -/
def b1MoveRowCode (entry resume : ℕ) : Program :=
  [.branchNatLt 10 3 (entry+1) resume, .natAdd 9 4 10, .fieldMove 1 9,
   .natAdd 10 10 7, .natAdd 1 1 7, .jump entry]

/-- Emit the canonical basis tape after the augmented matrix has been reduced. -/
def b1SerializeCode (entry degreeReg : ℕ) : Program :=
  [.natConst 6 0, .natConst 7 1, .natConst 8 2, .natConst 10 32,
   .natAdd 17 degreeReg 10, .natConst 0 0, .natConst 1 0, .natConst 2 0,
   .natMul 5 degreeReg 8,
   .branchNatLt 0 degreeReg (entry+10) (entry+31),
   .natMul 4 0 5, .natAdd 4 4 degreeReg, .natAdd 3 degreeReg 6] ++
  b1ScanWidthCode (entry+13) (entry+29) (entry+19) ++
  [.natAdd 9 17 2, .natStore 9 3, .natAdd 2 2 7, .natConst 10 0] ++
  b1MoveRowCode (entry+23) (entry+29) ++
  [.natAdd 0 0 7, .jump (entry+9),
   .natConst 10 15, .natConst 11 18, .natAdd 12 17 10,
   .branchNatLt 10 2 (entry+35) (entry+41),
   .natLoad 13 12, .natStore 11 13, .natAdd 10 10 7, .natAdd 11 11 7,
   .natAdd 12 12 7, .jump (entry+34),
   .natConst 10 14, .natAdd 3 17 10, .natConst 4 1] ++
  (List.range 13).reverse.flatMap (fun j ↦ [.natLoad (j+5) 3, .natSub 3 3 4]) ++
  [.natSub 0 3 4, .natLoad 4 3, .natLoad 3 0, .natConst 0 1, .natAdd 0 2 0, .halt]

private theorem b1_advance_split {F : Type*} [Field F] (code : Program)
    (s : State F) (a b : ℕ) :
    (step code)^[a+b] s = (step code)^[b] ((step code)^[a] s) := by
  rw [Nat.add_comm, Function.iterate_add_apply]

private theorem b1_scan_loop {F : Type*} [Field F] (code : Program)
    (entry zero nonzero base k w : ℕ) (s : State F)
    (fetch : ∀ j < 6, code[entry+j]? = (b1ScanWidthCode entry zero nonzero)[j]?)
    (pc : s.pc = entry) (live : s.status = .running)
    (r3 : s.naturals 3 = k) (r4 : s.naturals 4 = base)
    (r6 : s.naturals 6 = 0) (r7 : s.naturals 7 = 1)
    (wk : w ≤ k) (room : base+k ≤ s.fieldSpace)
    (above : ∀ j, w ≤ j → j < k → s.fields (base+j) = 0)
    (last : 0 < w → s.fields (base+(w-1)) ≠ 0) :
    let z := (step code)^[6*(k-w)+(if w=0 then 1 else 4)] s
    z.pc = (if w=0 then zero else nonzero) ∧ z.status = .running ∧
      z.naturals 3 = w ∧ (∀ j, j ≠ 3 → j ≠ 9 → z.naturals j = s.naturals j) ∧
      z.fields = s.fields ∧ z.fieldSpace = s.fieldSpace ∧
      z.fieldOps = s.fieldOps+(k-w)+(if w=0 then 0 else 1) := by
  classical
  have f0 : code[entry]? = some (.branchNatEq 3 6 zero (entry+1)) := by simpa [b1ScanWidthCode] using fetch 0 (by decide)
  have f1 : code[entry+1]? = some (.natSub 9 3 7) := fetch 1 (by decide)
  have f2 : code[entry+2]? = some (.natAdd 9 4 9) := fetch 2 (by decide)
  have f3 : code[entry+3]? = some (.branchFieldZero 9 (entry+4) nonzero) := fetch 3 (by decide)
  have f4 : code[entry+4]? = some (.natSub 3 3 7) := fetch 4 (by decide)
  have f5 : code[entry+5]? = some (.jump entry) := fetch 5 (by decide)
  induction k generalizing s with
  | zero =>
    have h : w=0 := by omega
    subst w
    simp [step, live, pc, f0, r3, r6]
  | succ k ih =>
    have first : k+1 ≠ 0 := by omega
    have addrspace : base+k+1 ≤ s.fieldSpace := by omega
    by_cases eq : w=k+1
    · subst w
      have atlast : s.fields (base+k) ≠ 0 := by simpa using last (by omega)
      simp [step, Function.iterate_succ_apply', nextNat, touch, live, pc, f0, f1, f2, f3,
        r3, r4, r6, r7, first, atlast, Nat.max_eq_left addrspace,
        show entry+1+1=entry+2 by omega, show entry+2+1=entry+3 by omega]
      intro j h3 h9
      rw [Function.update_of_ne h9]
    · have le : w ≤ k := by omega
      have top : s.fields (base+k) = 0 := above k le (by omega)
      let t := (step code)^[6] s
      have basic : t.pc = entry ∧ t.status = .running ∧ t.naturals 3 = k ∧
          t.fields = s.fields ∧ t.fieldSpace = s.fieldSpace ∧ t.fieldOps = s.fieldOps+1 := by
        simp [t, step, Function.iterate_succ_apply', nextNat, touch, live, pc, f0, f1, f2, f3, f4, f5,
          r3, r4, r6, r7, first, top, Nat.max_eq_left addrspace,
          show entry+1+1=entry+2 by omega, show entry+2+1=entry+3 by omega,
          show entry+4+1=entry+5 by omega]
      have frame (j : ℕ) (h3 : j ≠ 3) (h9 : j ≠ 9) : t.naturals j = s.naturals j := by
        simp [t, step, Function.iterate_succ_apply', nextNat, touch, live, pc, f0, f1, f2, f3, f4, f5,
          r3, r4, r6, r7, first, top, Function.update_of_ne h3, Function.update_of_ne h9,
          show entry+1+1=entry+2 by omega, show entry+2+1=entry+3 by omega,
          show entry+4+1=entry+5 by omega]
      obtain ⟨tp,tl,t3,tf,tspace,tops⟩ := basic
      have result := ih t tp tl t3 ((frame 4 (by decide) (by decide)).trans r4)
        ((frame 6 (by decide) (by decide)).trans r6) ((frame 7 (by decide) (by decide)).trans r7)
        le (by rw [tspace]; omega) (by intro j hj h; rw [tf]; exact above j hj (by omega))
        (by intro hz; rw [tf]; exact last hz)
      have htime : 6*(k+1-w)+(if w=0 then 1 else 4) =
          6+(6*(k-w)+(if w=0 then 1 else 4)) := by omega
      dsimp only
      rw [htime, b1_advance_split]
      obtain ⟨zp,zlive,z3,zn,zf,zspace,zops⟩ := result
      refine ⟨zp,zlive,z3,fun j h3 h9 ↦ (zn j h3 h9).trans (frame j h3 h9),
        zf.trans tf,zspace.trans tspace,?_⟩
      rw [zops,tops]
      omega

theorem b1ScanWidth_executes {F : Type*} [Field F] (code : Program)
    (entry zero nonzero base k w : ℕ) (s : State F)
    (fetch : ∀ j < 6, code[entry+j]? = (b1ScanWidthCode entry zero nonzero)[j]?)
    (pc : s.pc = entry) (live : s.status = .running)
    (r3 : s.naturals 3 = k) (r4 : s.naturals 4 = base)
    (r6 : s.naturals 6 = 0) (r7 : s.naturals 7 = 1)
    (wk : w ≤ k) (room : base+k ≤ s.fieldSpace)
    (above : ∀ j, w ≤ j → j < k → s.fields (base+j) = 0)
    (last : 0 < w → s.fields (base+(w-1)) ≠ 0) :
    let z := (step code)^[6*(k-w)+(if w=0 then 1 else 4)] s
    z.pc = (if w=0 then zero else nonzero) ∧ z.status = .running ∧
      z.naturals 3 = w ∧ (∀ j, j ≠ 3 → j ≠ 9 → z.naturals j = s.naturals j) ∧
      z.fields = s.fields ∧ z.fieldSpace = s.fieldSpace ∧ z.fieldOps ≤ s.fieldOps+k := by
  have h := b1_scan_loop code entry zero nonzero base k w s fetch pc live r3 r4 r6 r7 wk room above last
  dsimp only at h ⊢
  obtain ⟨p,l,r,n,f,sp,o⟩ := h
  refine ⟨p,l,r,n,f,sp,?_⟩
  rw [o]
  split <;> omega

/-- Compact one coefficient prefix in place, preserving all other field cells. -/
theorem b1MoveRow_executes {F : Type*} [Field F] (code : Program)
    (entry resume base dst w k remain : ℕ) (s : State F)
    (fetch : ∀ j < 6, code[entry+j]? = (b1MoveRowCode entry resume)[j]?)
    (pc : s.pc = entry) (live : s.status = .running)
    (r1 : s.naturals 1 = dst+k) (r3 : s.naturals 3 = w) (r4 : s.naturals 4 = base)
    (r7 : s.naturals 7 = 1) (r10 : s.naturals 10 = k)
    (count : k+remain=w) (separated : dst+w ≤ base) (room : base+w ≤ s.fieldSpace) :
    let z := (step code)^[6*remain+1] s
    z.pc = resume ∧ z.status = .running ∧ z.naturals 1=dst+w ∧
      (∀ j, j ≠ 1 → j ≠ 9 → j ≠ 10 → z.naturals j=s.naturals j) ∧
      (∀ j, k ≤ j → j<w → z.fields (dst+j)=s.fields (base+j)) ∧
      (∀ j, (j<dst+k ∨ dst+w ≤ j) → z.fields j=s.fields j) ∧
      z.fieldSpace=s.fieldSpace ∧ z.fieldOps=s.fieldOps := by
  classical
  have f0 : code[entry]?=some (.branchNatLt 10 3 (entry+1) resume) := by
    simpa [b1MoveRowCode] using fetch 0 (by decide)
  have f1 : code[entry+1]?=some (.natAdd 9 4 10) := fetch 1 (by decide)
  have f2 : code[entry+2]?=some (.fieldMove 1 9) := fetch 2 (by decide)
  have f3 : code[entry+3]?=some (.natAdd 10 10 7) := fetch 3 (by decide)
  have f4 : code[entry+4]?=some (.natAdd 1 1 7) := fetch 4 (by decide)
  have f5 : code[entry+5]?=some (.jump entry) := fetch 5 (by decide)
  induction remain generalizing s k with
  | zero =>
    have eq : w=k := by omega
    rw [eq] at r3 ⊢
    simp [step, live, pc, f0, r10, r3, r1]
    omega
  | succ remain ih =>
    have more : k<w := by omega
    have spaces₁ : dst+k+1 ≤ s.fieldSpace := by omega
    have spaces₂ : base+k+1 ≤ s.fieldSpace := by omega
    let t := (step code)^[6] s
    have basic : t.pc=entry ∧ t.status=.running ∧ t.naturals 1=dst+(k+1) ∧
        t.naturals 10=k+1 ∧ t.fieldSpace=s.fieldSpace ∧ t.fieldOps=s.fieldOps ∧
        t.fields=Function.update s.fields (dst+k) (s.fields (base+k)) := by
      simp [t, step, Function.iterate_succ_apply', nextNat, nextField, touch, live,
        pc, f0, f1, f2, f3, f4, f5, r1, r3, r4, r7, r10, more,
        Nat.max_eq_right (show dst ≤ base by omega), spaces₂, Nat.add_assoc,
        show entry+1+1=entry+2 by omega, show entry+2+1=entry+3 by omega,
        show entry+3+1=entry+4 by omega, show entry+4+1=entry+5 by omega]
      omega
    have frame (j : ℕ) (h1 : j ≠ 1) (h9 : j ≠ 9) (h10 : j ≠ 10) :
        t.naturals j=s.naturals j := by
      simp [t, step, Function.iterate_succ_apply', nextNat, nextField, touch, live,
        pc, f0, f1, f2, f3, f4, f5, r1, r3, r4, r7, r10, more,
        show entry+1+1=entry+2 by omega, show entry+2+1=entry+3 by omega,
        show entry+3+1=entry+4 by omega, show entry+4+1=entry+5 by omega,
        Function.update_of_ne h1, Function.update_of_ne h9, Function.update_of_ne h10]
    obtain ⟨tp,tl,t1,t10,tspace,tops,tf⟩ := basic
    have result := ih (k+1) t tp tl t1 ((frame 3 (by decide) (by decide) (by decide)).trans r3)
      ((frame 4 (by decide) (by decide) (by decide)).trans r4)
      ((frame 7 (by decide) (by decide) (by decide)).trans r7)
      t10 (by omega) (by rw [tspace]; exact room)
    have htime : 6*(remain+1)+1 = 6+(6*remain+1) := by omega
    dsimp only
    rw [htime, b1_advance_split]
    obtain ⟨zp,zl,z1,zn,zc,zf,zspace,zops⟩ := result
    refine ⟨zp,zl,z1,fun j h1 h9 h10 ↦ (zn j h1 h9 h10).trans (frame j h1 h9 h10),
      ?_, ?_, zspace.trans tspace, zops.trans tops⟩
    · intro j lo hi
      by_cases h : j=k
      · subst j
        rw [zf _ (Or.inl (by omega)),tf,Function.update_self]
      · rw [zc j (by omega) hi,tf,Function.update_of_ne (by omega)]
    · intro j h
      rw [zf j (by omega),tf,Function.update_of_ne (by omega)]

theorem b1SerializeCode_length (entry degreeReg : ℕ) :
    (b1SerializeCode entry degreeReg).length = 76 := rfl

private theorem b1_flush_high_loop {F : Type*} [Field F] (code : Program)
    (entry degreeReg base rank k count : ℕ) (s : State F)
    (fetch : ∀ j < 76, code[entry+j]? = (b1SerializeCode entry degreeReg)[j]?)
    (pc : s.pc=entry+34) (live : s.status=.running)
    (r2 : s.naturals 2=rank) (r7 : s.naturals 7=1)
    (r10 : s.naturals 10=k) (r11 : s.naturals 11=k+3) (r12 : s.naturals 12=base+k)
    (fifteen : 15 ≤ k) (countEq : rank-k=count) (separation : rank+32 ≤ base) :
    let z := (step code)^[7*count+1] s
    z.pc=entry+41 ∧ z.status=.running ∧
      (∀ j, j<10 ∨ (13<j ∧ (j<k+3 ∨ rank+3 ≤ j)) → z.naturals j=s.naturals j) ∧
      (∀ j, k ≤ j → j<rank → z.naturals (j+3)=s.naturals (base+j)) ∧
      z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace := by
  classical
  have f34 : code[entry+34]?=some (.branchNatLt 10 2 (entry+35) (entry+41)) := fetch 34 (by decide)
  have f35 : code[entry+35]?=some (.natLoad 13 12) := fetch 35 (by decide)
  have f36 : code[entry+36]?=some (.natStore 11 13) := fetch 36 (by decide)
  have f37 : code[entry+37]?=some (.natAdd 10 10 7) := fetch 37 (by decide)
  have f38 : code[entry+38]?=some (.natAdd 11 11 7) := fetch 38 (by decide)
  have f39 : code[entry+39]?=some (.natAdd 12 12 7) := fetch 39 (by decide)
  have f40 : code[entry+40]?=some (.jump (entry+34)) := fetch 40 (by decide)
  induction count generalizing s k with
  | zero =>
    have stop : ¬k<rank := by omega
    simp [step, live, pc, f34, r2, r10, stop]
    omega
  | succ count ih =>
    have more : k<rank := by omega
    let t := (step code)^[7] s
    have hf : t.fields=s.fields ∧ t.fieldOps=s.fieldOps ∧ t.fieldSpace=s.fieldSpace := by
      simp [t, step, Function.iterate_succ_apply', nextNat, live, pc, f34,f35,f36,f37,f38,f39,f40,
        r2,r7,r10,r11,r12,more,
        show entry+35+1=entry+36 by omega, show entry+36+1=entry+37 by omega,
        show entry+37+1=entry+38 by omega, show entry+38+1=entry+39 by omega,
        show entry+39+1=entry+40 by omega]
    have hn : t.pc=entry+34 ∧ t.status=.running ∧ t.naturals 2=rank ∧ t.naturals 7=1 ∧
        t.naturals 10=k+1 ∧ t.naturals 11=k+1+3 ∧ t.naturals 12=base+(k+1) ∧
        t.naturals (k+3)=s.naturals (base+k) := by
      simp [t, step, Function.iterate_succ_apply', nextNat, live, pc, f34,f35,f36,f37,f38,f39,f40,
        r2,r7,r10,r11,r12,more,
        show k+3 ≠ 2 by omega, show k+3 ≠ 7 by omega, show k+3 ≠ 10 by omega,
        show k+3 ≠ 11 by omega, show k+3 ≠ 12 by omega, show k+3 ≠ 13 by omega,
        show 2 ≠ k+3 by omega, show 7 ≠ k+3 by omega, show 10 ≠ k+3 by omega,
        show 11 ≠ k+3 by omega, show 12 ≠ k+3 by omega, show 13 ≠ k+3 by omega,
        show entry+35+1=entry+36 by omega, show entry+36+1=entry+37 by omega,
        show entry+37+1=entry+38 by omega, show entry+38+1=entry+39 by omega,
        show entry+39+1=entry+40 by omega]
      omega
    have hframe (j : ℕ) (h : j<10 ∨ 13<j) (neq : j ≠ k+3) : t.naturals j=s.naturals j := by
      simp [t, step, Function.iterate_succ_apply', nextNat, live, pc, f34,f35,f36,f37,f38,f39,f40,
        r2,r7,r10,r11,r12,more, neq,
        show j ≠ 10 by omega, show j ≠ 11 by omega, show j ≠ 12 by omega, show j ≠ 13 by omega,
        show entry+35+1=entry+36 by omega, show entry+36+1=entry+37 by omega,
        show entry+37+1=entry+38 by omega, show entry+38+1=entry+39 by omega,
        show entry+39+1=entry+40 by omega]
    obtain ⟨tp,tl,t2,t7,t10,t11,t12,tnew⟩ := hn
    have prev := ih (k+1) t tp tl t2 t7 t10 t11 t12 (by omega) (by omega)
    have time : 7*(count+1)+1 = 7+(7*count+1) := by omega
    dsimp only
    rw [time, b1_advance_split]
    obtain ⟨zp,zl,zn,zw,zf,zo,zs⟩ := prev
    refine ⟨zp,zl, ?_, ?_, zf.trans hf.1, zo.trans hf.2.1, zs.trans hf.2.2⟩
    · intro j hj
      exact (zn j (by omega)).trans (hframe j (by omega) (by omega))
    · intro j jk jr
      by_cases eq : j=k
      · subst j
        exact (zn _ (Or.inr ⟨by omega, Or.inl (by omega)⟩)).trans tnew
      · exact (zw j (by omega) jr).trans (hframe _ (by omega) (by omega))

/-- Copy staged widths to natural output registers at and above 18. Lower
output registers are filled by a fixed final sequence. -/
theorem b1SerializeHighWidths_executes {F : Type*} [Field F] (code : Program)
    (entry degreeReg base rank : ℕ) (s : State F)
    (fetch : ∀ j < 76, code[entry+j]? = (b1SerializeCode entry degreeReg)[j]?)
    (pc : s.pc=entry+31) (live : s.status=.running)
    (r2 : s.naturals 2=rank) (r7 : s.naturals 7=1) (r17 : s.naturals 17=base)
    (separation : rank+32 ≤ base) :
    let z := (step code)^[3+(7*(rank-15)+1)] s
    z.pc=entry+41 ∧ z.status=.running ∧
      (∀ j, j<10 ∨ j=17 ∨ base ≤ j → z.naturals j=s.naturals j) ∧
      (∀ j, 15 ≤ j → j<rank → z.naturals (j+3)=s.naturals (base+j)) ∧
      z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace := by
  classical
  have f31 : code[entry+31]?=some (.natConst 10 15) := fetch 31 (by decide)
  have f32 : code[entry+32]?=some (.natConst 11 18) := fetch 32 (by decide)
  have f33 : code[entry+33]?=some (.natAdd 12 17 10) := fetch 33 (by decide)
  let t := (step code)^[3] s
  have ht : t.pc=entry+34 ∧ t.status=.running ∧ t.naturals 2=rank ∧ t.naturals 7=1 ∧
      t.naturals 10=15 ∧ t.naturals 11=15+3 ∧ t.naturals 12=base+15 ∧
      t.fields=s.fields ∧ t.fieldOps=s.fieldOps ∧ t.fieldSpace=s.fieldSpace := by
    simp [t,step,Function.iterate_succ_apply',nextNat,live,pc,f31,f32,f33,r2,r7,r17,
      show entry+31+1=entry+32 by omega, show entry+32+1=entry+33 by omega,
      show entry+33+1=entry+34 by omega]
  have nframe (j : ℕ) (hj : j<10 ∨ 13<j) : t.naturals j=s.naturals j := by
    simp [t,step,Function.iterate_succ_apply',nextNat,live,pc,f31,f32,f33,r17,
      show j ≠ 10 by omega, show j ≠ 11 by omega, show j ≠ 12 by omega,
      show entry+31+1=entry+32 by omega, show entry+32+1=entry+33 by omega]
  obtain ⟨tp,tl,t2,t7,t10,t11,t12,tf,tops,ts⟩ := ht
  have h := b1_flush_high_loop code entry degreeReg base rank 15 (rank-15) t fetch
    tp tl t2 t7 t10 t11 t12 (by decide) rfl separation
  dsimp only
  rw [b1_advance_split]
  obtain ⟨zp,zl,zn,zw,zf,zo,zs⟩ := h
  refine ⟨zp,zl,fun j hj ↦ (zn j (by omega)).trans (nframe j (by omega)),
    fun j lo hi ↦ (zw j lo hi).trans (nframe _ (by omega)),
    zf.trans tf,zo.trans tops,zs.trans ts⟩

private theorem b1_serialize_skip {F : Type*} [Field F] (code : Program)
    (entry degreeReg i : ℕ) (s : State F)
    (fetch : ∀ j < 76, code[entry+j]? = (b1SerializeCode entry degreeReg)[j]?)
    (pc : s.pc=entry+29) (live : s.status=.running)
    (r0 : s.naturals 0=i) (r7 : s.naturals 7=1) :
    let z := (step code)^[2] s
    z.pc=entry+9 ∧ z.status=.running ∧ z.naturals 0=i+1 ∧
      (∀ j, j ≠ 0 → z.naturals j=s.naturals j) ∧
      z.fields=s.fields ∧ z.fieldSpace=s.fieldSpace ∧ z.fieldOps=s.fieldOps := by
  classical
  have f29 : code[entry+29]?=some (.natAdd 0 0 7) := fetch 29 (by decide)
  have f30 : code[entry+30]?=some (.jump (entry+9)) := fetch 30 (by decide)
  simp [step,Function.iterate_succ_apply',nextNat,pc,live,f29,f30,r0,r7,
    show entry+29+1=entry+30 by omega]
  intro j hj
  rw [Function.update_of_ne hj]

private theorem b1_stage_width {F : Type*} [Field F] (code : Program)
    (entry degreeReg base rank w : ℕ) (s : State F)
    (fetch : ∀ j < 76, code[entry+j]? = (b1SerializeCode entry degreeReg)[j]?)
    (pc : s.pc=entry+19) (live : s.status=.running) (r2 : s.naturals 2=rank)
    (r3 : s.naturals 3=w) (r7 : s.naturals 7=1) (r17 : s.naturals 17=base)
    (b : 32 ≤ base) :
    let z := (step code)^[4] s
    z.pc=entry+23 ∧ z.status=.running ∧ z.naturals 2=rank+1 ∧ z.naturals 10=0 ∧
      z.naturals (base+rank)=w ∧
      (∀ j, j ≠ 2 → j ≠ 9 → j ≠ 10 → j ≠ base+rank → z.naturals j=s.naturals j) ∧
      z.fields=s.fields ∧ z.fieldSpace=s.fieldSpace ∧ z.fieldOps=s.fieldOps := by
  classical
  have f19 : code[entry+19]?=some (.natAdd 9 17 2) := fetch 19 (by decide)
  have f20 : code[entry+20]?=some (.natStore 9 3) := fetch 20 (by decide)
  have f21 : code[entry+21]?=some (.natAdd 2 2 7) := fetch 21 (by decide)
  have f22 : code[entry+22]?=some (.natConst 10 0) := fetch 22 (by decide)
  simp [step,Function.iterate_succ_apply',nextNat,pc,live,f19,f20,f21,f22,r2,r3,r7,r17,
    show base+rank ≠ 2 by omega, show base+rank ≠ 10 by omega, show 2 ≠ base+rank by omega,
    show 7 ≠ base+rank by omega, show 3 ≠ base+rank by omega,
    show entry+19+1=entry+20 by omega, show entry+20+1=entry+21 by omega,
    show entry+21+1=entry+22 by omega, show entry+22+1=entry+23 by omega]
  intro j h2 h9 h10 hst
  simp [Function.update_of_ne h2, Function.update_of_ne h9, Function.update_of_ne h10,
    Function.update_of_ne hst]

private theorem b1_row_step_setup {F : Type*} [Field F] (code : Program)
    (entry degreeReg d i : ℕ) (s : State F)
    (fetch : ∀ j < 76, code[entry+j]? = (b1SerializeCode entry degreeReg)[j]?)
    (pc : s.pc=entry+9) (live : s.status=.running) (r0 : s.naturals 0=i)
    (r5 : s.naturals 5=d*2) (r6 : s.naturals 6=0) (degree : s.naturals degreeReg=d)
    (reg : 18 ≤ degreeReg) (id : i<d) :
    let z := (step code)^[4] s
    z.pc=entry+13 ∧ z.status=.running ∧ z.naturals 3=d ∧ z.naturals 4=i*(d*2)+d ∧
      (∀ j, j ≠ 3 → j ≠ 4 → z.naturals j=s.naturals j) ∧
      z.fields=s.fields ∧ z.fieldSpace=s.fieldSpace ∧ z.fieldOps=s.fieldOps := by
  classical
  have f9 : code[entry+9]?=some (.branchNatLt 0 degreeReg (entry+10) (entry+31)) := fetch 9 (by decide)
  have f10 : code[entry+10]?=some (.natMul 4 0 5) := fetch 10 (by decide)
  have f11 : code[entry+11]?=some (.natAdd 4 4 degreeReg) := fetch 11 (by decide)
  have f12 : code[entry+12]?=some (.natAdd 3 degreeReg 6) := fetch 12 (by decide)
  simp [step,Function.iterate_succ_apply',nextNat,pc,live,f9,f10,f11,f12,r0,r5,r6,degree,id,
    show degreeReg ≠ 4 by omega, show entry+10+1=entry+11 by omega,
    show entry+11+1=entry+12 by omega, show entry+12+1=entry+13 by omega]
  intro j h3 h4
  simp [Function.update_of_ne h3, Function.update_of_ne h4]

/-- One visit to the next physical row. A zero row emits nothing; a nonzero
row appends one staged width and compacts exactly its active coefficients. -/
theorem b1SerializeVisit_executes {F : Type*} [Field F] (code : Program)
    (entry degreeReg d i rank dst w : ℕ) (s : State F)
    (fetch : ∀ j < 76, code[entry+j]? = (b1SerializeCode entry degreeReg)[j]?)
    (pc : s.pc=entry+9) (live : s.status=.running)
    (r0 : s.naturals 0=i) (r1 : s.naturals 1=dst) (r2 : s.naturals 2=rank)
    (r5 : s.naturals 5=d*2) (r6 : s.naturals 6=0) (r7 : s.naturals 7=1)
    (r17 : s.naturals 17=d+32) (rd : s.naturals degreeReg=d)
    (reg : 18 ≤ degreeReg) (id : i<d) (wd : w ≤ d) (hout : dst ≤ i*d)
    (room : d*(d*2) ≤ s.fieldSpace)
    (above : ∀ j, w ≤ j → j<d → s.fields (i*(d*2)+d+j)=0)
    (last : 0<w → s.fields (i*(d*2)+d+(w-1)) ≠ 0) :
    ∃ fuel, let z := (step code)^[fuel] s
      z.pc=entry+9 ∧ z.status=.running ∧
      z.naturals 0=i+1 ∧ z.naturals 1=dst+w ∧ z.naturals 2=rank+(if w=0 then 0 else 1) ∧
      (∀ j, (j=5 ∨ j=6 ∨ j=7 ∨ (17 ≤ j ∧ j ≠ d+32+rank)) → z.naturals j=s.naturals j) ∧
      (0<w → z.naturals (d+32+rank)=w) ∧
      (∀ j, j<w → z.fields (dst+j)=s.fields (i*(d*2)+d+j)) ∧
      (∀ j, (j<dst ∨ dst+w ≤ j) → z.fields j=s.fields j) ∧
      z.fieldSpace=s.fieldSpace ∧ z.fieldOps ≤ s.fieldOps+d := by
  classical
  let src := i*(d*2)+d
  let a := (step code)^[4] s
  have setup := b1_row_step_setup code entry degreeReg d i s fetch pc live r0 r5 r6 rd reg id
  obtain ⟨ap,al,a3,a4,an,af,asp,ao⟩ := setup
  have addr : src+d ≤ s.fieldSpace := by
    have h := Nat.mul_le_mul_right (d*2) (show i+1 ≤ d by omega)
    simp only [Nat.add_mul, one_mul] at h
    dsimp [src]
    omega
  have disj : dst+w ≤ src := by
    have grow := Nat.mul_le_mul_left i (show d ≤ d*2 by omega)
    dsimp [src]
    omega
  have next_scan (j : ℕ) (h : j<6) :
      code[entry+13+j]? = (b1ScanWidthCode (entry+13) (entry+29) (entry+19))[j]? := by
    rw [Nat.add_assoc, fetch (13+j) (by omega)]
    interval_cases j <;> rfl
  let scanFuel := 6*(d-w)+(if w=0 then 1 else 4)
  let b := (step code)^[scanFuel] a
  have scanner : b.pc=(if w=0 then entry+29 else entry+19) ∧ b.status=.running ∧
      b.naturals 3=w ∧ (∀ j, j ≠ 3 → j ≠ 9 → b.naturals j=a.naturals j) ∧
      b.fields=a.fields ∧ b.fieldSpace=a.fieldSpace ∧ b.fieldOps ≤ a.fieldOps+d := by
    apply b1ScanWidth_executes code (entry+13) (entry+29) (entry+19) src d w a next_scan
    · exact ap
    · exact al
    · exact a3
    · exact a4
    · exact (an 6 (by decide) (by decide)).trans r6
    · exact (an 7 (by decide) (by decide)).trans r7
    · exact wd
    · rw [asp]; exact addr
    · intro j lo hi; rw [af]; exact above j lo hi
    · intro h; rw [af]; exact last h
  obtain ⟨bp,bl,b3,bn,bf,bsp,bo⟩ := scanner
  have bframe (j : ℕ) (h3 : j ≠ 3) (h4 : j ≠ 4) (h9 : j ≠ 9) : b.naturals j=s.naturals j :=
    (bn j h3 h9).trans (an j h3 h4)
  have b7 := (bframe 7 (by decide) (by decide) (by decide)).trans r7
  have b0 := (bframe 0 (by decide) (by decide) (by decide)).trans r0
  have b1 := (bframe 1 (by decide) (by decide) (by decide)).trans r1
  have b2 := (bframe 2 (by decide) (by decide) (by decide)).trans r2
  have b17 := (bframe 17 (by decide) (by decide) (by decide)).trans r17
  by_cases wz : w=0
  · have endPc : b.pc=entry+29 := by simpa [wz] using bp
    have z := b1_serialize_skip code entry degreeReg i b fetch endPc bl b0 b7
    refine ⟨(4+scanFuel)+2,?_⟩
    dsimp only
    rw [b1_advance_split code s (4+scanFuel) 2, b1_advance_split code s 4 scanFuel]
    change _ at z
    obtain ⟨zp,zl,z0,zn,zf,zsp,zo⟩ := z
    refine ⟨zp,zl,z0,?_,?_,?_,?_,?_,?_,zsp.trans (bsp.trans asp),?_⟩
    · rw [wz, Nat.add_zero]; exact (zn 1 (by decide)).trans b1
    · rw [if_pos wz, Nat.add_zero]; exact (zn 2 (by decide)).trans b2
    · intro j h; exact (zn j (by omega)).trans (bframe j (by omega) (by omega) (by omega))
    · omega
    · omega
    · intro j _; exact congrFun (zf.trans (bf.trans af)) j
    · rw [zo,←ao]; exact bo
  · have endPc : b.pc=entry+19 := by simpa [wz] using bp
    let c := (step code)^[4] b
    have stage := b1_stage_width code entry degreeReg (d+32) rank w b fetch endPc bl b2 b3 b7 b17 (by omega)
    obtain ⟨cp,cl,c2,c10,cw,cn,cf,csp,co⟩ := stage
    have cframe (j : ℕ) (hne : j ≠ d+32+rank) (h2 : j ≠ 2) (h9 : j ≠ 9) (h10 : j ≠ 10) :
        c.naturals j=b.naturals j := cn j h2 h9 h10 hne
    have next_copy (j : ℕ) (h : j<6) :
        code[entry+23+j]? = (b1MoveRowCode (entry+23) (entry+29))[j]? := by
      rw [Nat.add_assoc, fetch (23+j) (by omega)]
      interval_cases j <;> rfl
    let copyFuel := 6*w+1
    let e := (step code)^[copyFuel] c
    have copier := b1MoveRow_executes code (entry+23) (entry+29) src dst w 0 w c next_copy cp cl
      (by rw [cframe 1 (by omega) (by decide) (by decide) (by decide), b1, Nat.add_zero])
      (by rw [cframe 3 (by omega) (by decide) (by decide) (by decide), b3])
      (by rw [cframe 4 (by omega) (by decide) (by decide) (by decide), bn 4 (by decide) (by decide), a4])
      (by rw [cframe 7 (by omega) (by decide) (by decide) (by decide), b7])
      c10 (Nat.zero_add _) disj (by rw [csp,bsp,asp]; omega)
    obtain ⟨ep,el,e1,en,ebank,eframe,esp,eo⟩ := copier
    have e0 : e.naturals 0=i := by
      rw [en 0 (by decide) (by decide) (by decide), cframe 0 (by omega) (by decide) (by decide) (by decide), b0]
    have e7 : e.naturals 7=1 := by
      rw [en 7 (by decide) (by decide) (by decide), cframe 7 (by omega) (by decide) (by decide) (by decide), b7]
    have z := b1_serialize_skip code entry degreeReg i e fetch ep el e0 e7
    refine ⟨(((4+scanFuel)+4)+copyFuel)+2,?_⟩
    dsimp only
    rw [b1_advance_split code s (((4+scanFuel)+4)+copyFuel) 2,
      b1_advance_split code s ((4+scanFuel)+4) copyFuel,
      b1_advance_split code s (4+scanFuel) 4,
      b1_advance_split code s 4 scanFuel]
    obtain ⟨zp,zl,z0,zn,zf,zsp,zo⟩ := z
    refine ⟨zp,zl,z0,(zn 1 (by decide)).trans e1,?_,?_,?_,?_,?_,
      zsp.trans (esp.trans (csp.trans (bsp.trans asp))),?_⟩
    · rw [zn 2 (by decide),en 2 (by decide) (by decide) (by decide), c2, if_neg wz]
    · intro j h
      rw [zn j (by omega), en j (by omega) (by omega) (by omega),
        cframe j (by omega) (by omega) (by omega) (by omega),
        bframe j (by omega) (by omega) (by omega)]
    · intro _
      rw [zn _ (by omega), en _ (by omega) (by omega) (by omega), cw]
    · intro j hj
      rw [zf,ebank j (Nat.zero_le _) hj,cf,bf,af]
    · intro j hj
      rw [zf,eframe j (by omega),cf,bf,af]
    · rw [zo,eo,co,←ao]
      exact bo

/-- The natural and field prefixes after inspecting the first `i` matrix rows. -/
def b1BasisTape {F : Type*} (width : ℕ → ℕ) (row : ℕ → ℕ → F) :
    ℕ → List ℕ × List F
  | 0 => ([], [])
  | i+1 =>
    let before := b1BasisTape width row i
    if width i = 0 then before
    else (before.1 ++ [width i],
      before.2 ++ List.ofFn (fun j : Fin (width i) ↦ row i j.val))

private structure B1SerializationAt {F : Type*} (s : State F) (entry degreeReg d i : ℕ)
    (width : ℕ → ℕ) (row : ℕ → ℕ → F) : Prop where
  whereAt : s.pc = entry+9
  live : s.status = .running
  rowIndex : s.naturals 0 = i
  dst : s.naturals 1 = (b1BasisTape width row i).2.length
  rank : s.naturals 2 = (b1BasisTape width row i).1.length
  stride : s.naturals 5 = d*2
  zeroReg : s.naturals 6 = 0
  oneReg : s.naturals 7 = 1
  slot : s.naturals 17 = d+32
  degree : s.naturals degreeReg = d
  room : d*(d*2) ≤ s.fieldSpace
  lengths : ∀ j, (h : j<(b1BasisTape width row i).1.length) →
    s.naturals (d+32+j) = (b1BasisTape width row i).1[j]
  written : ∀ j, (h : j<(b1BasisTape width row i).2.length) →
    s.fields j = (b1BasisTape width row i).2[j]
  unread : ∀ k, i ≤ k → k<d → ∀ j<d,
    s.fields (k*(d*2)+d+j) = row k j

private theorem b1BasisTape_length {F : Type*} (width : ℕ → ℕ) (row : ℕ → ℕ → F)
    (d i : ℕ) (id : i ≤ d) (bounds : ∀ k<d, width k ≤ d) :
    (b1BasisTape width row i).1.length ≤ i ∧ (b1BasisTape width row i).2.length ≤ i*d := by
  induction i with
  | zero => simp [b1BasisTape]
  | succ i ih =>
    obtain ⟨n,f⟩ := ih (by omega)
    have w := bounds i (by omega)
    by_cases z : width i=0
    · simp [b1BasisTape, z, Nat.succ_mul]
      omega
    · simp [b1BasisTape, z, Nat.succ_mul]
      omega

private theorem b1_visit_ready {F : Type*} [Field F] (code : Program)
    (entry degreeReg d i : ℕ) (s : State F) (width : ℕ → ℕ) (row : ℕ → ℕ → F)
    (fetch : ∀ j < 76, code[entry+j]? = (b1SerializeCode entry degreeReg)[j]?)
    (reg : 18 ≤ degreeReg) (regHigh : degreeReg<32) (id : i<d)
    (bounds : ∀ k<d, width k ≤ d)
    (vanish : ∀ k<d, ∀ j, width k ≤ j → j<d → row k j=0)
    (lead : ∀ k<d, 0<width k → row k (width k-1) ≠ 0)
    (atRow : B1SerializationAt s entry degreeReg d i width row) :
    ∃ fuel, let z := (step code)^[fuel] s
      B1SerializationAt z entry degreeReg d (i+1) width row ∧
      z.fieldSpace=s.fieldSpace ∧ z.fieldOps ≤ s.fieldOps+d := by
  classical
  obtain ⟨pc,live,r0,r1,r2,r5,r6,r7,r17,rd,room,nats,fields,read⟩ := atRow
  let oldN := (b1BasisTape width row i).1
  let oldF := (b1BasisTape width row i).2
  let w := width i
  have clen := b1BasisTape_length width row d i (by omega) bounds
  obtain ⟨fuel,h⟩ := b1SerializeVisit_executes code entry degreeReg d i oldN.length oldF.length w s
    fetch pc live r0 r1 r2 r5 r6 r7 r17 rd reg id (bounds i id) clen.2 room
    (by intro j hw hj; rw [read i (by omega) id j hj]; exact vanish i id j hw hj)
    (by intro hw; rw [read i (by omega) id (w-1) (by have := bounds i id; dsimp [w] at *; omega)]; exact lead i id hw)
  obtain ⟨p,l,z0,z1,z2,zn,stored,copied,preserved,space,ops⟩ := h
  refine ⟨fuel,⟨p,l,z0,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,space,ops⟩
  · by_cases wz : width i=0
    · simpa [b1BasisTape,wz,w,oldF] using z1
    · simpa [b1BasisTape,wz,w,oldF] using z1
  · by_cases wz : width i=0
    · simpa [b1BasisTape,wz,w,oldN] using z2
    · simpa [b1BasisTape,wz,w,oldN] using z2
  · exact (zn 5 (Or.inl rfl)).trans r5
  · exact (zn 6 (Or.inr (Or.inl rfl))).trans r6
  · exact (zn 7 (Or.inr (Or.inr (Or.inl rfl)))).trans r7
  · exact (zn 17 (Or.inr (Or.inr (Or.inr ⟨by decide,by omega⟩)))).trans r17
  · exact (zn degreeReg (Or.inr (Or.inr (Or.inr ⟨by omega,by omega⟩)))).trans rd
  · rw [space]; exact room
  · intro j hj
    by_cases wz : width i=0
    · have jold : j<oldN.length := by simpa [b1BasisTape,wz,oldN] using hj
      rw [zn _ (Or.inr (Or.inr (Or.inr ⟨by omega,by omega⟩))),nats j jold]
      simp [b1BasisTape,wz]
    · have jnew : j<oldN.length+1 := by simpa [b1BasisTape,wz,oldN] using hj
      by_cases jold : j<oldN.length
      · rw [zn _ (Or.inr (Or.inr (Or.inr ⟨by omega,by omega⟩))),nats j jold]
        simp [b1BasisTape,wz,List.getElem_append_left jold,oldN]
      · have eq : j=oldN.length := by omega
        subst j
        rw [stored (Nat.pos_of_ne_zero wz)]
        simp [b1BasisTape,wz,w,oldN,List.getElem_append_right]
  · intro j hj
    by_cases wz : width i=0
    · have jold : j<oldF.length := by simpa [b1BasisTape,wz,oldF] using hj
      rw [preserved j (Or.inl jold),fields j jold]
      simp [b1BasisTape,wz]
    · have jnew : j<oldF.length+w := by simpa [b1BasisTape,wz,oldF,w] using hj
      by_cases jold : j<oldF.length
      · rw [preserved j (Or.inl jold),fields j jold]
        simp [b1BasisTape,wz,List.getElem_append_left jold,oldF]
      · have off : j-oldF.length<w := by omega
        have eq : oldF.length+(j-oldF.length)=j := by omega
        have coeff := copied (j-oldF.length) off
        rw [eq,read i (by omega) id _ (by have := bounds i id; dsimp [w] at *; omega)] at coeff
        rw [coeff]
        simp [b1BasisTape,wz,List.getElem_append_right (by omega : oldF.length ≤ j),oldF]
  · intro k ik kd j jd
    have mult : i*d ≤ k*(d*2) := by
      exact (Nat.mul_le_mul_right d (show i ≤ k by omega)).trans
        (Nat.mul_le_mul_left k (show d ≤ d*2 by omega))
    have bound := bounds i id
    have oldBound : oldF.length ≤ i*d := clen.2
    rw [preserved _ (Or.inr (by dsimp [w]; omega)),read k (by omega) kd j jd]

private theorem b1_visit_remaining {F : Type*} [Field F] (code : Program)
    (entry degreeReg d i count : ℕ) (s : State F) (width : ℕ → ℕ) (row : ℕ → ℕ → F)
    (fetch : ∀ j < 76, code[entry+j]? = (b1SerializeCode entry degreeReg)[j]?)
    (reg : 18 ≤ degreeReg) (regHigh : degreeReg<32) (want : i+count=d)
    (bounds : ∀ k<d, width k ≤ d)
    (vanish : ∀ k<d, ∀ j, width k ≤ j → j<d → row k j=0)
    (lead : ∀ k<d, 0<width k → row k (width k-1) ≠ 0)
    (atRow : B1SerializationAt s entry degreeReg d i width row) :
    ∃ fuel, let z := (step code)^[fuel] s
      B1SerializationAt z entry degreeReg d d width row ∧
      z.fieldSpace=s.fieldSpace ∧ z.fieldOps ≤ s.fieldOps+count*d := by
  induction count generalizing i s with
  | zero =>
    have h : i=d := by omega
    exact ⟨0, by simpa [h] using atRow⟩
  | succ count ih =>
    obtain ⟨fuel, live, fspace, cost⟩ := b1_visit_ready code entry degreeReg d i s width row
      fetch reg regHigh (by omega) bounds vanish lead atRow
    obtain ⟨fuel', finalLive, finalSpace, finalCost⟩ := ih (i+1) ((step code)^[fuel] s)
      (by omega) live
    refine ⟨fuel+fuel', ?_⟩
    rw [b1_advance_split]
    exact ⟨finalLive,finalSpace.trans fspace,by rw [Nat.succ_mul]; omega⟩



/-- Flush the first fifteen staged widths from high natural registers to
the canonical output prefix, without destroying any address still in use. -/
def b1FixedFlushCode : Program :=
  [.natConst 10 14, .natAdd 3 17 10, .natConst 4 1] ++
  (List.range 13).reverse.flatMap (fun j => [.natLoad (j + 5) 3, .natSub 3 3 4]) ++
  [.natSub 0 3 4, .natLoad 4 3, .natLoad 3 0, .natConst 0 1, .natAdd 0 2 0, .halt]

theorem b1FixedFlushCode_length : b1FixedFlushCode.length = 35 := rfl

private noncomputable abbrev flushAdvance {F : Type*} [Field F] (code : Program)
    (s : State F) (k : ℕ) : State F := (step code)^[k] s

private theorem flushAdvance_add {F : Type*} [Field F] (code : Program) (s : State F)
    (a b : ℕ) : flushAdvance code s (a + b) = flushAdvance code (flushAdvance code s a) b := by
  rw [Nat.add_comm a b]
  exact Function.iterate_add_apply _ b a s

private theorem fixed_pair_fetch_load (code : Program) (entry k : ℕ) (hk : k < 13)
    (fetch : ∀ j < 35, code[entry + j]? = b1FixedFlushCode[j]?) :
    code[entry + (3 + 2 * k)]? = some (.natLoad (17 - k) 3) := by
  rw [fetch _ (by omega)]
  interval_cases k <;> rfl

private theorem fixed_pair_fetch_decrement (code : Program) (entry k : ℕ) (hk : k < 13)
    (fetch : ∀ j < 35, code[entry + j]? = b1FixedFlushCode[j]?) :
    code[entry + (3 + 2 * k + 1)]? = some (.natSub 3 3 4) := by
  rw [fetch _ (by omega)]
  interval_cases k <;> rfl

private structure FixedFlushAt {F : Type*} (s : State F) (entry B k : ℕ)
    (init : State F) : Prop where
  pc : s.pc = entry + (3 + 2 * k)
  live : s.status = .running
  source : s.naturals 3 = B + 14 - k
  one : s.naturals 4 = 1
  written : ∀ a, 15 - k ≤ a → a < 15 → s.naturals (3 + a) = init.naturals (B + a)
  naturalFrame : ∀ j, j = 1 ∨ j = 2 ∨ 18 ≤ j → s.naturals j = init.naturals j
  fields : s.fields = init.fields
  ops : s.fieldOps = init.fieldOps
  space : s.fieldSpace = init.fieldSpace

private theorem fixedFlushPair {F : Type*} [Field F] (code : Program) (s init : State F)
    (entry B k : ℕ) (hB : 18 ≤ B) (hk : k < 13)
    (fetch : ∀ j < 35, code[entry + j]? = b1FixedFlushCode[j]?)
    (h : FixedFlushAt s entry B k init) :
    FixedFlushAt (flushAdvance code s 2) entry B (k + 1) init := by
  let t := flushAdvance code s 2
  have plus : (entry + (3 + 2 * k)) + 1 = entry + (3 + 2 * k + 1) := by omega
  have target : (entry + (3 + 2 * k + 1)) + 1 = entry + (3 + 2 * (k + 1)) := by omega
  have nd : (17 - k) ≠ 3 := by omega
  have ne : (17 - k) ≠ 4 := by omega
  have no3 : 3 ≠ (17 - k) := nd.symm
  have no4 : 4 ≠ (17 - k) := ne.symm
  have next : B + 14 - k - 1 = B + 14 - (k + 1) := by omega
  have stepEq :
      t = {s with
        pc := entry + (3 + 2 * (k + 1))
        naturals := Function.update (Function.update s.naturals (17 - k)
          (init.naturals (B + (14 - k)))) 3 (B + 14 - (k + 1))} := by
    have sourceEq : B + 14 - k = B + (14 - k) := by omega
    have value : s.naturals (B + (14 - k)) = init.naturals (B + (14 - k)) :=
      h.naturalFrame _ (Or.inr (Or.inr (by omega)))
    have f0 := fixed_pair_fetch_load code entry k hk fetch
    have f1 := fixed_pair_fetch_decrement code entry k hk fetch
    simp only [t, flushAdvance, Function.iterate_succ_apply', Function.iterate_zero_apply,
      step, h.live, ne_self_iff_false, if_false, h.pc, f0, nextNat, plus, f1]
    have count : 2 * k + 2 = 2 * (k + 1) := by omega
    have dec : B + (14 - k) - 1 = B + 13 - k := by omega
    simp [Function.update_of_ne no3, Function.update_of_ne no4, h.one, h.source,
      value, sourceEq, target, next, Nat.add_assoc, Nat.sub_sub, count, dec]
  have frame (j : ℕ) (j3 : j ≠ 3) (jd : j ≠ 17 - k) :
      t.naturals j = s.naturals j := by
    simp [stepEq, Function.update_of_ne j3, Function.update_of_ne jd]
  change FixedFlushAt t entry B (k + 1) init
  refine ⟨by simp [stepEq], by simp [stepEq, h.live], by simp [stepEq],
    (frame 4 (by decide) no4).trans h.one, ?_, ?_, ?_, ?_, ?_⟩
  · intro a lower upper
    by_cases ha : a = 14 - k
    · subst a
      have dest : 3 + (14 - k) = 17 - k := by omega
      simp [dest, stepEq, Function.update_of_ne nd]
    · exact (frame (3 + a) (by omega) (by omega)).trans (h.written a (by omega) upper)
  · intro j keep
    exact (frame j (by omega) (by omega)).trans (h.naturalFrame j keep)
  · simp [stepEq, h.fields]
  · simp [stepEq, h.ops]
  · simp [stepEq, h.space]

private theorem fixedFlushPairs {F : Type*} [Field F] (code : Program) (s init : State F)
    (entry B : ℕ) (hB : 18 ≤ B)
    (fetch : ∀ j < 35, code[entry + j]? = b1FixedFlushCode[j]?)
    (h : FixedFlushAt s entry B 0 init) :
    ∀ k ≤ 13, FixedFlushAt (flushAdvance code s (2 * k)) entry B k init := by
  intro k hk
  induction k with
  | zero => exact h
  | succ k ih =>
    have result := fixedFlushPair code _ init entry B k hB (by omega) fetch (ih (by omega))
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, flushAdvance_add]
    exact result

set_option maxHeartbeats 850000 in
/-- At the end of the width-metadata flush, the actual physical output
prefix contains the rank followed by the widths. The serializer is halted,
and the field layer has the same data and counters as at entry. -/
theorem b1FixedFlush_executes {F : Type*} [Field F] (code : Program) (s : State F)
    (entry B r length : ℕ) (hB : 18 ≤ B)
    (fetch : ∀ j < 35, code[entry + j]? = b1FixedFlushCode[j]?)
    (pc : s.pc = entry) (live : s.status = .running)
    (base : s.naturals 17 = B) (rank : s.naturals 2 = r)
    (width : s.naturals 1 = length) (room : length ≤ s.fieldSpace) :
    let z := (step code)^[35] s
    z.status = .done ∧ z.naturals 0 = r + 1 ∧ z.naturals 2 = r ∧ z.naturals 1 = length ∧
      (∀ i < 15, z.naturals (3 + i) = s.naturals (B + i)) ∧
      (∀ j, 18 ≤ j → z.naturals j = s.naturals j) ∧
      z.fields = s.fields ∧ z.fieldOps = s.fieldOps ∧ z.fieldSpace = s.fieldSpace := by
  have f0 : code[entry]? = some (.natConst 10 14) := by simpa [b1FixedFlushCode] using fetch 0 (by decide)
  have f1 : code[entry + 1]? = some (.natAdd 3 17 10) := fetch 1 (by decide)
  have f2 : code[entry + 2]? = some (.natConst 4 1) := fetch 2 (by decide)
  let u := flushAdvance code s 3
  have init : FixedFlushAt u entry B 0 s := by
    have setup : u = {s with
        pc := entry + 3
        naturals := Function.update (Function.update
          (Function.update s.naturals 10 14) 3 (B + 14)) 4 1} := by
      simp [u, flushAdvance, Function.iterate_succ_apply', step, live, pc, f0, f1, f2,
        nextNat, base, Nat.add_assoc]
    refine ⟨by simp [setup], by simp [setup, live], by simp [setup], by simp [setup],
      by omega, ?_, by simp [setup], by simp [setup], by simp [setup]⟩
    intro j hj
    simp [setup, Function.update_of_ne (by omega : j ≠ 4),
      Function.update_of_ne (by omega : j ≠ 3), Function.update_of_ne (by omega : j ≠ 10)]
  let v := flushAdvance code u 26
  have out : FixedFlushAt v entry B 13 s := fixedFlushPairs code u s entry B hB fetch init 13 le_rfl
  have f29 : code[entry + 29]? = some (.natSub 0 3 4) := fetch 29 (by decide)
  have f30 : code[entry + 30]? = some (.natLoad 4 3) := fetch 30 (by decide)
  have f31 : code[entry + 31]? = some (.natLoad 3 0) := fetch 31 (by decide)
  have f32 : code[entry + 32]? = some (.natConst 0 1) := fetch 32 (by decide)
  have f33 : code[entry + 33]? = some (.natAdd 0 2 0) := fetch 33 (by decide)
  have f34 : code[entry + 34]? = some .halt := fetch 34 (by decide)
  have vp : v.pc = entry + 29 := out.pc
  have v3 : v.naturals 3 = B + 1 := out.source.trans (by omega)
  have v1 : v.naturals 1 = length := (out.naturalFrame 1 (by decide)).trans width
  have v2 : v.naturals 2 = r := (out.naturalFrame 2 (by decide)).trans rank
  have vB : v.naturals B = s.naturals B := out.naturalFrame _ (by omega)
  have vB1 : v.naturals (B + 1) = s.naturals (B + 1) := out.naturalFrame _ (by omega)
  let q := flushAdvance code v 3
  have qEq : q = {v with
      pc := entry + 32
      naturals := Function.update (Function.update (Function.update v.naturals 0 B)
        4 (s.naturals (B + 1))) 3 (s.naturals B)} := by
    simp [q, flushAdvance, Function.iterate_succ_apply', step, out.live, vp,
      f29, f30, f31, nextNat, v3, out.one, vB, vB1,
      Function.update_of_ne (show B ≠ 4 by omega),
      Function.update_of_ne (show B ≠ 0 by omega),
      Function.update_of_ne (show B + 1 ≠ 0 by omega), Nat.add_assoc]
  let z := flushAdvance code q 3
  have zEq : z = {q with
      pc := entry + 34
      status := .done
      naturals := Function.update q.naturals 0 (r + 1)} := by
    have mem : max v.fieldSpace length = v.fieldSpace := max_eq_left (out.space.symm ▸ room)
    simp [z, flushAdvance, Function.iterate_succ_apply', step, nextNat, qEq,
      out.live, v1, v2, mem, f32, f33, f34, Nat.add_assoc, Function.update_idem]
  have total : (step code)^[35] s = z := by
    calc
      _ = flushAdvance code u 32 := flushAdvance_add code s 3 32
      _ = flushAdvance code v 6 := flushAdvance_add code u 26 6
      _ = _ := flushAdvance_add code v 3 3
  have tailNat (j : ℕ) (j0 : j ≠ 0) (j3 : j ≠ 3) (j4 : j ≠ 4) :
      z.naturals j = v.naturals j := by
    simp [zEq, qEq, Function.update_of_ne j0, Function.update_of_ne j3, Function.update_of_ne j4]
  dsimp only
  rw [total]
  refine ⟨by simp [zEq], by simp [zEq],
    (tailNat 2 (by decide) (by decide) (by decide)).trans v2,
    (tailNat 1 (by decide) (by decide) (by decide)).trans v1,
    ?_, ?_, by simp [zEq, qEq, out.fields], by simp [zEq, qEq, out.ops],
    by simp [zEq, qEq, out.space]⟩
  · intro i hi
    by_cases i0 : i = 0
    · subst i; simp [zEq, qEq]
    by_cases i1 : i = 1
    · subst i; simp [zEq, qEq]
    exact (tailNat (3 + i) (by omega) (by omega) (by omega)).trans (out.written i (by omega) hi)
  · intro j hj
    exact (tailNat j (by omega) (by omega) (by omega)).trans (out.naturalFrame j (by omega))




/-- The shared fixed flush is the literal suffix of the complete output program. -/
theorem b1SerializeCode_fixedTail (entry degreeReg : ℕ) :
    (b1SerializeCode entry degreeReg).drop 41 = b1FixedFlushCode := rfl

theorem b1SerializeCode_fixedTail_fetch (code : Program) (entry degreeReg : ℕ)
    (fetch : ∀ j < 76, code[entry + j]? = (b1SerializeCode entry degreeReg)[j]?) :
    ∀ j < 35, code[entry + 41 + j]? = b1FixedFlushCode[j]? := by
  intro j hj
  rw [Nat.add_assoc, fetch (41 + j) (by omega), ← List.getElem?_drop, b1SerializeCode_fixedTail]


private theorem b1_serialize_init {F : Type*} [Field F] (code : Program)
    (entry degreeReg d : ℕ) (s : State F) (width : ℕ → ℕ) (row : ℕ → ℕ → F)
    (fetch : ∀ j < 76, code[entry+j]? = (b1SerializeCode entry degreeReg)[j]?)
    (pc : s.pc=entry) (live : s.status=.running) (degree : s.naturals degreeReg=d)
    (reg : 18 ≤ degreeReg) (room : d*(d*2) ≤ s.fieldSpace)
    (read : ∀ k<d, ∀ j<d, s.fields (k*(d*2)+d+j)=row k j) :
    let z := (step code)^[9] s
    B1SerializationAt z entry degreeReg d 0 width row ∧
      z.fieldSpace=s.fieldSpace ∧ z.fieldOps=s.fieldOps := by
  classical
  have f0 : code[entry]?=some (.natConst 6 0) := by simpa [b1SerializeCode] using fetch 0 (by decide)
  have f1 : code[entry+1]?=some (.natConst 7 1) := fetch 1 (by decide)
  have f2 : code[entry+2]?=some (.natConst 8 2) := fetch 2 (by decide)
  have f3 : code[entry+3]?=some (.natConst 10 32) := fetch 3 (by decide)
  have f4 : code[entry+4]?=some (.natAdd 17 degreeReg 10) := fetch 4 (by decide)
  have f5 : code[entry+5]?=some (.natConst 0 0) := fetch 5 (by decide)
  have f6 : code[entry+6]?=some (.natConst 1 0) := fetch 6 (by decide)
  have f7 : code[entry+7]?=some (.natConst 2 0) := fetch 7 (by decide)
  have f8 : code[entry+8]?=some (.natMul 5 degreeReg 8) := fetch 8 (by decide)
  simp [B1SerializationAt, b1BasisTape, step, Function.iterate_succ_apply', nextNat, live, pc,
    f0,f1,f2,f3,f4,f5,f6,f7,f8,degree,room,
    show degreeReg ≠ 0 by omega, show degreeReg ≠ 1 by omega, show degreeReg ≠ 2 by omega,
    show degreeReg ≠ 5 by omega, show degreeReg ≠ 6 by omega, show degreeReg ≠ 7 by omega,
    show degreeReg ≠ 8 by omega, show degreeReg ≠ 10 by omega, show degreeReg ≠ 17 by omega,
    show entry+1+1=entry+2 by omega, show entry+2+1=entry+3 by omega,
    show entry+3+1=entry+4 by omega, show entry+4+1=entry+5 by omega,
    show entry+5+1=entry+6 by omega, show entry+6+1=entry+7 by omega,
    show entry+7+1=entry+8 by omega, show entry+8+1=entry+9 by omega]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, room, ?_, ?_, ?_⟩
  all_goals simp [Function.update_of_ne, b1BasisTape, degree,live,
    show degreeReg ≠ 0 by omega, show degreeReg ≠ 1 by omega, show degreeReg ≠ 2 by omega,
    show degreeReg ≠ 5 by omega, show degreeReg ≠ 6 by omega, show degreeReg ≠ 7 by omega,
    show degreeReg ≠ 8 by omega, show degreeReg ≠ 10 by omega, show degreeReg ≠ 17 by omega]
  exact read

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
/-- Actual Berlekamp serialization. At most one field zero test is made per
coefficient. Field-space usage is unchanged, including at the final halt. -/
theorem b1Serialize_executes {F : Type*} [Field F] (code : Program)
    (entry degreeReg d : ℕ) (s : State F) (width : ℕ → ℕ) (row : ℕ → ℕ → F)
    (fetch : ∀ j < 76, code[entry+j]? = (b1SerializeCode entry degreeReg)[j]?)
    (pc : s.pc=entry) (live : s.status=.running) (degree : s.naturals degreeReg=d)
    (reg : 18 ≤ degreeReg) (regHigh : degreeReg<32) (room : d*(d*2) ≤ s.fieldSpace)
    (read : ∀ k<d, ∀ j<d, s.fields (k*(d*2)+d+j)=row k j)
    (bounds : ∀ k<d, width k ≤ d)
    (vanish : ∀ k<d, ∀ j, width k ≤ j → j<d → row k j=0)
    (lead : ∀ k<d, 0<width k → row k (width k-1) ≠ 0) :
    ∃ fuel, let z := (step code)^[fuel] s
      z.status=.done ∧
      readOutput z =
        ⟨(b1BasisTape width row d).1.length :: (b1BasisTape width row d).1,
          (b1BasisTape width row d).2⟩ ∧
      z.fieldSpace=s.fieldSpace ∧ z.fieldOps ≤ s.fieldOps+d*d := by
  classical
  let a := (step code)^[9] s
  obtain ⟨arel,aspace,aops⟩ := b1_serialize_init code entry degreeReg d s width row
    fetch pc live degree reg room read
  obtain ⟨iterate, bready, bspace, bops⟩ :=
    b1_visit_remaining code entry degreeReg d 0 d a width row fetch reg regHigh
      (Nat.zero_add _) bounds vanish lead arel
  let b := (step code)^[iterate] a
  obtain ⟨bp,blive,b0,b1,b2,_,_,b7,b17,bd,_,bn,bf,_⟩ := bready
  let c := step code b
  have f9 : code[entry+9]?=some (.branchNatLt 0 degreeReg (entry+10) (entry+31)) := fetch 9 (by decide)
  change b.pc=entry+9 at bp
  change b.status=.running at blive
  change b.naturals 0=d at b0
  change b.naturals degreeReg=d at bd
  have ceq : c={b with pc:=entry+31} := by simp [c,step,f9,bp,blive,b0,bd]
  let ns := (b1BasisTape width row d).1
  let fs := (b1BasisTape width row d).2
  let hfuel := 3+(7*(ns.length-15)+1)
  let e := (step code)^[hfuel] c
  have limit := b1BasisTape_length width row d d (Nat.le_refl _) bounds
  have rankBound : ns.length ≤ d := limit.1
  have fieldsBound : fs.length ≤ d*d := limit.2
  have high := b1SerializeHighWidths_executes code entry degreeReg (d+32) ns.length c fetch
    (by rw [ceq]) (by rw [ceq]; exact blive) (by rw [ceq]; exact b2)
    (by rw [ceq]; exact b7) (by rw [ceq]; exact b17) (by omega)
  obtain ⟨ep,el,en,ew,ef,eo,es⟩ := high
  have mem : fs.length ≤ e.fieldSpace := by
    rw [es,ceq,bspace,aspace]
    have h := Nat.mul_le_mul_left d (show d ≤ d*2 by omega)
    exact fieldsBound.trans (h.trans room)
  have final := b1FixedFlush_executes code e (entry+41) (d+32) ns.length fs.length (by omega)
    (b1SerializeCode_fixedTail_fetch code entry degreeReg fetch) ep el
    (by rw [en 17 (by omega),ceq]; exact b17)
    (by rw [en 2 (by omega),ceq]; exact b2)
    (by rw [en 1 (by omega),ceq]; exact b1) mem
  generalize hz : (step code)^[35] e = z at final
  obtain ⟨zl,z0,z2,z1,zw,zh,zf,zo,zs⟩ := final
  have zwidth (j : ℕ) (hj : j<ns.length) : z.naturals (j+3)=ns[j] := by
    by_cases low : j<15
    · rw [show j+3=3+j by omega, zw j low, en _ (by omega), ceq]
      exact bn j hj
    · rw [zh _ (by omega),ew j (by omega) hj,ceq]
      exact bn j hj
  let total := (((9+iterate)+1)+hfuel)+35
  have joined : (step code)^[total] s = z := by
    dsimp only [total]
    rw [b1_advance_split code s (((9+iterate)+1)+hfuel) 35,
      b1_advance_split code s ((9+iterate)+1) hfuel,
      b1_advance_split code s (9+iterate) 1,
      b1_advance_split code s 9 iterate]
    exact hz
  refine ⟨total,?_⟩
  dsimp only
  rw [joined]
  refine ⟨zl,?_,?_,?_⟩
  · change readOutput z = ⟨ns.length :: ns, fs⟩
    unfold readOutput
    rw [Output.mk.injEq]
    constructor
    · apply List.ext_getElem
      · simp only [List.length_ofFn,z0,List.length_cons,Nat.add_comm]
      · intro j hj h
        rw [List.getElem_ofFn]
        cases j with
        | zero => exact z2
        | succ j =>
          have jlt : j<ns.length := by simp only [List.length_cons] at h; omega
          change z.naturals (j+3)=ns[j]
          exact zwidth j jlt
    · apply List.ext_getElem
      · simp only [List.length_ofFn,z1]
      · intro j hj h
        rw [List.getElem_ofFn]
        change z.fields j=fs[j]
        rw [zf,ef,ceq]
        exact bf j h
  · rw [zs,es,ceq,bspace,aspace]
  · rw [zo,eo,ceq]
    exact aops ▸ bops



open Polynomial ANTLocal.Computation

noncomputable def b1WidthOf {F : Type*} [Field F] {d : ℕ} (read : Fin d → Fin d → F)
    (i : ℕ) : ℕ := by
  classical
  exact if hi : i<d then
    if read ⟨i,hi⟩=0 then 0 else (b1RowPolynomial (read ⟨i,hi⟩)).natDegree+1
  else 0

def b1RowsValue {F : Type*} [Zero F] {d : ℕ} (read : Fin d → Fin d → F)
    (i j : ℕ) : F :=
  if hi : i<d then if hj : j<d then read ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0

theorem b1RowPolynomial_nonzero {F : Type*} [Field F] {d : ℕ} {v : Fin d → F}
    (hv : v ≠ 0) : b1RowPolynomial v ≠ 0 := by
  intro hz
  apply hv
  funext j
  rw [← b1RowPolynomial_coeff v j, hz]
  rfl

theorem b1WidthOf_properties {F : Type*} [Field F] {d : ℕ}
    (read : Fin d → Fin d → F) :
    (∀ k<d, b1WidthOf read k ≤ d) ∧
    (∀ k<d, ∀ j, b1WidthOf read k ≤ j → j<d → b1RowsValue read k j = 0) ∧
    (∀ k<d, 0<b1WidthOf read k → b1RowsValue read k (b1WidthOf read k-1) ≠ 0) := by
  classical
  have degree_le (v : Fin d → F) (hv : v ≠ 0) : (b1RowPolynomial v).natDegree+1 ≤ d := by
    have h := b1RowPolynomial_degree v
    rw [Polynomial.degree_eq_natDegree (b1RowPolynomial_nonzero hv)] at h
    exact Nat.succ_le_of_lt (WithBot.coe_lt_coe.mp h)
  constructor
  · intro k hk
    simp only [b1WidthOf, dif_pos hk]
    split
    · omega
    · exact degree_le _ ‹_›
  constructor
  · intro k hk j hw hj
    simp only [b1WidthOf, dif_pos hk] at hw
    simp only [b1RowsValue, dif_pos hk, dif_pos hj]
    split at hw
    · simp_all
    · rw [← b1RowPolynomial_coeff (read ⟨k,hk⟩) ⟨j,hj⟩]
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      change (b1RowPolynomial (read ⟨k,hk⟩)).natDegree < j
      omega
  · intro k hk h0
    let v := read ⟨k,hk⟩
    have hv : v ≠ 0 := by
      intro h
      have width : b1WidthOf read k=0 := by simp [b1WidthOf,hk,v] at h ⊢; exact h
      omega
    have w : b1WidthOf read k=(b1RowPolynomial v).natDegree+1 := by
      simpa [b1WidthOf,hk,v] using hv
    have hj : (b1RowPolynomial v).natDegree<d := by have := degree_le v hv; omega
    rw [w]
    simp only [Nat.add_sub_cancel]
    rw [b1RowsValue,dif_pos hk,dif_pos hj]
    change v ⟨(b1RowPolynomial v).natDegree,hj⟩ ≠ 0
    rw [← b1RowPolynomial_coeff v ⟨(b1RowPolynomial v).natDegree,hj⟩]
    rw [Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr (b1RowPolynomial_nonzero hv)

open scoped Classical in
theorem b1BasisTape_as_list {F : Type*} [Field F] {d : ℕ} (read : Fin d → Fin d → F) :
    let rows := (List.ofFn read).filter (fun v ↦ decide (v ≠ 0))
    b1BasisTape (b1WidthOf read) (b1RowsValue read) d =
      (rows.map (fun v ↦ (b1RowPolynomial v).natDegree+1),
        (rows.map (fun v ↦ polynomialCoefficients (b1RowPolynomial v))).flatten) := by
  classical
  let takenRows : (i : ℕ) → i≤d → List (Fin d → F) :=
    fun i hi ↦ (List.ofFn (fun j : Fin i ↦ read ⟨j.val, Nat.lt_of_lt_of_le j.isLt hi⟩)).filter
      (fun v ↦ decide (v ≠ 0))
  have inductionResult (i : ℕ) (hi : i≤d) :
      b1BasisTape (b1WidthOf read) (b1RowsValue read) i =
        ((takenRows i hi).map (fun v ↦ (b1RowPolynomial v).natDegree+1),
          ((takenRows i hi).map (fun v ↦ polynomialCoefficients (b1RowPolynomial v))).flatten) := by
    induction i with
    | zero => simp [takenRows, b1BasisTape]
    | succ i ih =>
      have hid : i<d := by omega
      let v := read ⟨i,hid⟩
      have pref : takenRows (i+1) hi =
          takenRows i (by omega) ++ ([v].filter (fun x ↦ decide (x ≠ 0))) := by
        dsimp only [takenRows]
        rw [List.ofFn_succ_last, List.filter_append]
        rfl
      by_cases hv : v=0
      · have hwidth : b1WidthOf read i=0 := by simp [b1WidthOf,hid,show read ⟨i,hid⟩=0 from hv]
        simp [b1BasisTape,hwidth,pref,hv,ih (by omega)]
      · have hwidth : b1WidthOf read i=(b1RowPolynomial v).natDegree+1 := by
          simp [b1WidthOf,hid,show read ⟨i,hid⟩≠0 from hv,v]
        have widthNz : b1WidthOf read i≠0 := by omega
        have tape :
            List.ofFn (fun j : Fin (b1WidthOf read i) ↦ b1RowsValue read i j.val) =
              polynomialCoefficients (b1RowPolynomial v) := by
          unfold polynomialCoefficients
          apply List.ext_getElem
          · simp [hwidth]
          · intro j jl _
            rw [List.getElem_ofFn, List.getElem_ofFn]
            have jwidth : j<b1WidthOf read i := by simpa only [List.length_ofFn] using jl
            have jd := Nat.lt_of_lt_of_le jwidth ((b1WidthOf_properties read).1 i hid)
            simp only [b1RowsValue, dif_pos hid, dif_pos jd]
            exact (b1RowPolynomial_coeff v ⟨j,jd⟩).symm
        rw [b1BasisTape, if_neg widthNz, tape, hwidth, pref, ih (by omega)]
        simp [hv]
  simpa [takenRows] using inductionResult d (Nat.le_refl d)

/-- Ordered, duplicate-free Gaussian rows with their canonical polynomial
encoding are the exact output proposition of the Berlekamp algorithm. -/
theorem b1BasisOutput_of_row_list {F : Type*} [Field F] [Fintype F] {f : F[X]}
    (hf : f.Monic) (rows : List (Fin f.natDegree → F))
    (hind : LinearIndependent F rows.get)
    (hs : Submodule.span F (Set.range rows.get) = LinearMap.ker (matrixQ f).vecMulLinear) :
    BasisOutput f
      ⟨rows.length :: rows.map (fun v ↦ (b1RowPolynomial v).natDegree+1),
        (rows.map (fun v ↦ polynomialCoefficients (b1RowPolynomial v))).flatten⟩ := by
  have hNat : (List.ofFn fun i ↦ (b1RowPolynomial (rows.get i)).natDegree+1) =
      rows.map (fun v ↦ (b1RowPolynomial v).natDegree+1) := by
    calc
      _ = (List.ofFn rows.get).map (fun v ↦ (b1RowPolynomial v).natDegree+1) :=
        List.map_ofFn.symm
      _ = _ := by rw [List.ofFn_get]
  have hField : (List.ofFn fun i ↦ b1RowPolynomial (rows.get i)) =
      rows.map b1RowPolynomial := by
    calc
      _ = (List.ofFn rows.get).map b1RowPolynomial := List.map_ofFn.symm
      _ = _ := by rw [List.ofFn_get]
  apply b1BasisOutput_of_rows hf rows.get hind hs
  · simpa only [hNat]
  · simp [hField, Function.comp_def]


end ANTLocal.Ch20.Berlekamp.GaussianMachine
end

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.B1Machine
open Polynomial ANTLocal.Computation FieldRAM GaussianMachine GaussianElimination

universe b1v

def b1SerializeTail : Program := b1SerializeCode 359 18

theorem b1_serialized_result : FinishesB1.{b1v} b1SerializeTail := by
  classical
  intro F _ _ f mf hd
  dsimp only
  intro s pc live degree room data
  let d := f.natDegree
  let Q := matrixQ f
  let code := b1Prefix b1SerializeTail
  let read (i j : Fin d) := s.fields (enc (d+d) i.val (d+j.val))
  have twice : d*2=d+d := by omega
  have reads : ∀ i<d,∀ j<d, s.fields (i*(d*2)+d+j)=b1RowsValue read i j := by
    intro i hi j hj
    simp [b1RowsValue,hi,hj,read,enc,twice,Nat.add_assoc]
  have fetchAll : ∀ j<76,code[359+j]?=(b1SerializeCode 359 18)[j]? := by
    intro j _
    exact tailFetch b1SerializeTail j
  obtain ⟨bounds,vanish,lead⟩ := b1WidthOf_properties read
  obtain ⟨n,finished,out,space,ops⟩ := b1Serialize_executes code 359 18 d s
    (b1WidthOf read) (b1RowsValue read) fetchAll pc live degree (by decide) (by decide)
    (by rwa [twice]) reads bounds vanish lead
  have linked : ((List.ofFn read).filter (fun v ↦ decide (v ≠ 0))) = gaussianRowList Q :=
    gaussianRowList_of_reduced_rows Q read (fun i j => data i.val i.isLt (d+j.val) (by omega))
  have kernel := gaussianRowList_basis Q
  refine ⟨n,finished,?_,space,ops⟩
  rw [out,b1BasisTape_as_list read,linked]
  simpa only [List.length_map] using b1BasisOutput_of_row_list mf (gaussianRowList Q) kernel.1 kernel.2

/-- The only program used by the public B1 theorem, including the linear case. -/
def b1Code : Program := b1Program (b1Prefix b1SerializeTail)

theorem b1_complete : B1Result.{b1v} b1Code :=
  b1_from_serializer b1SerializeTail b1_serialized_result (fun _ _ _ f hf hd =>
    b1LinearBasisOutput (f:=f) hf hd)

end ANTLocal.Ch20.Berlekamp.B1Machine
end

@[expose] public section
open Polynomial ANTLocal.Computation

namespace ANTLocal.Ch20.Berlekamp

theorem b1_finite_program :
    ∃ (code : FieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F], ∀ f : F[X],
        f.Monic → Squarefree f → 0 < f.natDegree →
        ∃ out : FieldRAM.Output F, BasisOutput f out ∧
          FieldRAM.ComputesWithWorkspace code (polynomialInput [Fintype.card F] [f]) out
            (C*(f.natDegree^3+f.natDegree^2*Nat.size (Fintype.card F)))
            (C*(f.natDegree+1)^2) := by
  exact ⟨B1Machine.b1Code, 32, by decide, B1Machine.b1_complete⟩

theorem b1_running_time_actual :
    ∃ (code : FieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F], ∀ f : F[X],
        f.Monic → Squarefree f → 0 < f.natDegree →
        ∃ out : FieldRAM.Output F, BasisOutput f out ∧
          FieldRAM.ComputesWithWorkspace code (polynomialInput [Fintype.card F] [f]) out
            (C*(f.natDegree^3+f.natDegree^2*Nat.size (Fintype.card F)))
            (C*(f.natDegree+1)^2) :=
  b1_finite_program

end ANTLocal.Ch20.Berlekamp
end
