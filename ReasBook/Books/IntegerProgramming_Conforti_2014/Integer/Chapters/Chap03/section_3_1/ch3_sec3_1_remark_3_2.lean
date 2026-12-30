/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_1.ch3_sec3_1_theorem_3_1

open scoped BigOperators Matrix

-- Declarations for this item will be appended below by the statement pipeline.

variable {𝕜 : Type*}

section LinearOrderRing

variable [Ring 𝕜] [LinearOrder 𝕜]

/-- Remark 3.2 (1): one Fourier elimination step introduces one new inequality for each pair of
positive and negative last-column rows. -/
theorem fourier_pair_index_card {m n : ℕ} (A : Matrix (Fin m) (Fin (n + 1)) 𝕜) :
    Fintype.card (FourierPositiveIndex A × FourierNegativeIndex A) =
      Fintype.card (FourierPositiveIndex A) * Fintype.card (FourierNegativeIndex A) := by
  simp

/-- Remark 3.2 (1): the one-step Fourier-Motzkin system is indexed by the new positive-negative
pairs together with the rows whose last coefficient already vanishes. -/
theorem fourier_step_index_card {m n : ℕ} (A : Matrix (Fin m) (Fin (n + 1)) 𝕜) :
    Fintype.card (FourierStepIndex A) =
      Fintype.card (FourierPositiveIndex A) * Fintype.card (FourierNegativeIndex A) +
        Fintype.card (FourierZeroIndex A) := by
  simp

/-- Remark 3.2 (3): the canonical nonnegative row multiplier producing the step row `s`. -/
def fourier_step_row_multiplier
    {m n : ℕ} (A : Matrix (Fin m) (Fin (n + 1)) 𝕜) (s : FourierStepIndex A) : Fin m → 𝕜 :=
  match s with
  | Sum.inl ⟨i, k⟩ =>
      Pi.single i.1 (-A k.1 (Fin.last n)) + Pi.single k.1 (A i.1 (Fin.last n))
  | Sum.inr i =>
      Pi.single i.1 1

end LinearOrderRing

section OrderedRing

variable [Ring 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- Remark 3.2 (3): the canonical multiplier for a step row is componentwise nonnegative. -/
theorem fourier_step_row_multiplier_nonneg
    {m n : ℕ} (A : Matrix (Fin m) (Fin (n + 1)) 𝕜) (s : FourierStepIndex A) :
    0 ≤ fourier_step_row_multiplier A s := by
  rcases s with ⟨i, k⟩ | i
  · have hik : i.1 ≠ k.1 := by
      intro h
      have hk : A i.1 (Fin.last n) < 0 := by simpa [h] using k.2
      exact lt_asymm hk i.2
    intro l
    by_cases hl : l = i.1
    · subst hl
      simp [fourier_step_row_multiplier, hik, le_of_lt (neg_pos.mpr k.2)]
    · by_cases hk : l = k.1
      · subst hk
        simp [fourier_step_row_multiplier, hl, i.2.le]
      · simp [fourier_step_row_multiplier, hl, hk]
  · intro l
    by_cases hl : l = i.1
    · subst hl
      simp [fourier_step_row_multiplier]
    · simp [fourier_step_row_multiplier, Pi.single, hl]

end OrderedRing

section LinearOrderedCommRing

variable [CommRing 𝕜] [LinearOrder 𝕜]

/-- Remark 3.2 (3): the canonical multiplier reproduces the corresponding step row, with zero
coefficient on the eliminated coordinate. -/
theorem fourier_step_row_multiplier_vecMul
    {m n : ℕ} (A : Matrix (Fin m) (Fin (n + 1)) 𝕜) (s : FourierStepIndex A) :
    fourier_step_row_multiplier A s ᵥ* A =
      (Fin.lastCases (0 : 𝕜) (fourier_step_matrix A s) : Fin (n + 1) → 𝕜) := by
  rcases s with ⟨i, k⟩ | i
  · have hwA :
        fourier_step_row_multiplier A (Sum.inl (i, k)) ᵥ* A =
          (-A k.1 (Fin.last n)) • A.row i.1 + A i.1 (Fin.last n) • A.row k.1 := by
      simp [fourier_step_row_multiplier, Matrix.add_vecMul, Matrix.single_vecMul]
    ext j
    refine Fin.lastCases ?_ ?_ j
    · rw [hwA]
      simp [Matrix.row, mul_comm]
    · intro j'
      rw [hwA]
      simp [Matrix.row, fourier_step_matrix, Fin.lastCases_castSucc, sub_eq_add_neg, add_comm]
  · ext j
    refine Fin.lastCases ?_ ?_ j
    · simp [fourier_step_row_multiplier, Fin.lastCases_last, i.2]
    · intro j'
      simp [fourier_step_row_multiplier, fourier_step_matrix, Fin.lastCases_castSucc]

/-- Remark 3.2 (3): evaluating the canonical multiplier on the original right-hand side produces
the step right-hand side. -/
theorem fourier_step_row_multiplier_dot_rhs
    {m n : ℕ} (A : Matrix (Fin m) (Fin (n + 1)) 𝕜) (b : Fin m → 𝕜) (s : FourierStepIndex A) :
    fourier_step_row_multiplier A s ⬝ᵥ b = fourier_step_rhs A b s := by
  rcases s with ⟨i, k⟩ | i
  · calc
      fourier_step_row_multiplier A (Sum.inl (i, k)) ⬝ᵥ b =
          (Pi.single i.1 (-A k.1 (Fin.last n)) + Pi.single k.1 (A i.1 (Fin.last n))) ⬝ᵥ b := by
            rfl
      _ = Pi.single i.1 (-A k.1 (Fin.last n)) ⬝ᵥ b +
            Pi.single k.1 (A i.1 (Fin.last n)) ⬝ᵥ b := by
            rw [add_dotProduct]
      _ = (-A k.1 (Fin.last n)) * b i.1 + A i.1 (Fin.last n) * b k.1 := by
            rw [single_dotProduct, single_dotProduct]
      _ = fourier_step_rhs A b (Sum.inl (i, k)) := by
            simp [fourier_step_rhs, sub_eq_add_neg, add_comm]
  · simp [fourier_step_row_multiplier, fourier_step_rhs]

end LinearOrderedCommRing

namespace Fourier32

/-- The row type changes with the signs in the eliminated column. Its
elements index the actual rows, before any optional redundancy removal. -/
structure System (K : Type) (d : ℕ) where
  I : Type
  [finiteRows : Fintype I]
  A : Matrix I (Fin d) K
  b : I → K

attribute [local instance] System.finiteRows

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def step {d : ℕ} (S : System K (d+1)) : System K d where
  I := FourierStepIndex S.A
  A := fourier_step_matrix S.A
  b := fourier_step_rhs S.A S.b

def eliminate {n : ℕ} : (p : ℕ) → System K (n+p) → System K n
  | 0, S => S
  | p+1, S => eliminate p (step S)

/-- Zero padding restores the eliminated columns in their original order. -/
def pad {n : ℕ} : (p : ℕ) → (Fin n → K) → Fin (n+p) → K
  | 0, a => a
  | p+1, a => Fin.lastCases 0 (pad p a)

private lemma localRow {d : ℕ} (S : System K (d+1)) (j : (step S).I) :
    ∃ w : S.I → K, 0 ≤ w ∧
      w ᵥ* S.A = Fin.lastCases 0 ((step S).A j) ∧ w ⬝ᵥ S.b = (step S).b j := by
  classical
  change FourierStepIndex S.A at j
  rcases j with ⟨i,k⟩|i
  · refine ⟨Pi.single i.val (-S.A k.val (Fin.last d)) +
      Pi.single k.val (S.A i.val (Fin.last d)),?_,?_,?_⟩
    · intro l
      exact add_nonneg (by simp [Pi.single_apply]; split <;> linarith [k.property])
        (by simp [Pi.single_apply]; split <;> linarith [i.property])
    · rw [Matrix.add_vecMul,Matrix.single_vecMul,Matrix.single_vecMul]
      funext l
      cases l using Fin.lastCases <;> simp [step,Matrix.row,fourier_step_matrix] <;> ring
    · simp [step,add_dotProduct,single_dotProduct,fourier_step_rhs]; ring
  · refine ⟨Pi.single i.val 1,?_,?_,?_⟩
    · intro l; simp [Pi.single_apply]; split <;> norm_num
    · rw [Matrix.single_vecMul]
      funext l
      cases l using Fin.lastCases <;> simp [step,Matrix.row,fourier_step_matrix,i.property]
    · simp [step,single_dotProduct,fourier_step_rhs]

/-- Remark 3.2 (ii), (iii). Each row at any stage has one nonnegative
certificate for its zero-padded normal and right-hand side over the original
ordered field. Taking K = ℚ gives rational rows and multipliers throughout. -/
theorem original_row_certificate {n : ℕ} (p : ℕ) (S : System K (n+p))
    (i : (eliminate p S).I) :
    ∃ w : S.I → K, 0 ≤ w ∧
      w ᵥ* S.A = pad p ((eliminate p S).A i) ∧ w ⬝ᵥ S.b = (eliminate p S).b i := by
  classical
  induction p with
  | zero =>
    change S.I at i
    refine ⟨Pi.single i 1,?_,?_,?_⟩
    · intro l; simp [Pi.single_apply]; split <;> norm_num
    · simp [eliminate,pad,Matrix.single_vecMul,Matrix.row]
    · simp [eliminate,single_dotProduct]
  | succ p ih =>
    obtain ⟨v,hv,ha,hb⟩ := ih (step S) i
    choose W hw hA hB using localRow S
    let M : Matrix (step S).I S.I K := W
    refine ⟨v ᵥ* M,fun l => Finset.sum_nonneg (fun j _ =>
      mul_nonneg (show 0 ≤ v j from hv j) (show 0 ≤ M j l from hw j l)),?_,?_⟩
    · rw [Matrix.vecMul_vecMul]
      funext l
      change ∑ j, v j * (W j ᵥ* S.A) l =
        (Fin.lastCases (0 : K) (pad p ((eliminate p (step S)).A i)) : Fin (n+p+1) → K) l
      rw [← ha]
      simp only [hA]
      refine Fin.lastCases ?_ (fun j => ?_) l
      · simp [Fin.lastCases_last]
      · simp only [Fin.lastCases_castSucc]; rfl
    · have h : M *ᵥ S.b = (step S).b := funext hB
      rw [← Matrix.dotProduct_mulVec,h]
      exact hb

omit [IsStrictOrderedRing K] in
private lemma step_card {d : ℕ} (S : System K (d+1)) :
    Fintype.card (step S).I ≤ Fintype.card S.I ^ 2 := by
  let f : FourierStepIndex S.A → S.I × S.I :=
    Sum.elim (fun t => (t.1.val,t.2.val)) (fun i => (i.val,i.val))
  have hinj : Function.Injective f := by
    rintro (⟨i,j⟩|i) (⟨k,l⟩|k) h
    · have h' : (i.val,j.val) = (k.val,l.val) := h
      rw [Subtype.ext (congrArg Prod.fst h' : i.val = k.val),
        Subtype.ext (congrArg Prod.snd h' : j.val = l.val)]
    · have h' : i.val = k.val := congrArg Prod.fst h
      exact (i.property.ne' (h' ▸ k.property)).elim
    · have h' : i.val = k.val := congrArg Prod.fst h
      exact (k.property.ne' (h' ▸ i.property)).elim
    · have h' : i.val = k.val := congrArg Prod.fst h
      rw [Subtype.ext h']
  rw [pow_two,← Fintype.card_prod]
  exact Fintype.card_le_of_injective f hinj

omit [IsStrictOrderedRing K] in
theorem row_count_upper {n : ℕ} (p : ℕ) (S : System K (n+p)) :
    Fintype.card (eliminate p S).I ≤ Fintype.card S.I ^ (2^p) := by
  induction p with
  | zero => simp [eliminate]; exact le_rfl
  | succ p ih =>
    rw [pow_succ',pow_mul]
    exact (ih (step S)).trans (Nat.pow_le_pow_left (step_card S) _)

/-- The rows of all ones double at each step when there are two independent
choices of a negative unit row in each column. -/
private lemma doubling (p : ℕ) (S : System ℚ (0+p)) {α : Type} [Fintype α]
    (pos : α ↪ S.I) (neg : (Fin (0+p) × Bool) ↪ S.I)
    (hp : ∀ i j, S.A (pos i) j = 1)
    (hn : ∀ j b l, S.A (neg (j,b)) l = if l = j then -1 else 0) :
    Fintype.card α * 2^p ≤ Fintype.card (eliminate (n := 0) p S).I := by
  induction p generalizing α with
  | zero => simpa [eliminate] using Fintype.card_le_of_injective pos pos.injective
  | succ p ih =>
    let d := 0+p
    let f : α × Bool → FourierStepIndex S.A := fun t => Sum.inl
      (⟨pos t.1,by rw [hp]; norm_num⟩,⟨neg (Fin.last d,t.2),by rw [hn]; simp [d]⟩)
    have hf : Function.Injective f := by
      rintro ⟨i,b⟩ ⟨j,c⟩ h
      have ha := Sum.inl.inj h
      have he := neg.injective (congrArg (fun z => z.2.val) ha)
      have hb : b = c := congrArg Prod.snd he
      exact Prod.ext (pos.injective (congrArg (fun z => z.1.val) ha)) hb
    let g : Fin d × Bool → FourierStepIndex S.A := fun t => Sum.inr
      ⟨neg (t.1.castSucc,t.2),by rw [hn]; simp [Ne.symm (Fin.castSucc_ne_last _)]⟩
    have hg : Function.Injective g := by
      rintro ⟨i,b⟩ ⟨j,c⟩ h
      have ha := neg.injective (congrArg Subtype.val (Sum.inr.inj h))
      simpa using ha
    have h := ih (step S) (α := α × Bool) ⟨f,hf⟩ ⟨g,hg⟩ (by
      rintro ⟨i,b⟩ j
      simp [step,f,fourier_step_matrix,hp,hn,d]) (by
      intro j b l
      simp [step,g,fourier_step_matrix,hn])
    simpa [eliminate,pow_succ',Nat.mul_assoc] using h

/-- A system with only 2p+1 input rows can produce at least 2^p output
rows. This counts rows produced, with the indexing of Theorem 3.1. -/
theorem exponential_example (p : ℕ) :
    ∃ S : System ℚ (0+p), Fintype.card S.I = 2*p+1 ∧
      2^p ≤ Fintype.card (eliminate (n := 0) p S).I := by
  let S : System ℚ (0+p) :=
    { I := Unit ⊕ (Fin (0+p) × Bool)
      A := fun r j => Sum.elim (fun _ => 1) (fun t => if j = t.1 then -1 else 0) r
      b := fun r => Sum.elim (fun _ => 0) (fun t => if t.2 then 2^t.1.val else 0) r }
  refine ⟨S,by simp [S,Nat.mul_comm,Nat.add_comm],?_⟩
  simpa using doubling p S (α := Unit) ⟨Sum.inl,Sum.inl_injective⟩
    ⟨Sum.inr,Sum.inr_injective⟩ (by intros; rfl) (by intros; rfl)

end Fourier32
