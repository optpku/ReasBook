/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_7.ch1_sec1_7_exercise_1_12.Feasibility

namespace ChapterOneCheck.LP
open Matrix EncodingSize

variable {n : ℕ}

def Sat (s : System n) (x : Fin n → ℝ) := rm s.A *ᵥ x ≤ rv s.b

def stack (s t : System n) : System n :=
  ⟨s.m+t.m, fun i => Fin.append s.A t.A i, Fin.append s.b t.b⟩

def equations (s : System n) := stack s ⟨s.m,-s.A,-s.b⟩

def nonneg (n : ℕ) : System n := ⟨n,-1,0⟩

def rowLe (b : Fin n → ℚ) (δ : ℚ) : System n := ⟨1,fun _ => b,fun _ => δ⟩

def mult (s : Pack) (c : Fin s.n → ℚ) (δ : ℚ) : Pack :=
  ⟨s.sys.m,stack (nonneg s.sys.m) (stack (equations ⟨s.n,s.sys.Aᵀ,c⟩) (rowLe s.sys.b δ))⟩

def opposite (s : Pack) := mult s 0 (-1)

lemma stack_spec (s t : System n) (x : Fin n → ℝ) :
    Sat (stack s t) x ↔ Sat s x ∧ Sat t x := by
  constructor
  · intro h
    constructor
    · intro i
      simpa [stack,rm,rv,mulVec,dotProduct] using h (Fin.castAdd t.m i)
    · intro i
      simpa [stack,rm,rv,mulVec,dotProduct] using h (Fin.natAdd s.m i)
  · rintro ⟨hs,ht⟩ i
    cases i using Fin.addCases with
    | left i => simpa [stack,rm,rv,mulVec,dotProduct] using hs i
    | right i => simpa [stack,rm,rv,mulVec,dotProduct] using ht i

lemma eq_spec (s : System n) (x : Fin n → ℝ) :
    Sat (equations s) x ↔ rm s.A *ᵥ x = rv s.b := by
  have hm : rm (-s.A) = -rm s.A := by ext; simp [rm]
  have hb : rv (-s.b) = -rv s.b := by ext; simp [rv]
  rw [equations, stack_spec]
  simp only [Sat, hm,hb,Matrix.neg_mulVec,neg_le_neg_iff,le_antisymm_iff]

lemma mult_spec (s : Pack) (c : Fin s.n → ℚ) (δ : ℚ) :
    Feas (mult s c δ) ↔ ∃ u : Fin s.sys.m → ℝ,
      0 ≤ u ∧ u ᵥ* rm s.sys.A = rv c ∧ u ⬝ᵥ rv s.sys.b ≤ δ := by
  unfold Feas
  dsimp only [mult]
  apply exists_congr
  intro u
  change Sat (stack _ _) u ↔ _
  rw [stack_spec, stack_spec, eq_spec]
  have h0 : Sat (nonneg s.sys.m) u ↔ 0 ≤ u := by
    have hM : rm (-(1 : Matrix (Fin s.sys.m) (Fin s.sys.m) ℚ)) = -1 := by
      ext i j
      simp [rm,Matrix.one_apply]; split <;> norm_num
    have hV : rv (0 : Fin s.sys.m → ℚ) = 0 := by ext; simp [rv]
    change rm (-(1 : Matrix (Fin s.sys.m) (Fin s.sys.m) ℚ)) *ᵥ u ≤ rv (0 : Fin s.sys.m → ℚ) ↔ _
    rw [hM,hV,Matrix.neg_mulVec, Matrix.one_mulVec, neg_nonpos]
  have h1 : Sat (rowLe s.sys.b δ) u ↔ u ⬝ᵥ rv s.sys.b ≤ δ := by
    rw [dotProduct_comm]
    exact ⟨fun h => h (0 : Fin 1), fun h _ => h⟩
  rw [h0,h1,← Matrix.mulVec_transpose]
  rfl

theorem opposite_spec (s : Pack) : Feas (opposite s) ↔ ¬ Feas s := by
  have hz : rv (0 : Fin s.n → ℚ) = 0 := by ext; simp [rv]
  rw [opposite,mult_spec,hz,Feas,farkas_lemma_linear_inequalities_fin]
  constructor
  · rintro ⟨u,hu,e,hd⟩
    exact ⟨u,hu,e,by norm_num at hd; linarith⟩
  · rintro ⟨u,h⟩
    have hneg := h.negative_rhs
    let k := -(u ⬝ᵥ rv s.sys.b)⁻¹
    have hk : 0 ≤ k := neg_nonneg.mpr (inv_nonpos.mpr hneg.le)
    refine ⟨k • u, smul_nonneg hk h.nonneg, ?_, ?_⟩
    · rw [smul_vecMul, h.annihilates, smul_zero]
    · rw [smul_dotProduct,smul_eq_mul]
      simp [k,hneg.ne]

structure Fits (s : System n) (t : ℕ) : Prop where
  rows : s.m ≤ t
  cols : n ≤ t
  coeff : ∀ i j, rational (s.A i j) ≤ t
  rhs : ∀ i, rational (s.b i) ≤ t

lemma own (s : Pack) : Fits s.sys (extent s) :=
  ⟨size_rows s,size_cols s,size_entry s,size_rhs s⟩

lemma Fits.mono {s : System n} {a b : ℕ} (h : Fits s a) (e : a ≤ b) : Fits s b :=
  ⟨h.rows.trans e, h.cols.trans e, fun i j => (h.coeff i j).trans e,fun i => (h.rhs i).trans e⟩

lemma Fits.stack {s t : System n} {a b : ℕ} (hs : Fits s a) (ht : Fits t b) :
    Fits (stack s t) (a+b) := by
  refine ⟨Nat.add_le_add hs.rows ht.rows,hs.cols.trans (Nat.le_add_right _ _),?_,?_⟩
  · intro i j
    cases i using Fin.addCases with
    | left i => simpa [ChapterOneCheck.LP.stack] using (hs.coeff i j).trans (Nat.le_add_right a b)
    | right i => simpa [ChapterOneCheck.LP.stack] using (ht.coeff i j).trans (Nat.le_add_left b a)
  · intro i
    cases i using Fin.addCases with
    | left i => simpa [ChapterOneCheck.LP.stack] using (hs.rhs i).trans (Nat.le_add_right a b)
    | right i => simpa [ChapterOneCheck.LP.stack] using (ht.rhs i).trans (Nat.le_add_left b a)

lemma Fits.eq {s : System n} {t : ℕ} (h : Fits s t) : Fits (equations s) (t+t) := by
  refine h.stack ⟨h.rows,h.cols,?_,?_⟩
  · intro i j
    simpa using h.coeff i j
  · intro i
    simpa using h.rhs i

lemma Fits.extent_le {s : Pack} {t : ℕ} (h : Fits s.sys t) : extent s ≤ (t+2)^3 := by
  have hh := matrix_bound s.sys.A s.sys.b h.coeff h.rhs
  have hm := h.rows
  have hn := h.cols
  have hb : s.sys.bitsOf ≤ t + (t*(t*t)+t*t) := by
    unfold System.bitsOf
    rw [add_assoc]
    refine Nat.add_le_add ((size_le _).trans hm) (hh.trans ?_)
    gcongr
  unfold extent
  nlinarith [Nat.zero_le (t^2)]

lemma mult_size (s : Pack) (c : Fin s.n → ℚ) (δ : ℚ) {t : ℕ}
    (hs : extent s ≤ t) (hc : ∀ i, rational (c i) ≤ t)
    (hd : rational δ ≤ t) (ht : 3 ≤ t) :
    extent (mult s c δ) ≤ (4*t+2)^3 := by
  have h := (own s).mono hs
  have hz : Fits (nonneg s.sys.m) t := by
    refine ⟨h.rows,h.rows,?_,?_⟩
    · intro i j
      change rational (-((1 : Matrix (Fin s.sys.m) (Fin s.sys.m) ℚ) (show Fin s.sys.m from i) j)) ≤ t
      rw [Matrix.one_apply]
      split <;> apply le_trans _ ht <;> decide
    · intro i
      exact le_trans (by decide : rational 0 ≤ 3) ht
  have he : Fits (⟨s.n,s.sys.Aᵀ,c⟩ : System s.sys.m) t :=
    ⟨h.cols,h.rows,fun i j => h.coeff j i,hc⟩
  have hr : Fits (rowLe s.sys.b δ) t :=
    ⟨by change 1 ≤ t; omega,h.rows,fun _ j => h.rhs j,fun _ => hd⟩
  have hb : Fits (mult s c δ).sys (4*t) :=
    (hz.stack (he.eq.stack hr)).mono (by omega)
  exact Fits.extent_le hb

lemma opposite_size (s : Pack) {t : ℕ} (hs : extent s ≤ t) :
    extent (opposite s) ≤ (4*(t+3)+2)^3 := by
  refine mult_size s _ _ (hs.trans (Nat.le_add_right _ 3)) ?_ ?_ (by omega)
  · intro i
    exact le_trans (by decide : rational 0 ≤ 3) (by omega)
  · exact le_trans (by decide : rational (-1) ≤ 3) (by omega)

end ChapterOneCheck.LP
