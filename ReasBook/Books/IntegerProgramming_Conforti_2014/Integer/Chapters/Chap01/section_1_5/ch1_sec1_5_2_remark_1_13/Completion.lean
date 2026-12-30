/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_5.ch1_sec1_5_2_remark_1_13.GeneralSize

/-! Bound a unimodular change of columns and its inverse by completing
the input with coordinate rows. This size argument does not require
bounds on an arbitrary choice of a basis for the kernel. -/
namespace GeneralHermite
open Matrix EncodingSize Polynomial Finset Exercise1_22
open ChapterOneCheck ChapterOneCheck.LP ChapterOneCheck.LP.IntegerSystem
variable {m n : ℕ}

lemma extra_row (A : Mat m n) (ha : A.rank = m) (h : m < n) :
    ∃ B : Mat (m+1) n, B.rank = m+1 ∧ B.submatrix Fin.castSucc id = A ∧
      rationalMatrix B ≤ rationalMatrix A + 3*n := by
  let e : Fin n → Fin n → ℚ := fun j => Pi.single j 1
  let W := Submodule.span ℚ (Set.range A.row)
  have hw : Module.finrank ℚ W = m := by rwa [Matrix.rank_eq_finrank_span_row] at ha
  have hex : ∃ j, e j ∉ W := by
    by_contra! hall
    have top : W = ⊤ := by
      apply eq_top_iff.mpr
      intro x _
      have hx : (∑ j, x j • e j) = x := by
        funext k
        simp [e,Finset.sum_apply,Pi.single_apply]
      exact hx ▸ W.sum_mem (fun j _ => W.smul_mem (x j) (hall j))
    rw [top] at hw
    simp at hw
    omega
  obtain ⟨j,hj⟩ := hex
  let B : Mat (m+1) n := Fin.snoc A.row (e j)
  have hr : LinearIndependent ℚ A.row := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    simpa [Matrix.rank_eq_finrank_span_row] using ha.symm
  have hb : LinearIndependent ℚ B.row := (linearIndependent_finSnoc).mpr ⟨hr,hj⟩
  refine ⟨B,by simpa using hb.rank_matrix,?_,?_⟩
  · ext i k
    simp [B,Matrix.row]
  · have he : rationalVector (e j) ≤ 3*n := by
      calc
        _ ≤ ∑ _ : Fin n, 3 := by
          apply sum_le_sum
          intro k _
          unfold e
          rw [Pi.single_apply]
          split <;> decide
        _ = _ := by simp [mul_comm]
    rw [rationalMatrix,Fin.sum_univ_castSucc]
    simpa [B,Matrix.row] using Nat.add_le_add (le_refl (rationalMatrix A)) he

lemma drop_last {H : Mat (m+1) n} (hh : H.IsColumnHermiteNormalForm) :
    (H.submatrix Fin.castSucc id).IsColumnHermiteNormalForm := by
  have h := hh.shape
  obtain ⟨r,rfl,hz,ht,hp,hr⟩ := hh
  have eq : m+1+r = m+(1+r) := by omega
  refine ⟨1+r,eq,?_,?_,?_,?_⟩
  · ext i j
    let k := (finCongr eq).symm (finSumFinEquiv (Sum.inr j))
    change H i.castSucc k = 0
    have hk : i.val < k.val := by change i.val < m+j.val; omega
    by_cases e : k.val < m+1
    · exact ht (i := i.castSucc) (j := ⟨k.val,e⟩)
        (show i.castSucc < ⟨k.val,e⟩ from hk)
    · let l : Fin r := ⟨k.val-(m+1),by omega⟩
      have hl : k = Fin.natAdd (m+1) l := by
        apply Fin.ext
        change k.val = m+1+(k.val-(m+1))
        omega
      rw [hl]
      exact congrArg (fun M => M i.castSucc l) hz
  · intro i j h
    exact ht (i := i.castSucc) (j := j.castSucc) h
  · intro i
    exact hp i.castSucc
  · intro i j h
    exact hr i.castSucc j.castSucc h

lemma unique_size {A B U : Mat n n} (ha : A.rank = n) (he : A * U = B)
    {p : Polynomial ℕ} (hp : Short p) {t : ℕ}
    (hn : n ≤ t) (hA : rationalMatrix A ≤ t) (hB : rationalMatrix B ≤ t) :
    rationalMatrix U ≤ t * p.eval t := by
  have hs : Function.Surjective A.mulVecLin := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    simpa [Matrix.rank] using ha
  have hi : Function.Injective A.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.mulVec_surjective_iff_isUnit.mp hs)
  have col (j) : rationalVector (Uᵀ j) ≤ p.eval t := by
    let s : System n := ⟨n,A,Bᵀ j⟩
    have fit : Fits s t := ⟨hn,hn,
      fun i k => (entry (A i) k).trans ((ChapterOneCheck.row A i).trans hA),
      fun i => (entry (B i) j).trans ((ChapterOneCheck.row B i).trans hB)⟩
    have h : A *ᵥ Uᵀ j = Bᵀ j := funext fun i => congrArg (fun M => M i j) he
    obtain ⟨x,hx,hb⟩ := hp s fit ⟨rv (Uᵀ j),lift_eq s _ h⟩
    rw [← hi (show A *ᵥ x = A *ᵥ Uᵀ j from hx.trans h.symm)]
    exact hb
  rw [rationalMatrix_eq_sum_entries,sum_comm]
  calc
    _ ≤ ∑ _ : Fin n, p.eval t := sum_le_sum fun j _ => col j
    _ = n * p.eval t := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hn

abbrev ZMat (n : ℕ) := Matrix (Fin n) (Fin n) ℤ
def image (U : ZMat n) : Mat n n := U.map (Int.castRingHom ℚ)

def Changes (A : Mat m n) (b : ℕ) :=
  ∃ U V : ZMat n, U*V = 1 ∧ V*U = 1 ∧ (A * image U).IsColumnHermiteNormalForm ∧
    rationalMatrix (image U) ≤ b ∧ rationalMatrix (image V) ≤ b

lemma square_changes :
    ∃ p : Polynomial ℕ, ∀ {n t : ℕ} (A : Mat n n), A.rank = n → n ≤ t →
      rationalMatrix A ≤ t → Changes A (p.eval t) := by
  obtain ⟨p,hp⟩ := short
  obtain ⟨q,hq⟩ := output_size
  refine ⟨(X+q)*p.comp (X+q),?_⟩
  intro n t A ha hn hA
  obtain ⟨U,hd,hh⟩ := Matrix.exists_unimodular_columnHermiteNormalForm_of_rank_eq A ha
  obtain ⟨V,hu,hv⟩ := (Matrix.isUnit_det_iff_exists_int_inverse U).mp hd
  let H := A * image U
  have hr : Reach A H := by
    obtain ⟨ops,hops,ho⟩ := (Matrix.isUnit_det_iff_column_product U).mp hd
    exact ⟨ops,hops,by rw [← ho]; rfl⟩
  have hH : rationalMatrix H ≤ q.eval t := (hq A H ha hr hh).trans (poly_mono q hA)
  have eq : H * image V = A := by
    unfold H image
    rw [Matrix.mul_assoc,← Matrix.map_mul,hu]
    simp
  have rank : H.rank = n := by
    have e := Matrix.rank_mul_le_left H (image V)
    rw [eq,ha] at e
    exact le_antisymm (Matrix.rank_le_width H) e
  simp only [eval_mul,eval_comp,eval_add,eval_X]
  refine ⟨U,V,hu,hv,hh,?_,?_⟩
  · exact unique_size ha (show A * image U = H from rfl) hp (by omega) (by omega) (by omega)
  · exact unique_size rank eq hp (by omega) (by omega) (by omega)

/-- Complete one row at a time and discard only rows that were added.
At most 3n extra entry bits are charged per coordinate row. -/
lemma rectangular_changes :
    ∃ p : Polynomial ℕ, ∀ {m n t : ℕ} (A : Mat m n), A.rank = m → n ≤ t →
      rationalMatrix A + (n-m)*(3*n) ≤ t → Changes A (p.eval t) := by
  obtain ⟨p,hp⟩ := square_changes
  refine ⟨p,?_⟩
  intro m n t A ha hn bound
  have le : m ≤ n := ha ▸ Matrix.rank_le_width A
  induction le using Nat.decreasingInduction with
  | self => exact hp A ha hn (by omega)
  | of_succ k hk ih =>
    obtain ⟨B,hb,he,hsize⟩ := extra_row A ha hk
    have cost : rationalMatrix B + (n-(k+1))*(3*n) ≤ t := by
      rw [show n-k = (n-(k+1))+1 by omega,add_mul,one_mul] at bound
      omega
    obtain ⟨U,V,h₁,h₂,hh,hu,hv⟩ := ih B hb cost
    have e : (B * image U).submatrix Fin.castSucc id = A * image U := by
      rw [← he]; rfl
    exact ⟨U,V,h₁,h₂,e ▸ drop_last hh,hu,hv⟩

/-- For nonempty full-row-rank inputs the encoding size alone bounds
both changes. Zero rows need no operations and hence no dense output. -/
theorem changes_size :
    ∃ p : Polynomial ℕ, ∀ {m n : ℕ} (A : Mat m n), A.rank = m →
      (m = 0 ∧ A.IsColumnHermiteNormalForm) ∨ Changes A (p.eval (rationalMatrix A)) := by
  obtain ⟨p,hp⟩ := rectangular_changes
  refine ⟨p.comp (X+X*(3*X)),?_⟩
  intro m n A ha
  by_cases h : m = 0
  · subst m
    exact .inl ⟨rfl,Matrix.isColumnHermiteNormalForm_finZero A⟩
  · have hn := (dimension _).trans (ChapterOneCheck.row A ⟨0,Nat.pos_of_ne_zero h⟩)
    simp only [eval_comp,eval_add,eval_mul,eval_ofNat,eval_X]
    exact .inr (hp A ha (by omega)
      (Nat.add_le_add le_rfl (Nat.mul_le_mul ((Nat.sub_le _ _).trans hn) (Nat.mul_le_mul_left _ hn))))

end GeneralHermite
