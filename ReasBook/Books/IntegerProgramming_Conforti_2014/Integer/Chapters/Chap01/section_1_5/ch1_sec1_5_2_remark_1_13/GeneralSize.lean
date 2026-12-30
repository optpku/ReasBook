/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_5.ch1_sec1_5_2_remark_1_13
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_7.ch1_sec1_7_exercise_1_22
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_7.ch1_sec1_7_exercise_1_12.IntegerPoint

/-! A size bound for every full-row-rank rational input in Remark 1.13.
For each coordinate axis a short solution to A x = eᵢ yields a small
positive multiple of that axis in the column lattice. Triangularity
bounds the pivot by this multiple. The original row denominators control
the denominators of all entries of the reduced form. -/
namespace GeneralHermite
open Matrix EncodingSize Polynomial Finset Exercise1_22
open ChapterOneCheck ChapterOneCheck.LP ChapterOneCheck.LP.IntegerSystem

variable {m n : ℕ}
abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℚ

lemma den_size (v : Fin n → ℚ) : (D v).size ≤ rationalVector v + 1 := by
  have hd : D v ∣ ∏ i, (v i).den :=
    Finset.lcm_dvd fun j hj => Finset.dvd_prod_of_mem (fun k => (v k).den) hj
  have aux (s : Finset (Fin n)) :
      (∏ i ∈ s, (v i).den).size ≤ (∑ i ∈ s, rational (v i)) + 1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi]
      apply (RowHermite.mul_bits ..).trans
      unfold rational at *
      omega
  exact (Nat.size_le_size (Nat.le_of_dvd (prod_pos fun i _ => (v i).den_pos) hd)).trans
    (aux univ)

lemma shape {H : Mat m n} (h : m ≤ n) (hh : H.IsColumnHermiteNormalForm) (i : Fin m) :
    0 < H i (i.castLE h) ∧ (∀ j : Fin n, i.val < j.val → H i j = 0) ∧
    ∀ j, 0 ≤ H i j ∧ H i j ≤ H i (i.castLE h) := by
  obtain ⟨r,rfl,hz,ht,hp,hr⟩ := hh
  have above (j : Fin (m+r)) (hj : i.val < j.val) : H i j = 0 := by
    by_cases e : j.val < m
    · exact ht (i := i) (j := ⟨j.val,e⟩) (show i < ⟨j.val,e⟩ from hj)
    · let k : Fin r := ⟨j.val-m,by omega⟩
      have he : j = Fin.natAdd m k := by
        apply Fin.ext
        change j.val = m + (j.val-m)
        omega
      rw [he]
      exact congrArg (fun M => M i k) hz
  have pos : 0 < H i (i.castLE h) := hp i
  refine ⟨pos,above,?_⟩
  intro j
  rcases lt_trichotomy j (i.castLE h) with l|e|g
  · have hl : j.val < i.val := l
    obtain ⟨a,b⟩ := hr i ⟨j.val,by omega⟩ hl
    exact ⟨a,b.le⟩
  · rw [e]; exact ⟨pos.le,le_rfl⟩
  · rw [above j g]; exact ⟨le_rfl,pos.le⟩

lemma axis {H : Mat m n} (hh : H.IsColumnHermiteNormalForm)
    (i : Fin m) (d : ℕ) (hd : 0 < d) (z : Fin n → ℤ)
    (he : H *ᵥ IntegerSystem.cast z = (d:ℚ) • Pi.single i 1) :
    H i (i.castLE hh.shape) ≤ (d:ℚ) := by
  let f := fun k : Fin m => k.castLE hh.shape
  have step (k : Fin m) (zero : ∀ j : Fin m, j < k → z (f j) = 0) :
      H k (f k) * z (f k) = (d:ℚ) * ((Pi.single i 1) : Fin m → ℚ) k := by
    have e := congrFun he k
    simp only [mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,IntegerSystem.cast] at e
    rw [Finset.sum_eq_single (f k)] at e
    · exact e
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with lt|gt
      · have l : j.val < k.val := lt
        rw [show z j = 0 from zero ⟨j.val,by omega⟩ l]
        simp
      · rw [(shape hh.shape hh k).2.1 j gt,zero_mul]
    · simp
  have prior (k : Fin m) (hk : k < i) : z (f k) = 0 := by
    induction k using WellFoundedLT.induction with
    | ind k ih =>
      have e := step k fun j hj => ih j hj (hj.trans hk)
      rw [Pi.single_eq_of_ne hk.ne,mul_zero] at e
      exact_mod_cast (mul_eq_zero.mp e).resolve_left (shape hh.shape hh k).1.ne'
  have e := step i prior
  rw [Pi.single_eq_same,mul_one] at e
  have hp : 0 < H i (f i) := (shape hh.shape hh i).1
  have hz : 0 < (z (f i):ℚ) :=
    pos_of_mul_pos_right (e.symm ▸ Nat.cast_pos.mpr hd) hp.le
  have h1 : (1:ℚ) ≤ z (f i) := by
    have hz' : 0 < z (f i) := by exact_mod_cast hz
    exact_mod_cast (show 1 ≤ z (f i) by omega)
  exact (le_mul_of_one_le_right hp.le h1).trans e.le

lemma lattice_axis {A H : Mat m n} (ha : A.rank = m) (hr : Reach A H)
    (i : Fin m) {p : Polynomial ℕ} (hp : Short p) :
    ∃ d : ℕ, 0 < d ∧ d.size ≤ p.eval (rationalMatrix A+3)+1 ∧
      ∃ z : Fin n → ℤ, H *ᵥ IntegerSystem.cast z = (d:ℚ) • Pi.single i 1 := by
  let e : Fin m → ℚ := Pi.single i 1
  have hs : Function.Surjective A.mulVecLin := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    simpa [Matrix.rank] using ha
  obtain ⟨y,hy⟩ := hs e
  let s : System n := ⟨m,A,e⟩
  have hn : n ≤ rationalMatrix A := (dimension (A i)).trans (ChapterOneCheck.row A i)
  have hm : m ≤ n := by simpa [ha] using Matrix.rank_le_card_width A
  have fit : Fits s (rationalMatrix A+3) := by
    refine ⟨by change m ≤ _; omega,by omega,?_,?_⟩
    · exact fun j k => (entry (A j) k).trans ((ChapterOneCheck.row A j).trans (Nat.le_add_right _ 3))
    · intro j
      change rational (((Pi.single i 1) : Fin m → ℚ) j) ≤ _
      rw [Pi.single_apply]
      split <;> exact le_trans (by decide : _ ≤ 3) (by omega)
  obtain ⟨x,hx,hb⟩ := hp s fit ⟨rv y,lift_eq s y hy⟩
  refine ⟨D x,den_pos x,(den_size x).trans (Nat.add_le_add hb le_rfl),?_⟩
  obtain ⟨W,hw⟩ := change hr (show Reach A A from ⟨[],by simp,by simp⟩)
  refine ⟨W *ᵥ Z x,?_⟩
  change A *ᵥ x = Pi.single i 1 at hx
  have hc : IntegerSystem.cast (W *ᵥ Z x) = W.map (Int.castRingHom ℚ) *ᵥ IntegerSystem.cast (Z x) :=
    funext fun k => RingHom.map_mulVec (Int.castRingHom ℚ) W (Z x) k
  rw [hc,Matrix.mulVec_mulVec,hw,show IntegerSystem.cast (Z x) = (D x:ℚ) • x from
    common_denominator_scaled_vector_eq_smul x,Matrix.mulVec_smul,hx]

lemma row_den {A H : Mat m n} (hr : Reach A H) (i j) :
    (H i j).den ≤ D (A i) := by
  obtain ⟨ops,_,rfl⟩ := hr
  let U := ops.foldl (· * ·) 1
  let q := (A * U.map (Int.castRingHom ℚ)) i j
  let k : ℤ := ∑ l, Z (A i) l * U l j
  have h : (D (A i):ℚ) * q = k := by
    simp only [q,Matrix.mul_apply,Matrix.map_apply,Int.coe_castRingHom,k,Int.cast_sum,
      Int.cast_mul,Finset.mul_sum,scaled,mul_assoc]
  have hd := (den_pos (A i)).ne'
  have e : q = Rat.divInt k (D (A i) : ℤ) := by
    rw [Rat.divInt_eq_div,Int.cast_natCast,eq_div_iff (Nat.cast_ne_zero.mpr hd),mul_comm,h]
  have hdv : (q.den:ℤ) ∣ (D (A i):ℤ) := by rw [e]; apply Rat.den_dvd
  exact Nat.le_of_dvd (den_pos _) (by exact_mod_cast hdv : q.den ∣ D (A i))

lemma num_bound (q : ℚ) (d : ℕ) (hq : 0 ≤ q) (hd : q ≤ (d:ℚ)) :
    q.num.natAbs.size ≤ q.den.size + d.size := by
  apply le_trans _ (RowHermite.mul_bits q.den d)
  apply Nat.size_le_size
  have h : (q.num.natAbs:ℚ) ≤ ((q.den*d:ℕ):ℚ) := by
    rw [Nat.cast_natAbs,Int.cast_abs,← Rat.den_mul_eq_num,abs_of_nonneg
      (mul_nonneg (Nat.cast_nonneg _) hq),Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)
  exact_mod_cast h

/-- No bound on a transformation matrix is assumed. -/
theorem output_size :
    ∃ p : Polynomial ℕ, ∀ {m n : ℕ} (A H : Mat m n), A.rank = m →
      Reach A H → H.IsColumnHermiteNormalForm →
      rationalMatrix H ≤ p.eval (rationalMatrix A) := by
  obtain ⟨p,hp⟩ := short
  refine ⟨X*(X*((X+1+(p.comp (X+3)+1))+(X+1)+1)),?_⟩
  intro m n A H ha hr hh
  by_cases hm : m = 0
  · subst m; simp
  have hn : n ≤ rationalMatrix A := (dimension _).trans
    (ChapterOneCheck.row A ⟨0,Nat.pos_of_ne_zero hm⟩)
  let t := rationalMatrix A
  let w := (t+1+(p.eval (t+3)+1))+(t+1)+1
  have each (i j) : rational (H i j) ≤ w := by
    obtain ⟨d,hd,hsize,z,hz⟩ := lattice_axis ha hr i hp
    have hle := (shape hh.shape hh i).2.2 j
    have he := num_bound _ d hle.1 (hle.2.trans (axis hh i d hd z hz))
    have hden := (Nat.size_le_size (row_den hr i j)).trans (den_size _)
    have hrow := ChapterOneCheck.row A i
    unfold w t rational
    omega
  simp only [eval_mul,eval_add,eval_X,eval_one,eval_ofNat,eval_comp]
  calc
    _ ≤ ∑ _ : Fin m, ∑ _ : Fin n, w :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => each i j
    _ = m * (n * w) := by simp
    _ ≤ t * (t * w) := Nat.mul_le_mul (hh.shape.trans hn) (Nat.mul_le_mul_right _ hn)

/-- The same polynomial controls every completed prefix, uniformly in
the number of rows selected. The original columns are kept. -/
theorem prefix_size :
    ∃ p : Polynomial ℕ, ∀ {k m n : ℕ} (A : Mat m n) (_h : A.rank = m)
      (f : Fin k ↪ Fin m),
      ∃ H, Reach (A.submatrix f id) H ∧ H.IsColumnHermiteNormalForm ∧
        rationalMatrix H ≤ p.eval (rationalMatrix A) := by
  obtain ⟨p,hp⟩ := output_size
  refine ⟨p,?_⟩
  intro k m n A h f
  have hr : LinearIndependent ℚ A.row := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    simpa [Matrix.rank_eq_finrank_span_row] using h.symm
  have hi : LinearIndependent ℚ (A.submatrix f id).row := by
    simpa [Matrix.row, Matrix.submatrix,Function.comp_def] using hr.comp f f.injective
  have ha : (A.submatrix f id).rank = k := by simpa using hi.rank_matrix
  obtain ⟨H,⟨r,hh⟩,_⟩ := exercise_1_22 _ ha
  refine ⟨H,r,hh,(hp _ _ ha r hh).trans (poly_mono p ?_)⟩
  change (∑ i, rationalVector (A (f i))) ≤ ∑ i, rationalVector (A i)
  rw [← Finset.sum_map (f := fun i => rationalVector (A i)) univ f]
  exact sum_le_sum_of_subset (subset_univ _)

end GeneralHermite
