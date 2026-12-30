/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_5.ch1_sec1_5_2_remark_1_13.Many.Algebra

namespace ColumnProgram
open Matrix Exercise1_22
variable {m n k b w : ℕ} {A : Tab m n}

def matchesAt (i : Fin m) (v : Fin i.val → ℚ) (A : Tab m n) (j : Fin n) :=
  (∑ r, v r * (A (r.castLE i.isLt.le) j : ℚ)) = A i j

lemma match_iff (i : Fin m) (v : Fin i.val → ℚ) (A : Tab m n) (k : ℕ) :
    (∀ j : Fin n, j.val < k → matchesAt i v A j) ↔
      v ᵥ* ((rat (cut A k)).submatrix (Fin.castLE i.isLt.le) id) = rat (cut A k) i := by
  constructor
  · intro h; funext j
    by_cases e : j.val < k
    · simpa [matchesAt,rat,cut,vecMul,dotProduct,e] using h j e
    · simp [rat,cut,vecMul,dotProduct,e]
  · intro h j e
    simpa [matchesAt,rat,cut,vecMul,dotProduct,e] using congrFun h j

lemma backward {z : Trace m n} (hr : Runs A k z) (i : Fin m) (v : Fin i.val → ℚ)
    (e : ∀ j : Fin n, j.val < k → matchesAt i v z.out j) :
    ∀ j : Fin n, j.val < k → matchesAt i v A j := by
  rw [match_iff] at e ⊢
  have r : Reach (rat (cut A k)) (rat (cut z.out k)) := by
    rw [hr.exact,hr.legal.cut_eq]
    exact hr.legal.reach _
  obtain ⟨W,hW⟩ := change r (reach_self _)
  rw [← hW, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
  simp only [Matrix.submatrix_id_id,← Matrix.vecMul_vecMul,e]
  rfl

lemma matches_unique (h : m ≤ n) (i : Fin m) (a : Tri h A i.val) :
    ∃! v, ∀ j : Fin n, j.val < i.val → matchesAt i v A j := by
  let hn := i.isLt.le.trans h
  let M := corner A i.isLt.le hn
  let y := fun j : Fin i.val => (A i (j.castLE hn) : ℚ)
  have hu : IsUnit M := pivot_unit h a _ _
  obtain ⟨v,hv⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr hu y
  refine ⟨v,fun j hj => congrFun hv ⟨j.val,hj⟩,?_⟩
  intro x hx
  apply Matrix.vecMul_injective_iff_isUnit.mpr hu
  exact (show x ᵥ* M = y from funext fun j => hx (j.castLE hn) j.isLt).trans hv.symm

lemma some_difference (ha : (rat A).rank = m) (i : Fin m) (v : Fin i.val → ℚ) :
    ∃ j, ¬ matchesAt i v A j := by
  by_contra! hall
  have hs : Function.Surjective (rat A).mulVecLin := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    simpa [Matrix.rank] using ha
  obtain ⟨y,hy⟩ := hs (Pi.single i 1)
  change rat A *ᵥ y = Pi.single i 1 at hy
  have h : v ᵥ* ((rat A).submatrix (Fin.castLE i.isLt.le) id) = rat A i := funext hall
  have hzero : (rat A).submatrix (Fin.castLE i.isLt.le) id *ᵥ y = 0 := by
    funext j
    have ne : j.castLE i.isLt.le ≠ i := Fin.ne_of_val_ne j.isLt.ne
    exact (congrFun hy _).trans (Pi.single_eq_of_ne ne _)
  have hone : rat A i ⬝ᵥ y = 1 := (congrFun hy i).trans (Pi.single_eq_same ..)
  have e := Matrix.dotProduct_mulVec v ((rat A).submatrix (Fin.castLE i.isLt.le) id) y
  rw [hzero,dotProduct_zero,h,hone] at e
  contradiction

def exchange (A : Tab m n) (j c : Fin n) :=
  if j = c then stop A else one A (.swap j c)

lemma exchange_eq (A : Tab m n) (j c : Fin n) :
    (exchange A j c).out = step A (.swap j c) := by
  unfold exchange
  split
  next e => subst c; ext; simp [stop]
  · rfl

def probe (h : m ≤ n) (A : Tab m n) (j c : Fin n) :=
  eliminate h (exchange A j c).out j (min m j.val)

def succeeds (j : Fin n) (B : Tab m n) : Bool :=
  if e : j.val < m then decide (B ⟨j.val,e⟩ j ≠ 0) else true

def mid (m b : ℕ) := b + m * growth b
def probeLimit (m n w b : ℕ) := C m n w + m*(fuel b*(2*C m n w))

lemma probe_spec (h : m ≤ n) (j c : Fin n) (jc : j ≤ c)
    (ht : Tri h A j.val) (hs : Small A b) (hw : mid m b ≤ w) :
    let B := (exchange A j c).out
    let z := probe h A j c
    Runs B (j.val+1) z ∧ Tri h z.out j.val ∧
    (∀ r : Fin m, r.val < j.val → z.out r j = 0) ∧
    Small z.out (mid m b) ∧ z.cost ≤ probeLimit m n w b := by
  have htri : Tri h (exchange A j c).out j.val := by
    rw [exchange_eq]
    have e (r : Fin m) (s : Fin n) (hs : s.val < j.val) : step A (.swap j c) r s = A r s := by
      rw [swap_at,Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne hs.ne)
        (Fin.ne_of_val_ne (lt_of_lt_of_le hs (show j.val ≤ c.val from jc)).ne)]
    intro r er
    exact ⟨lt_of_lt_of_eq (ht r er).1 (e _ _ er).symm,
      fun s u v => (e _ _ v).trans ((ht r er).2 s u v)⟩
  have hsmall : Small (exchange A j c).out b := by rw [exchange_eq]; exact swap_small hs j c
  have hm : b + min m j.val * growth b ≤ mid m b :=
    Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ (min_le_left ..))
  obtain ⟨hr,tri,zero,_,small,cost⟩ := eliminate_spec h j htri (min m j.val)
    (min_le_left ..) (min_le_right ..) hsmall (hm.trans hw)
  exact ⟨hr,tri,fun r er => zero r (lt_min r.isLt er),small.mono hm,
    cost.trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ (min_le_left ..)))⟩

theorem candidate (h : m ≤ n) (j : Fin n) (ht : Tri h A j.val)
    (hs : Small A b) (ha : (rat A).rank = m) :
    ∃ c : Fin n, j ≤ c ∧ succeeds j (probe h A j c).out = true := by
  by_cases e : j.val < m
  · let i : Fin m := ⟨j.val,e⟩
    obtain ⟨v,hv,unique⟩ := matches_unique h i ht
    obtain ⟨c,hc⟩ := some_difference ha i v
    have jc : j ≤ c := le_of_not_gt fun lt => hc (hv c lt)
    obtain ⟨hr,tri,zero,_,_⟩ := probe_spec h j c jc ht hs le_rfl
    let z := probe h A j c
    refine ⟨c,jc,?_⟩
    simp only [succeeds,dif_pos e,decide_eq_true_eq]
    intro hz
    obtain ⟨u,hu,_⟩ := matches_unique h i tri
    have back := backward hr i u (by
      intro d ed
      by_cases g : d = j
      · subst d
        have he (r : Fin i.val) : z.out (r.castLE i.isLt.le) j = 0 := zero _ r.isLt
        change z.out i j = 0 at hz
        change matchesAt i u z.out j
        simp [matchesAt,he,hz]
      · exact hu d (show d.val < j.val by have := Fin.val_ne_of_ne g; omega))
    rw [exchange_eq] at back
    have uv : u = v := by
      apply unique
      intro d ed
      have ed' : d < j := ed
      simpa [matchesAt,Equiv.swap_apply_of_ne_of_ne ed'.ne (ed'.trans_le jc).ne] using
        back d (Nat.lt_succ_of_lt ed')
    subst u
    exact hc (by simpa [matchesAt] using back j (Nat.lt_succ_self _))
  · exact ⟨j,le_rfl,by simp [succeeds,e]⟩

end ColumnProgram
