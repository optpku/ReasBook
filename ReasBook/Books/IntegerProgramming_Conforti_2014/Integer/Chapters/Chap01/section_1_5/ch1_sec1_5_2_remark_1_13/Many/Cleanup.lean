/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_5.ch1_sec1_5_2_remark_1_13.Many.Insert

namespace ColumnProgram
variable {m n : ℕ} {A : Tab m n} {b t w k : ℕ}

def cleanRow (h : m ≤ n) (A : Tab m n) (i : Fin m) : ℕ → Trace m n
  | 0 => stop A
  | l+1 =>
    let p := cleanRow h A i l
    if e : l < n then join p (trim p.out i (i.castLE h) ⟨l,e⟩) else p

lemma cleanRow_spec (h : m ≤ n) (i : Fin m) (l) (hl : l ≤ i.val) (ik : i.val < k)
    (hs : Small A t) (hc : ∀ s, |A s (i.castLE h)| ≤ 2^b)
    (hd : 0 < A i (i.castLE h)) (hw : t+(b+2) ≤ w) :
    let z := cleanRow h A i l
    Runs A k z ∧
    (∀ s (c : Fin n), l ≤ c.val → z.out s c = A s c) ∧
    (∀ s, A s (i.castLE h) = 0 → ∀ c, z.out s c = A s c) ∧
    (∀ c : Fin n, c.val < l → z.out i c = A i c % A i (i.castLE h)) ∧
    Small z.out (t+(b+2)) ∧ z.cost ≤ (l+1)*C m n w := by
  induction l with
  | zero =>
    rw [zero_add,one_mul]
    exact ⟨idle ..,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ e => by omega,
      hs.mono (by omega),charge_le hs (by omega)⟩
  | succ l ih =>
    obtain ⟨hp,keep,hz,hr,hs',hc'⟩ := ih (by omega)
    let p := cleanRow h A i l
    let a := i.castLE h
    have ha : a.val = i.val := rfl
    have e : l < n := by omega
    let j : Fin n := ⟨l,e⟩
    have ej : j.val = l := rfl
    have hpiv (s) : p.out s a = A s a := keep s a (by omega)
    have hk (s) : p.out s j = A s j := keep s j le_rfl
    have pos : 0 < p.out i a := by rw [hpiv]; exact hd
    have hq : Runs p.out k (trim p.out i a j) :=
      single _ (o := .add a j _) ⟨ik,by omega,Fin.ne_of_val_ne (by omega)⟩
    simp only [cleanRow,dif_pos e]
    refine ⟨hp.join hq,?_,?_,?_,?_,?_⟩
    · intro s c ec
      exact (trim_keep p.out i a j s c (Fin.ne_of_val_ne (by omega))).trans (keep s c (by omega))
    · intro s es c
      change (trim p.out i a j).out s c = _
      have ev : p.out s a = 0 := (hpiv s).trans es
      simp [trim,one_out,ev,show p.out s c = A s c from hz s es c]
    · intro c ec
      by_cases h : c = j
      · subst c
        exact (trim_at p.out i a j).trans (by rw [hk,hpiv])
      · have := Fin.val_ne_of_ne h
        exact (trim_keep p.out i a j i c h).trans (hr c (by omega))
    · intro s c
      by_cases h : c = j
      · subst c
        change |(trim p.out i a j).out s j| ≤ _
        simp only [trim,one_out,add_at,if_true,hk,hpiv]
        exact bump (hs s j) (hc s) ((quotient _ _ hd).trans (by gcongr; apply hs))
      · exact (trim_keep p.out i a j s c h).symm ▸ hs' s c
    · rw [Nat.succ_mul (l+1)]
      exact Nat.add_le_add hc' (trim_cost hs' hw i a j pos)

def clean (h : m ≤ n) (A : Tab m n) : ℕ → Trace m n
  | 0 => stop A
  | l+1 =>
    let p := clean h A l
    if e : l < m then join p (cleanRow h p.out ⟨l,e⟩ l) else p

lemma clean_spec (h : m ≤ n) (l : ℕ) (lm : l ≤ m) (lk : l ≤ k) (ht : Tri h A k)
    (hs : Small A b) (hw : b+l*(b+2) ≤ w) :
    let z := clean h A l
    Runs A k z ∧ Tri h z.out k ∧ Red h z.out l ∧
    (∀ s (c : Fin n), l ≤ c.val → z.out s c = A s c) ∧
    Small z.out (b+l*(b+2)) ∧ z.cost ≤ C m n w + l*((m+1)*C m n w) := by
  induction l with
  | zero =>
    simp only [zero_mul,add_zero]
    exact ⟨idle ..,ht,fun _ e => by omega,fun _ _ _ => rfl,hs,charge_le hs (by simpa using hw)⟩
  | succ l ih =>
    rw [Nat.succ_mul l] at hw
    obtain ⟨hp,tri,red,keep,hsize,hcost⟩ := ih (by omega) (by omega) (by omega)
    let p := clean h A l
    let i : Fin m := ⟨l,lm⟩
    let a := i.castLE h
    have hi : i.val = l := rfl
    have ha : a.val = l := rfl
    have pos : 0 < p.out i a := (tri i lk).1
    have hc (s) : |p.out s a| ≤ 2^b := by rw [show p.out s a = A s a from keep s a le_rfl]; apply hs
    let z := cleanRow h p.out i l
    obtain ⟨hz,hk,he,hr,hs',hc'⟩ := cleanRow_spec h i l le_rfl lk hsize hc pos (w := w) (by omega)
    have early (r : Fin m) (rl : r.val < l) (c) : z.out r c = p.out r c :=
      he r ((tri r (by omega)).2 a rl lk) c
    simp only [clean,dif_pos (show l < m from lm)]
    refine ⟨hp.join hz,?_,?_,?_,hs'.mono (by rw [Nat.succ_mul l]; omega),?_⟩
    · intro r rk
      have same (c : Fin n) (cr : r.val ≤ c.val) : z.out r c = p.out r c :=
        if rl : r.val < l then early r rl c else hk r c (by omega)
      obtain ⟨h₁,h₂⟩ := tri r rk
      exact ⟨lt_of_lt_of_eq h₁ (same _ le_rfl).symm,
        fun j ej jk => (same j ej.le).trans (h₂ j ej jk)⟩
    · intro r er c cr
      change 0 ≤ z.out r c ∧ z.out r c < z.out r (r.castLE h)
      by_cases e : r = i
      · subst r
        rw [hr c cr,hk _ _ le_rfl]
        exact ⟨Int.emod_nonneg _ pos.ne',Int.emod_lt_of_pos _ pos⟩
      · have rl : r.val < l := by have := Fin.val_ne_of_ne e; omega
        rw [early r rl,early r rl]
        exact red r rl c cr
    · exact fun s c e => (hk s c (by omega)).trans (keep s c (by omega))
    · rw [Nat.succ_mul l,← add_assoc]
      exact Nat.add_le_add hcost (hc'.trans (Nat.mul_le_mul_right _ (by omega)))

end ColumnProgram
