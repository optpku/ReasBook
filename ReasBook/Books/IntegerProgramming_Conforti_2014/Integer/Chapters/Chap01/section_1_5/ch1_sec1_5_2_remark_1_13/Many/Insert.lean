/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_5.ch1_sec1_5_2_remark_1_13.Many.Divide

namespace ColumnProgram
variable {m n : ℕ} {A : Tab m n} {b t w k : ℕ}

def Tri (h : m ≤ n) (A : Tab m n) (k : ℕ) :=
  ∀ r : Fin m, r.val < k → 0 < A r (r.castLE h) ∧
    ∀ c : Fin n, r.val < c.val → c.val < k → A r c = 0

def Red (h : m ≤ n) (A : Tab m n) (k : ℕ) :=
  ∀ r : Fin m, r.val < k → ∀ c : Fin n, c.val < r.val →
    0 ≤ A r c ∧ A r c < A r (r.castLE h)

def Form (h : m ≤ n) (A : Tab m n) (k : ℕ) := Tri h A k ∧ Red h A k

def eliminate (h : m ≤ n) (A : Tab m n) (j : Fin n) : ℕ → Trace m n
  | 0 => stop A
  | l+1 =>
    let p := eliminate h A j l
    if he : l < m then
      let i := (⟨l,he⟩ : Fin m)
      let c := i.castLE h
      join p (pair i c j (2*(p.out i c).natAbs.size+1) p.out)
    else p

def fuel (b : ℕ) := 2*(b+1)+1
def growth (b : ℕ) := fuel b * (b+2)
def C (m n w : ℕ) := charge m n (2*w+4)

lemma eliminate_spec (h : m ≤ n) (j : Fin n) (ht : Tri h A j.val)
    (l : ℕ) (lm : l ≤ m) (lj : l ≤ j.val) (hs : Small A b)
    (hw : b+l*growth b ≤ w) :
    let p := eliminate h A j l
    Runs A (j.val+1) p ∧ Tri h p.out j.val ∧
    (∀ r : Fin m, r.val < l → p.out r j = 0) ∧
    (∀ r (c : Fin n), l ≤ c.val → c ≠ j → p.out r c = A r c) ∧
    Small p.out (b+l*growth b) ∧
    p.cost ≤ C m n w + l*(fuel b*(2*C m n w)) := by
  induction l with
  | zero =>
    simp only [zero_mul,add_zero]
    exact ⟨idle ..,ht,fun i e => by omega,fun _ _ _ _ => rfl,hs,charge_le hs (by simpa using hw)⟩
  | succ l ih =>
    let i : Fin m := ⟨l,lm⟩
    let c := i.castLE h
    have ec : c.val = l := rfl
    have ei : i.val = l := rfl
    have cj : c.val < j.val := lj
    have nc : c ≠ j := Fin.ne_of_val_ne cj.ne
    let p := eliminate h A j l
    rw [Nat.succ_mul] at hw
    obtain ⟨hp,htr,hzero,hkeep,hsmall,hcost⟩ := ih (by omega) (by omega) (by omega)
    have hd : 0 < p.out i c := (htr i lj).1
    have hc (s) : |p.out s c| ≤ 2^b := by rw [show p.out s c = A s c from hkeep s c le_rfl nc]; apply hs
    let f := 2*(p.out i c).natAbs.size+1
    let q := pair i c j f p.out
    have hf : f ≤ fuel b := by unfold f fuel; have := mag (hc i); omega
    have hr : (p.out i j % p.out i c).natAbs.size ≤ (p.out i c).natAbs.size := by
      apply Nat.size_le_size
      have := Int.emod_lt_of_pos (p.out i j) hd
      have := Int.emod_nonneg (p.out i j) hd.ne'
      omega
    have hg : f*(b+2) ≤ growth b := Nat.mul_le_mul_right _ hf
    obtain ⟨hq,loc,pos,hz,hsize,hprice⟩ := pair_spec (A := p.out) i c j cj f hd hsmall
      (hc i) (.inl hc) (by unfold f; omega) (w := w) (by omega)
    simp only [eliminate,dif_pos (show l < m from lm)]
    refine ⟨hp.join hq,?_,?_,?_,hsize.mono (by rw [Nat.succ_mul l]; omega),?_⟩
    · intro r er
      obtain ⟨rp,rz⟩ := htr r er
      constructor
      · by_cases e : r = i
        · subst r; exact pos
        · have ne : r.castLE h ≠ c := fun eq => e (Fin.ext (congrArg (fun t : Fin n => t.val) eq))
          exact lt_of_lt_of_eq rp (loc.keep r _ ne (Fin.ne_of_val_ne er.ne)).symm
      · intro v ev vj
        by_cases e : v = c
        · subst v
          exact (loc.zero r (rz c ev cj) (hzero r ev)).1
        · exact (loc.keep r v e (Fin.ne_of_val_ne vj.ne)).trans (rz v ev vj)
    · intro r er
      by_cases e : r = i
      · subst r; exact hz
      · have rl : r.val < l := by have := Fin.val_ne_of_ne e; omega
        exact (loc.zero r ((htr r (by omega)).2 c rl cj) (hzero r rl)).2
    · intro r v ev vj
      exact (loc.keep r v (Fin.ne_of_val_ne (by omega)) vj).trans (hkeep r v (by omega) vj)
    · rw [Nat.succ_mul l,← add_assoc]
      exact Nat.add_le_add hcost (hprice.trans (Nat.mul_le_mul_right _ hf))

end ColumnProgram
