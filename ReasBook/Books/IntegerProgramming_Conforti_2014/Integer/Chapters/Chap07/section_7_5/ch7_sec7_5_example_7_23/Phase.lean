/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_example_7_23.Invariant

namespace Subtour723
open EncodingSize
variable {n m : ℕ}

def peak (x : Fin m → ℚ) (g : Fin n → Mask m) (a : Fin n) :
    List (Fin n) → Fin n × ℕ
  | [] => (a,scans n m)
  | b::l =>
    let w := peak x g b l
    let h := lighter n x (g a) (g w.1)
    ((if h.1 then w.1 else a), w.2 + h.2)

lemma peak_spec (x : Fin m → ℚ) (g : Fin n → Mask m) (a : Fin n) (l : List (Fin n)) :
    (peak x g a l).1 ∈ a :: l ∧
    (∀ u ∈ a :: l, weight x (g u) ≤ weight x (g (peak x g a l).1)) ∧
    (peak x g a l).2 ≤ scans n m + l.length * compareBits n m (rationalVector x) := by
  induction l generalizing a with
  | nil => simp [peak]
  | cons b l ih =>
    obtain ⟨hw,hm,hc⟩ := ih b
    rw [peak]
    dsimp only
    refine ⟨?_,?_,?_⟩
    · split <;> simp [hw]
    · intro u hu
      rw [List.mem_cons] at hu
      split
      next h =>
        rcases hu with rfl|hu
        · exact ((lighter_iff _ _ _ _).mp h).le
        · exact hm u hu
      next h =>
        rcases hu with rfl|hu
        · exact le_rfl
        · exact (hm u hu).trans (le_of_not_gt (mt (lighter_iff _ _ _ _).mpr h))
    · rw [List.length_cons,Nat.succ_mul,← Nat.add_assoc]
      exact Nat.add_le_add hc (lighter_cost _ _ _ _)

/-- Select the last two labels of the ordering. The list of available
labels shrinks by one per recursive call. -/
def phase (E : Edges n m) (x : Fin m → ℚ) :
    ℕ → Fin n → List (Fin n) → (Fin n × Fin n) × ℕ
  | 0,s,_ | _+1,s,[] => ((s,s),scans n m)
  | _+1,s,[t] => ((s,t),scans n m)
  | k+1,_,a::b::l =>
    let R := a::b::l
    let w := peak x (score E R) a (b::l)
    let z := phase E x k w.1 (R.erase w.1)
    (z.1,z.2 + (scans n m + w.2))

def stepBits (n m l : ℕ) := scans n m + (scans n m + n * compareBits n m l)

structure Pendant (E : Edges n m) (x : Fin m → ℚ) (s : Fin n)
    (R : List (Fin n)) (p : Fin n × Fin n) : Prop where
  left : p.1 ∈ s :: R
  right : p.2 ∈ R
  ne : p.1 ≠ p.2
  best : ∀ c : Side n, c p.2 ≠ c p.1 →
    weight x (cut E (single p.2)) ≤ weight x (cut E c)

lemma phase_spec (E : Edges n m) (x : Fin m → ℚ) (hx : ∀ i, 0 ≤ x i)
    (k : ℕ) (s : Fin n) (R : List (Fin n))
    (hd : (s::R).Nodup) (hR : R ≠ []) (hk : R.length = k) (hn : k ≤ n)
    (inv : Inv E x s R) :
    Pendant E x s R (phase E x k s R).1 ∧
    (phase E x k s R).2 ≤ scans n m + k * stepBits n m (rationalVector x) := by
  induction k generalizing s R with
  | zero => simp_all
  | succ k ih =>
    cases R with
    | nil => contradiction
    | cons a l =>
      cases l with
      | nil =>
        have hsa : s ≠ a := by simpa using hd
        rw [phase]
        exact ⟨⟨by simp,by simp,hsa,last_pair hx inv⟩,Nat.le_add_right _ _⟩
      | cons b l =>
        let R := a::b::l
        let w := peak x (score E R) a (b::l)
        obtain ⟨hw,hm,hc⟩ := peak_spec x (score E R) a (b::l)
        have dr : R.Nodup := (List.nodup_cons.mp hd).2
        let T := R.erase w.1
        have ht : ∀ z, z ∈ T ↔ z ∈ R ∧ z ≠ w.1 := by
          intro z
          simp [T,dr.mem_erase_iff,and_comm]
        have dt : (w.1 :: T).Nodup :=
          List.nodup_cons.mpr ⟨by simp [ht],dr.erase _⟩
        have lt : T.length = k := by
          rw [show T = R.erase w.1 from rfl,List.length_erase_of_mem hw]
          exact congrArg Nat.pred hk
        have nt : T ≠ [] := by
          simp only [List.length_cons] at hk
          intro h
          rw [h,List.length_nil] at lt
          omega
        obtain ⟨hp,hq⟩ := ih w.1 T dt nt lt (by omega) (preserve hx inv hw ht hm)
        rw [phase]
        refine ⟨⟨?_,((ht _).mp hp.right).1,hp.ne,hp.best⟩,?_⟩
        · apply List.mem_cons_of_mem
          rcases List.mem_cons.mp hp.left with he|he
          · exact he.symm ▸ (show w.1 ∈ R from hw)
          · exact ((ht _).mp he).1
        · have hc' : w.2 ≤ scans n m + n * compareBits n m (rationalVector x) := by
            apply hc.trans
            apply Nat.add_le_add_left
            apply Nat.mul_le_mul_right
            simp only [List.length_cons] at hk ⊢
            omega
          rw [Nat.succ_mul k,← Nat.add_assoc (scans n m)]
          exact Nat.add_le_add hq (Nat.add_le_add le_rfl hc')

end Subtour723
