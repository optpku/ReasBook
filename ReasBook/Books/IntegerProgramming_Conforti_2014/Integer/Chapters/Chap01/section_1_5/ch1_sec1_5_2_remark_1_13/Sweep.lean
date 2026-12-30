/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_3.ch1_sec1_3_1_definition_1_12
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_5.ch1_sec1_5_2_remark_1_13.Pair

namespace RowHermite
open Matrix EncodingSize
variable {n : ℕ}

/-- The pivot is an unreduced fraction. Cross-multiply with the next
entry without changing any column by a non-unit scale. -/
structure Output (n : ℕ) where
  num : ℕ
  den : ℕ
  ops : List (Op n)
  cost : ℕ
  deriving Repr

def sign (i : Fin (n+1)) (q : ℚ) : List (Op n) :=
  if q.num < 0 then [.neg i] else []

lemma sign_value (A : Row n) (i : Fin (n+1)) (q : ℚ) (h : A 0 i = q) :
    play A (sign i q) 0 i = q.num.natAbs / (q.den : ℚ) := by
  have hr := q.num_div_den
  by_cases hn : q.num < 0
  · have hv : (q.num.natAbs : ℤ) = -q.num := Int.ofNat_natAbs_of_nonpos hn.le
    simp only [sign,if_pos hn,play,List.foldl_cons,List.foldl_nil,neg,if_true,h]
    rw [← Int.cast_natCast,hv,Int.cast_neg,neg_div,hr]
  · have hv : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg (le_of_not_gt hn)
    simp only [sign,if_neg hn,play,List.foldl_nil,h]
    rw [← Int.cast_natCast,hv,hr]

lemma sign_other (A : Row n) (i k : Fin (n+1)) (q : ℚ) (hk : k ≠ i) :
    play A (sign i q) 0 k = A 0 k := by
  unfold sign
  split <;> simp [play,neg,hk]

lemma append (A : Row n) (u v : List (Op n)) : play A (u++v) = play (play A u) v :=
  List.foldl_append

/-- A padded schoolbook multiplication of two registers of width w
uses at most w additions/shifts of width 2w plus carry. The three
products and the sign, index, and register copies are included here.
Each Euclidean division also writes the two instruction records
(with their binary column addresses) and links them into the list. -/
def products (w : ℕ) := 30*(w+3)^2

def sweep (A : Row n) (a d : ℕ) : List (Fin n) → Output n
  | [] => ⟨a,d,[],a.size+d.size+2⟩
  | j :: l =>
    let q := A 0 j.succ
    let p := pair j (a*q.den) (q.num.natAbs*d)
    let z := sweep A p.g (d*q.den) l
    let w := n.size + max a.size d.size + rational q
    ⟨z.num,z.den,sign j.succ q ++ p.ops ++ z.ops,
      products w + (n.size+4)*p.cost + z.cost⟩

def build (A : Row n) : Output n :=
  let q := A 0 0
  let z := sweep A q.num.natAbs q.den (List.finRange n)
  ⟨z.num,z.den,sign 0 q ++ z.ops,4*(n.size+rational q+2)+z.cost⟩

lemma sweep_spec (A B : Row n) (a d : ℕ) (l : List (Fin n)) (hl : l.Nodup)
    (hd : 0 < d) (ha : B 0 0 = a / (d:ℚ))
    (same : ∀ k ∈ l, B 0 k.succ = A 0 k.succ) :
    let z := sweep A a d l
    0 < z.den ∧ play B z.ops 0 0 = z.num / (z.den:ℚ) ∧
    (∀ k : Fin n, play B z.ops 0 k.succ = if k ∈ l then 0 else B 0 k.succ) ∧
    (z.num = 0 → a = 0 ∧ ∀ k ∈ l, A 0 k.succ = 0) := by
  induction l generalizing a d B with
  | nil => simp [sweep,play,hd,ha]
  | cons j l ih =>
    obtain ⟨hj,hl⟩ := List.nodup_cons.mp hl
    let q := A 0 j.succ
    let C := play B (sign j.succ q)
    let p := pair j (a*q.den) (q.num.natAbs*d)
    have hq := q.den_pos
    have h₁ : C 0 0 = (↑(a*q.den : ℕ) : ℚ) / ↑(d*q.den : ℕ) := by
      rw [show C 0 0 = B 0 0 from sign_other B _ _ _ (Fin.succ_ne_zero j).symm,ha]
      push_cast
      field_simp
    have h₂ : C 0 j.succ = (↑(q.num.natAbs*d : ℕ) : ℚ) / ↑(d*q.den : ℕ) := by
      rw [show C 0 j.succ = q.num.natAbs / (q.den:ℚ) from sign_value B _ q (same j (by simp))]
      push_cast
      field_simp
    obtain ⟨hp,hz,ho⟩ := pair_spec j _ _ C _ h₁ h₂
    have keep (k : Fin n) (hk : k ≠ j) : play C p.ops 0 k.succ = B 0 k.succ :=
      (ho k hk).trans (sign_other _ _ _ _ (by simpa using hk))
    obtain ⟨hd',ha',he',hz'⟩ := ih (play C p.ops) p.g _ hl (Nat.mul_pos hd hq) hp
      (fun k hk => (keep k (by rintro rfl; contradiction)).trans (same k (by simp [hk])))
    simp only [sweep,append]
    refine ⟨hd',ha',?_,?_⟩
    · intro k
      refine (he' k).trans ?_
      by_cases h : k = j
      · subst k
        simp only [if_neg hj,List.mem_cons,true_or,if_true]
        exact hz
      · rw [keep k h]
        simp [h]
    · intro h
      obtain ⟨he,hs⟩ := hz' h
      obtain ⟨ha₀,hq₀⟩ := pair_zero j _ _ he
      refine ⟨(Nat.mul_eq_zero.mp ha₀).resolve_right hq.ne',?_⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl|hk
      · have hn := (Nat.mul_eq_zero.mp hq₀).resolve_right hd.ne'
        have hn' : q.num = 0 := Int.natAbs_eq_zero.mp hn
        simpa [hn'] using q.num_div_den.symm
      · exact hs k hk

end RowHermite
