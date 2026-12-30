/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_5.ch1_sec1_5_2_remark_1_13.Sweep

/-! Partial result for Remark 1.13: the full-row-rank case with one
row and any positive number of columns. The program outputs the leading
entry as a numerator/denominator pair, and a list of column instructions.
The remaining entries are zeros. -/
namespace RowHermite
open EncodingSize BinaryEuclid Matrix Polynomial
variable {n : ℕ}

lemma mul_bits (a b : ℕ) : (a*b).size ≤ a.size+b.size := by
  rw [Nat.size_le,pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self _) (Nat.lt_size_self _)

def mass (A : Row n) (l : List (Fin n)) :=
  ∑ j ∈ l.toFinset, rational (A 0 j.succ)

def cell (t : ℕ) :=
  products t + (t+4)*(budget (2*t) + (t+1)*(8*(2*t+2)) + 4*(2*t+2))

lemma sign_length (i : Fin (n+1)) (q : ℚ) : (sign i q).length ≤ 1 := by
  unfold sign; split <;> simp

lemma sweep_time (A : Row n) (a d : ℕ) (l : List (Fin n)) (t : ℕ) (hl : l.Nodup)
    (hw : n.size + max a.size d.size + mass A l ≤ t) :
    let z := sweep A a d l
    z.ops.length ≤ z.cost ∧ z.cost ≤ l.length * cell t + (2*t+2) ∧
    z.num.size ≤ t ∧ z.den.size ≤ t := by
  induction l generalizing a d with
  | nil => simp only [sweep,List.length_nil,zero_mul,zero_add]; omega
  | cons j l ih =>
    obtain ⟨hj,hl⟩ := List.nodup_cons.mp hl
    let q := A 0 j.succ
    have hm : mass A (j::l) = rational q + mass A l := by
      simp [mass,Finset.sum_insert,hj,q]
    rw [hm] at hw
    let p := pair j (a*q.den) (q.num.natAbs*d)
    obtain ⟨_,hlen,hg⟩ := pair_stats j (a*q.den) (q.num.natAbs*d)
    have hw' : n.size + max a.size d.size + rational q ≤ t := by omega
    have h₁ := mul_bits a q.den
    have h₂ := mul_bits q.num.natAbs d
    have h₃ := mul_bits d q.den
    have h₄ : p.g.size ≤ max (a*q.den).size (q.num.natAbs*d).size := by
      apply (Nat.size_le_size hg).trans
      rcases le_total (a*q.den) (q.num.natAbs*d) with h|h
      · rw [max_eq_right h]; exact le_max_right _ _
      · rw [max_eq_left h]; exact le_max_left _ _
    unfold rational at hw
    obtain ⟨hops,hcost,hnum,hden⟩ := ih p.g (d*q.den) hl (by omega)
    have hc := pair_cost j (a*q.den) (q.num.natAbs*d) t (by omega) (by omega)
    have step : products (n.size + max a.size d.size + rational q) + (n.size+4)*p.cost ≤
        cell t := by
      have hn : n.size ≤ t := by omega
      unfold products cell
      unfold products
      exact Nat.add_le_add (by gcongr) (Nat.mul_le_mul (by omega) hc)
    have hp : 1 ≤ products (n.size + max a.size d.size + rational q) := by
      unfold products
      exact le_trans (by decide : 1 ≤ 30*(0+3)^2) (by gcongr; omega)
    have hx := sign_length j.succ q
    have hpl : p.ops.length ≤ (n.size+4)*p.cost :=
      hlen.trans (Nat.le_mul_of_pos_left _ (by omega))
    simp only [sweep,List.length_append,List.length_cons]
    refine ⟨Nat.add_le_add (Nat.add_le_add (hx.trans hp) hpl) hops,?_,hnum,hden⟩
    rw [Nat.succ_mul l.length]
    exact (Nat.add_le_add step hcost).trans (show cell t + (l.length * cell t + (2*t+2)) ≤ l.length * cell t + cell t + (2*t+2) by omega)

noncomputable def polynomial : Polynomial ℕ :=
  let t := 2*X
  let z := (2*t+1)*(100*(2*t+3)^2)
  let s := 30*(t+3)^2 + (t+4)*(z+(t+1)*(8*(2*t+2))+4*(2*t+2))
  4*(t+2)+(X*s+(2*t+2))

theorem cost (A : Row n) :
    (build A).ops.length ≤ (build A).cost ∧
    (build A).cost ≤ polynomial.eval (rationalMatrix A) ∧
    (build A).num.size ≤ 2*rationalMatrix A ∧ (build A).den.size ≤ 2*rationalMatrix A := by
  let q := A 0 0
  let s := rationalMatrix A
  have hm : s = rational q + mass A (List.finRange n) := by
    simp [s,rationalVector, Fin.sum_univ_succ,
      mass,List.toFinset_finRange,q]
  have hn : n ≤ s := by
    have h : n+1 ≤ rationalVector (A 0) := by
      simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
        using Finset.sum_le_sum (s := Finset.univ) (f := fun _ => 1)
          (g := fun j => rational (A 0 j)) (fun j _ => by simp)
    simpa [s,rationalMatrix] using (show n ≤ rationalVector (A 0) by omega)
  have hs : n.size ≤ s := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hn
  obtain ⟨hl,hc,hnum,hden⟩ := sweep_time A q.num.natAbs q.den (List.finRange n)
    (2*s) (List.nodup_finRange n) (by unfold rational at hm; omega)
  rw [List.length_finRange] at hc
  have h₁ : 4*(n.size+rational q+2) ≤ 4*(2*s+2) := by omega
  have h₂ := hc.trans (Nat.add_le_add (Nat.mul_le_mul_right (cell (2*s)) hn) le_rfl)
  simp only [build,List.length_append]
  refine ⟨Nat.add_le_add ((sign_length _ _).trans (by omega)) hl,?_,hnum,hden⟩
  simpa only [polynomial,eval_add,eval_mul,eval_pow,eval_X,eval_one,eval_ofNat,
    cell,products,budget,s,q] using Nat.add_le_add h₁ h₂

theorem standard (A : Row n) (hr : A.rank = 1) :
    let z := build A
    (∀ o ∈ z.ops, (matrix o).IsElementaryUnimodularColumnMatrix) ∧
    (play A z.ops).IsColumnHermiteNormalForm ∧
    0 < z.den ∧ play A z.ops 0 0 = z.num / (z.den:ℚ) ∧
    ∀ k : Fin n, play A z.ops 0 k.succ = 0 := by
  let q := A 0 0
  obtain ⟨hd,ha,hk,hz⟩ := sweep_spec A (play A (sign 0 q)) q.num.natAbs q.den
    (List.finRange n) (List.nodup_finRange n) q.den_pos (sign_value A 0 q rfl)
    (fun k _ => sign_other _ _ _ _ (Fin.succ_ne_zero k))
  have hn : 0 < (build A).num := by
    by_contra! he
    obtain ⟨h₀,h⟩ := hz (Nat.eq_zero_of_le_zero he)
    have hq : q.num = 0 := Int.natAbs_eq_zero.mp h₀
    have eq : A = 0 := by
      ext i j
      fin_cases i
      cases j using Fin.cases with
      | zero => simpa [hq] using q.num_div_den.symm
      | succ k => exact h k (List.mem_finRange _)
    rw [eq,Matrix.rank_zero] at hr
    contradiction
  have first : play A (build A).ops 0 0 = (build A).num / ((build A).den:ℚ) := by
    rw [build,append]; exact ha
  have other (k : Fin n) : play A (build A).ops 0 k.succ = 0 := by
    rw [build,append]; simpa using hk k
  refine ⟨fun o _ => elementary o,?_,hd,first,other⟩
  have hpos : 0 < (build A).den := hd
  refine ⟨n,Nat.add_comm _ _,?_,?_,?_,?_⟩
  · ext i j
    fin_cases i
    have eq : (finCongr (Nat.add_comm n 1)).symm (finSumFinEquiv (Sum.inr j)) = j.succ := by
      apply Fin.ext
      change 1+j.val = j.val+1
      omega
    change play A (build A).ops 0 ((finCongr (Nat.add_comm n 1)).symm
      (finSumFinEquiv (Sum.inr j))) = 0
    rw [eq,other]
  · intro i j h
    exact (lt_irrefl _ ((Subsingleton.elim i j) ▸ h)).elim
  · intro i
    fin_cases i
    change 0 < play A (build A).ops 0 0
    rw [first]
    positivity
  · intro i j h
    exact (lt_irrefl _ ((Subsingleton.elim i j) ▸ h)).elim

/-- Two opcode bits, a padded column index, and (for subtraction)
the unary bit length of q, its terminator, and the binary magnitude. -/
def width : Op n → ℕ
  | .neg _ | .swap _ => n.size + 3
  | .sub _ q => n.size + 4 + 2*q.size

def bits (ops : List (Op n)) := (ops.map width).sum

lemma bits_append (l k : List (Op n)) : bits (l++k) = bits l + bits k := by
  simp [bits]

lemma sign_bits (i : Fin (n+1)) (q : ℚ) : bits (sign i q) ≤ n.size + 3 := by
  unfold sign
  split <;> simp [bits,width]

lemma pair_bits (j : Fin n) (a b : ℕ) :
    bits (pair j a b).ops ≤ (n.size+4)*(pair j a b).cost := by
  rw [pair]
  split
  · simp [bits]
  next hb =>
    obtain ⟨he,hr,_⟩ := divide_spec a b (Nat.pos_of_ne_zero hb)
    let p := divide a b
    have hq : p.q.size ≤ a.size := by
      apply Nat.size_le_size
      exact (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hb)).trans
        (show b*p.q ≤ a by change a = b*p.q+p.r at he; omega)
    have h := pair_bits j b p.r
    change n.size+4+2*p.q.size + (n.size+3+bits (pair j b p.r).ops) ≤
      (n.size+4)*((pair j b p.r).cost+p.cost+4*(a.size+b.size+2))
    rw [mul_add,mul_add]
    nlinarith [Nat.zero_le (n.size*p.cost), Nat.zero_le (n.size*a.size), Nat.zero_le (n.size*b.size)]
termination_by b
decreasing_by exact hr

lemma sweep_bits (A : Row n) (a d : ℕ) (l : List (Fin n)) :
    bits (sweep A a d l).ops ≤ (sweep A a d l).cost := by
  induction l generalizing a d with
  | nil => simp [sweep,bits]
  | cons j l ih =>
    simp only [sweep,bits_append]
    apply Nat.add_le_add _ (ih _ _)
    apply Nat.add_le_add _ (pair_bits ..)
    apply (sign_bits ..).trans
    unfold products
    have h : n.size + 3 ≤ n.size + max a.size d.size + rational (A 0 j.succ) + 3 := by omega
    nlinarith

theorem output_bits (A : Row n) : bits (build A).ops ≤ (build A).cost := by
  simp only [build,bits_append]
  apply Nat.add_le_add _ (sweep_bits ..)
  exact (sign_bits ..).trans (by omega)

/-- In the exact column-operation notation of Theorem 1.12. -/
theorem column_operations (A : Row n) (hr : A.rank = 1) :
    let ops := (build A).ops.map matrix
    (∀ E ∈ ops, E.IsElementaryUnimodularColumnMatrix) ∧
    (ops.foldl (fun B E => B * E.map (Int.castRingHom ℚ)) A).IsColumnHermiteNormalForm ∧
    ops.length ≤ polynomial.eval (rationalMatrix A) := by
  dsimp only
  refine ⟨?_,?_,by rw [List.length_map]; exact (cost A).1.trans (cost A).2.1⟩
  · intro E h
    obtain ⟨o,_,rfl⟩ := List.mem_map.mp h
    exact elementary o
  · rw [List.foldl_map]
    exact (standard A hr).2.1

end RowHermite
