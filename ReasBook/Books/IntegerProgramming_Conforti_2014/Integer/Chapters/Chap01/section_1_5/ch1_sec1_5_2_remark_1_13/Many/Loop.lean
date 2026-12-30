/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_5.ch1_sec1_5_2_remark_1_13.Many.Boundary

/-! One run on the original table, with all discarded probes accounted for. -/
namespace ColumnProgram
open Polynomial
variable {m n s : ℕ}

def loop (h : m ≤ n) (A : Tab m n) : ℕ → Trace m n
  | 0 => stop A
  | k+1 =>
    let z := loop h A k
    if e : k < n then join z (round h z.out ⟨k,e⟩) else z

lemma total (h : m ≤ n) (A : Tab m n) (hs : Small A s) (ha : (rat A).rank = m)
    (b : ℕ) (hb : ∀ {k} (B : Tab m n), Form h B k → Origin k s B → Small B b)
    (k : ℕ) (hk : k ≤ n) :
    let z := loop h A k
    Runs A n z ∧ Form h z.out k ∧ Origin k s z.out ∧
      z.cost ≤ C m n s + k*roundLimit m n (room m b) b := by
  induction k with
  | zero =>
    rw [loop]
    refine ⟨idle A n,⟨fun i e => by omega,fun i e => by omega⟩,
      ⟨A,[],hs,by simp [Legal],rfl⟩,?_⟩
    simpa using charge_le hs le_rfl
  | succ k ih =>
    have e : k < n := hk
    obtain ⟨r,f,o,c⟩ := ih e.le
    obtain ⟨r',f',o',_,c'⟩ := round_spec h ⟨k,e⟩ f.1 (hb _ f o) le_rfl (r.full ha) o
    rw [loop,dif_pos e]
    refine ⟨r.join r',f',o',?_⟩
    rw [Nat.succ_mul,← add_assoc]
    exact Nat.add_le_add c c'

def budget {R : Type} [Semiring R] (s b : R) : R :=
  let f := 2*(b+1)+1
  let u := b+s*(f*(b+2))
  let w := u+s*(u+2)
  let visit := fun v => (s+1)*(s+1)*(80*(s+s+(2*v+4)+5)^2)
  let c := visit w
  let trial := c+s*(f*(2*c))
  let scan := s*(c+trial+c)+c
  b + (visit s + s*(scan + (c + (trial + (c + (c + s*((s+1)*c)))))))

lemma budget_eval (p : Polynomial ℕ) (s : ℕ) :
    (budget X p).eval s = budget s (p.eval s) := by
  simp only [budget,eval_add,eval_mul,eval_pow,eval_X,eval_one,eval_ofNat]

lemma total_le (hm : m ≤ s) (hn : n ≤ s) (b : ℕ) :
    C m n s + n*roundLimit m n (room m b) b ≤ budget s b := by
  change _ ≤ b + (C s s s + s*roundLimit s s (room s b) b)
  have hw : room m b ≤ room s b := by unfold room mid; gcongr
  have hc : C m n (room m b) ≤ C s s (room s b) := by unfold C charge; gcongr
  have hc' : C m n s ≤ C s s s := by unfold C charge; gcongr
  have hp : probeLimit m n (room m b) b ≤ probeLimit s s (room s b) b := by
    unfold probeLimit; gcongr
  apply le_add_left
  unfold roundLimit searchLimit
  gcongr

theorem loop_spec :
    ∃ p : Polynomial ℕ, ∀ {m n s : ℕ} (h : m ≤ n) (A : Tab m n),
    n ≤ s → Small A s → (rat A).rank = m →
    let z := loop h A n
    Runs A n z ∧ Form h z.out n ∧ Small z.out (p.eval s) ∧ z.cost ≤ p.eval s := by
  obtain ⟨q,hq⟩ := boundary
  refine ⟨budget X q,?_⟩
  intro m n s h A hn hs ha
  obtain ⟨r,f,o,c⟩ := total h A hs ha (q.eval s) (fun B => hq h B hn) n le_rfl
  rw [budget_eval]
  exact ⟨r,f,(hq h _ hn f o).mono (Nat.le_add_right _ _),c.trans (total_le (h.trans hn) hn _)⟩

end ColumnProgram
