/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_18.ch3_sec3_18_exercise_3_24.Calls

/-! Exercise 3.24. Two lists of LP calls, with no preliminary boundedness
or nonemptiness promise. -/
namespace Equal324
open ChapterOneCheck LPCalls EncodingSize Polynomial
variable {n : ℕ}

def bits (a b : System n) := n.size + a.bitsOf + b.bitsOf + 3

lemma flip (a b : System n) : bits b a = bits a b := by unfold bits; omega

def query (a b : System n) (i : Fin b.m) : Query := ⟨n,a,b.A i⟩

lemma query_size (a b : System n) (i : Fin b.m) : (query a b i).bits ≤ bits a b := by
  have := row b.A i
  simp only [query,Query.bits,bits,System.bitsOf]
  omega

lemma rows (a b : System n) : b.m ≤ bits a b := by
  have := dimension b.b
  unfold bits System.bitsOf
  omega

/-- Padded scans for reading the two descriptions, gathering an objective,
copying a dense LP query, reading the answer and extracting the bound. -/
def move (t : ℕ) := (t+1)*(8*t+12)

def ask (solve : Solver) (a b : System n) (i : Fin b.m) : Run :=
  let z := solve (query a b i)
  let t := LPCalls.compare (b.b i) z.1
  ⟨t.1,1,z.2,move (bits a b + z.1.bits) + t.2⟩

def run (solve : Solver) (a b : System n) : Run :=
  combine (all (ask solve a b)) (all (ask solve b a)) (bits a b)

theorem calls (solve : Solver) (a b : System n) :
    (run solve a b).calls = b.m + a.m ∧
    (run solve a b).solver =
      ((List.finRange b.m).map fun i => (solve (query a b i)).2).sum +
      ((List.finRange a.m).map fun i => (solve (query b a i)).2).sum := by
  have h := accounting (ask solve a b) (fun _ => rfl)
  have g := accounting (ask solve b a) (fun _ => rfl)
  exact ⟨congrArg₂ Nat.add h.1 g.1,congrArg₂ Nat.add h.2.1 g.2.1⟩

theorem subset_iff {solve : Solver} (h : Correct solve) (a b : System n) :
    (all (ask solve a b)).yes = true ↔ region a ⊆ region b := by
  rw [all_iff]
  conv => rhs; unfold region; rw [linear_inequality_solution_set_subset_iff_rowwise_validity]
  constructor
  · intro f i x hx
    exact (compare_spec _ (b.b i) _ (h (query a b i))).mp (f i) x hx
  · intro f i
    exact (compare_spec _ (b.b i) _ (h (query a b i))).mpr (fun x hx => f i hx)

theorem correct {solve : Solver} (h : Correct solve) (a b : System n) :
    (run solve a b).yes = true ↔ region a = region b := by
  simp only [run,combine,Bool.and_eq_true,subset_iff h]
  exact ⟨fun e => Set.Subset.antisymm e.1 e.2,fun e => ⟨e.subset,e.symm.subset⟩⟩

def localBound (t : ℕ) := move t + (QueryBits.bound t + 3)

lemma ask_cost {p : Polynomial ℕ} {solve : Solver} (ht : Timed solve p)
    (a b : System n) (i : Fin b.m) :
    (ask solve a b i).solver ≤ p.eval (bits a b) ∧
    (ask solve a b i).other ≤ localBound (bits a b + p.eval (bits a b)) := by
  let z := solve (query a b i)
  have hh : z.2 + z.1.bits ≤ p.eval (bits a b) :=
    (ht _).trans (LP.poly_mono _ (query_size a b i))
  have hr : z.1.bits ≤ p.eval (bits a b) := by omega
  have hd : rational (b.b i) ≤ bits a b := (entry _ _).trans (by unfold bits System.bitsOf; omega)
  refine ⟨(Nat.le_add_right _ _).trans hh,Nat.add_le_add ?_ ?_⟩
  · change move (bits a b + z.1.bits) ≤ move _
    unfold move; gcongr
  · change (LPCalls.compare (b.b i) z.1).2 ≤ _
    cases h : z.1 with
    | empty | unbounded => simp only [LPCalls.compare]; omega
    | optimum v =>
      rw [h] at hr
      change rational v + 2 ≤ _ at hr
      exact Nat.add_le_add ((QueryBits.lt_cost_le ..).trans
        (QueryBits.bound_mono (Nat.add_le_add hd (by omega)))) le_rfl

def overhead (l u : ℕ) := l*(localBound (l+u)+l+2)+1

theorem cost {p : Polynomial ℕ} {solve : Solver} (ht : Timed solve p) (a b : System n) :
    let l := bits a b
    let u := p.eval l
    (run solve a b).solver ≤ (b.m+a.m)*u ∧
    (run solve a b).other ≤ overhead l u + overhead l u + l + 2 := by
  have one (x y : System n) :
      (all (ask solve x y)).solver ≤ y.m*p.eval (bits x y) ∧
      (all (ask solve x y)).other ≤ overhead (bits x y) (p.eval (bits x y)) := by
    have h := all_bounds _ (ask_cost ht x y)
    have hm := rows x y
    have := (ChapterOneCheck.size_le y.m).trans hm
    refine ⟨h.1,h.2.trans ?_⟩
    unfold overhead; gcongr
  have h := one a b
  have g := one b a
  rw [flip a b] at g
  dsimp only [run,combine]
  rw [add_mul]
  exact ⟨Nat.add_le_add h.1 g.1,Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h.2 g.2)
    le_rfl) le_rfl⟩

noncomputable def time (p : Polynomial ℕ) : Polynomial ℕ :=
  let t := X+p
  let k := (t+1)*(8*t+12)+(100*(t+3)^4+3)
  let a := X*(k+X+2)+1
  (X+X)*p + (a+a+X+2)

theorem exercise_3_24 {solve : Solver} {p : Polynomial ℕ} (hc : Correct solve)
    (ht : Timed solve p) (a b : System n) :
    ((run solve a b).yes = true ↔ region a = region b) ∧
    (run solve a b).calls = b.m + a.m ∧ (run solve a b).total ≤ (time p).eval (bits a b) := by
  have h := cost ht a b
  have hm := rows a b
  have hn := rows b a
  rw [flip a b] at hn
  have hs := h.1.trans (Nat.mul_le_mul_right _ (Nat.add_le_add hm hn))
  refine ⟨correct hc a b,(calls ..).1,?_⟩
  simpa only [time,eval_add,eval_mul,eval_pow,eval_X,eval_one,eval_ofNat,Run.total,
    overhead,localBound,move,QueryBits.bound] using Nat.add_le_add hs h.2

end Equal324
