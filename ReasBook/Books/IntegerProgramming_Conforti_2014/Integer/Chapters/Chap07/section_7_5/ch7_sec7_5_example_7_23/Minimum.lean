/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_example_7_23.Phase

namespace Subtour723
open EncodingSize
variable {n m : ℕ}

def merge (s t : Fin n) : Labels n := fun u => if u = t then s else u

def Proper (L : List (Fin n)) (c : Side n) :=
  ∃ u ∈ L, ∃ v ∈ L, c u ≠ c v

structure Best (E : Edges n m) (x : Fin m → ℚ) (L : List (Fin n)) (b : Side n) : Prop where
  proper : Proper L b
  least : ∀ c, Proper L c → weight x (cut E b) ≤ weight x (cut E c)

def better (E : Edges n m) (x : Fin m → ℚ) (a b : Side n) : Side n × ℕ :=
  let r := lighter n x (cut E a) (cut E b)
  ((if r.1 then a else b),r.2)

lemma combine {s : Fin n} {R : List (Fin n)} {p : Fin n × Fin n}
    {E : Edges n m} {x : Fin m → ℚ} {b : Side n}
    (hp : Pendant E x s R p)
    (he : ∀ u, u ∈ (s::R).erase p.2 ↔ u ∈ s::R ∧ u ≠ p.2)
    (hb : Best (relabel E (merge p.1 p.2)) x ((s::R).erase p.2) b) :
    Best E x (s::R) (better E x (single p.2) (b ∘ merge p.1 p.2)).1 := by
  let f := merge p.1 p.2
  have ha : Proper (s::R) (single p.2) :=
    ⟨p.1,hp.left,p.2,List.mem_cons_of_mem _ hp.right,by simp [single,hp.ne]⟩
  have hb' : Proper (s::R) (b ∘ f) := by
    obtain ⟨u,hu,v,hv,h⟩ := hb.proper
    rw [he] at hu hv
    exact ⟨u,hu.1,v,hv.1,by simpa [f,merge,hu.2,hv.2] using h⟩
  have hf (u : Fin n) (hu : u ∈ s::R) : f u ∈ (s::R).erase p.2 := by
    rw [he]
    unfold f merge
    split
    · exact ⟨hp.left,hp.ne⟩
    · exact ⟨hu,by assumption⟩
  have hk (c : Side n) (hc : Proper (s::R) c) :
      weight x (cut E (single p.2)) ≤ weight x (cut E c) ∨
      weight x (cut E (b ∘ f)) ≤ weight x (cut E c) := by
    by_cases h : c p.2 = c p.1
    · right
      have eq : c ∘ f = c := by
        funext i
        simp only [Function.comp_apply,f,merge]
        split <;> grind
      have hr : Proper ((s::R).erase p.2) c := by
        obtain ⟨u,hu,v,hv,hne⟩ := hc
        exact ⟨f u,hf u hu,f v,hf v hv,by change (c ∘ f) u ≠ (c ∘ f) v; rwa [eq]⟩
      have z : weight x (cut E (b ∘ f)) ≤ weight x (cut E (c ∘ f)) := hb.least c hr
      rwa [eq] at z
    · exact Or.inl (hp.best c h)
  unfold better
  dsimp only
  split
  next h =>
    have z := (lighter_iff _ _ _ _).mp h
    exact ⟨ha,fun c hc => (hk c hc).elim id (le_trans z.le)⟩
  next h =>
    have z := le_of_not_gt (mt (lighter_iff _ _ _ _).mpr h)
    exact ⟨hb',fun c hc => (hk c hc).elim (le_trans z) id⟩

/-- Global minimum cut by repeated maximum adjacency phases. Each recursive
call removes exactly one label. Isolated vertices and zero weights are allowed. -/
def minimum (x : Fin m → ℚ) : ℕ → Edges n m → List (Fin n) → Side n × ℕ
  | 0,_,_ | _+1,_,[] | _+1,_,[_] => (fun _ => false, scans n m)
  | _+1,_,[_,b] => (single b,scans n m)
  | k+1,E,s::a::b::l =>
    let q := phase E x k s (a::b::l)
    let f := merge q.1.1 q.1.2
    let r := minimum x k (relabel E f) ((s::a::b::l).erase q.1.2)
    let d := better E x (single q.1.2) (r.1 ∘ f)
    (d.1,r.2 + ((scans n m + q.2) + d.2))

def roundBits (n m l : ℕ) :=
  (scans n m + (scans n m + n * stepBits n m l)) + compareBits n m l

theorem minimum_spec (x : Fin m → ℚ) (hx : ∀ i, 0 ≤ x i)
    (k : ℕ) (E : Edges n m) (L : List (Fin n))
    (hd : L.Nodup) (hl : L.length = k) (hn : k ≤ n)
    (hE : ∀ i, (E i).1 ∈ L ∧ (E i).2 ∈ L) :
    (2 ≤ k → Best E x L (minimum x k E L).1) ∧
    (minimum x k E L).2 ≤ scans n m + k * roundBits n m (rationalVector x) := by
  induction k generalizing E L with
  | zero => simp [minimum]
  | succ k ih =>
    match L with
    | [] => simp at hl
    | [s] =>
      simp at hl
      subst k
      simp [minimum]
    | [s,t] =>
      have hst : s ≠ t := by simpa using hd
      rw [minimum]
      refine ⟨fun _ => ⟨⟨s,by simp,t,by simp,by simp [single,hst]⟩,?_⟩,Nat.le_add_right _ _⟩
      intro c hc
      apply last_pair hx (start hx hE)
      simp [Proper] at hc
      grind
    | s::a::b::l =>
      let L := s::a::b::l
      let q := phase E x k s (a::b::l)
      let f := merge q.1.1 q.1.2
      have hk : (a::b::l).length = k := Nat.succ.inj hl
      obtain ⟨hp,hq⟩ := phase_spec E x hx k s (a::b::l) hd (by simp) hk (by omega) (start hx hE)
      have he : ∀ u, u ∈ L.erase q.1.2 ↔ u ∈ L ∧ u ≠ q.1.2 := by
        intro u
        simp [L,hd.mem_erase_iff,and_comm]
      have hf (u : Fin n) (hu : u ∈ L) : f u ∈ L.erase q.1.2 := by
        rw [he]
        unfold f merge
        split
        · exact ⟨hp.left,hp.ne⟩
        · exact ⟨hu,by assumption⟩
      have hlen : (L.erase q.1.2).length = k := by
        rw [List.length_erase_of_mem (show q.1.2 ∈ L from List.mem_cons_of_mem _ hp.right)]
        exact congrArg Nat.pred hl
      obtain ⟨hr,ht⟩ := ih (relabel E f) (L.erase q.1.2) (hd.erase _) hlen (by omega)
        (fun i => ⟨hf _ (hE i).1,hf _ (hE i).2⟩)
      rw [minimum]
      refine ⟨fun _ => combine hp he (hr (by simp only [List.length_cons] at hk; omega)),?_⟩
      rw [Nat.succ_mul k,← Nat.add_assoc (scans n m)]
      apply Nat.add_le_add ht
      apply Nat.add_le_add _ (lighter_cost _ _ _ _)
      apply Nat.add_le_add le_rfl
      exact hq.trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ (by omega)))

def minCut (E : Edges n m) (x : Fin m → ℚ) := minimum x n E (List.finRange n)

theorem minCut_spec (E : Edges n m) (x : Fin m → ℚ) (hx : ∀ i, 0 ≤ x i) :
    (2 ≤ n → Best E x (List.finRange n) (minCut E x).1) ∧
    (minCut E x).2 ≤ scans n m + n * roundBits n m (rationalVector x) :=
  minimum_spec x hx n E _ (List.nodup_finRange n) List.length_finRange le_rfl (by simp)

end Subtour723
