/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_7.ch1_sec1_7_exercise_1_11
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_7.ch1_sec1_7_exercise_1_12.Optimum
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_7.ch1_sec1_7_exercise_1_12.Trails

/-! Exercise 1.12. Graph questions 6–8. Both answers are checked by
computing transitive closure (without adding the identity) by Warshall's
recurrence. A Vector materializes each whole layer before the next layer
starts. Repeated calls to an unevaluated recursive relation are avoided. -/
namespace ChapterOneCheck.Warshall
open Relation Polynomial

abbrev Grid (n : ℕ) := Vector (Vector Bool n) n

variable {n : ℕ}

def build (f : Fin n → Fin n → Bool) : Grid n :=
  Vector.ofFn (fun i => Vector.ofFn (f i))

def get (r : Grid n) (i j : Fin n) := (r.get i).get j

@[simp] lemma get_build (f : Fin n → Fin n → Bool) (i j : Fin n) :
    get (build f) i j = f i j := by simp [get,build]

def step (r : Grid n) (k : Fin n) : Grid n :=
  build fun i j => get r i j || (get r i k && get r k j)

/-- A layer computes n² entries. Four addressed bit transfers per entry
(three reads and a write), two Boolean gates, and scans of loop counters.
A transfer processes the two vertex addresses and the bit itself. -/
def layer (n : ℕ) := n*(n*(4*(2*n.size+1)+2+n.size+2)+n.size+2)+n.size+2

def run (r : Grid n) : List (Fin n) → Grid n × ℕ
  | [] => (r,1)
  | k :: l =>
    let z := run r l
    (step z.1 k, z.2 + layer n)

def closedAt (r : Grid n) (k : Fin n) :=
  ∀ i j, get r i k = true → get r k j = true → get r i j = true

@[simp] lemma step_spec (r : Grid n) (i j k : Fin n) :
    get (step r k) i j = true ↔ get r i j = true ∨
      get r i k = true ∧ get r k j = true := by simp [step]

lemma preserve (r : Grid n) (k m : Fin n) (h : closedAt r m) :
    closedAt (step r k) m := by
  intro i j him hmj
  rw [step_spec] at him hmj ⊢
  rcases him with him|⟨hik,hkm⟩ <;> rcases hmj with hmj|⟨hmk,hkj⟩
  · exact .inl (h i j him hmj)
  · exact .inr ⟨h i k him hmk,hkj⟩
  · exact .inr ⟨hik,h k j hkm hmj⟩
  · exact .inr ⟨hik,hkj⟩

lemma invariant (r : Grid n) (l : List (Fin n)) :
    let z := (run r l).1
    (∀ i j, get r i j = true → get z i j = true) ∧
    (∀ i j, get z i j = true → TransGen (fun u v => get r u v = true) i j) ∧
    (∀ k ∈ l, closedAt z k) ∧ (run r l).2 = 1 + l.length * layer n := by
  induction l with
  | nil => exact ⟨fun _ _ h => h, fun _ _ h => .single h, by simp, by simp [run]⟩
  | cons k l ih =>
    obtain ⟨base, sound, closed, cost⟩ := ih
    simp only [run, List.length_cons]
    refine ⟨?_, ?_, ?_, by rw [cost,add_mul,one_mul,add_assoc]⟩
    · exact fun i j h => (step_spec ..).mpr (.inl (base i j h))
    · intro i j h
      rcases (step_spec ..).mp h with e|⟨a,b⟩
      · exact sound i j e
      · exact (sound i k a).trans (sound k j b)
    · intro m hm
      rcases List.mem_cons.mp hm with rfl|hm
      · intro i j a b
        rw [step_spec] at a b ⊢
        exact .inr ⟨a.elim id And.left, b.elim id And.right⟩
      · exact preserve _ _ _ (closed m hm)

def closure (adj : Fin n → Fin n → Bool) : Grid n × ℕ :=
  let z := run (build adj) (List.finRange n)
  (z.1, z.2 + n*n*(2*n.size+2))

lemma closure_spec (adj : Fin n → Fin n → Bool) (i j : Fin n) :
    get (closure adj).1 i j = true ↔ TransGen (fun u v => adj u v = true) i j := by
  obtain ⟨base,sound,closed,_⟩ := invariant (build adj) (List.finRange n)
  simp only [get_build] at base sound
  refine ⟨sound i j, ?_⟩
  intro h
  induction h with
  | single h => exact base _ _ h
  | @tail k j _ e ih => exact closed k (List.mem_finRange _) i j ih (base k j e)

/-- Charge an additional double scan of the closure. For a diagonal
test the inner loop is omitted. -/
def inspect (adj : Fin n → Fin n → Bool) : Test :=
  let z := closure adj
  let t := every fun i => every fun j =>
    (decide (j = i) || get z.1 i j, 3*n.size+3)
  (t.1, z.2+t.2)

def cycle (adj : Fin n → Fin n → Bool) : Test :=
  let z := closure adj
  let t := every fun i => (!get z.1 i i, 2*n.size+2)
  (!t.1, z.2+t.2+1)

theorem inspect_spec (adj : Fin n → Fin n → Bool) :
    (inspect adj).1 = true ↔ ∀ i j, ReflTransGen (fun u v => adj u v = true) i j := by
  simp only [inspect, every_spec, Bool.or_eq_true, decide_eq_true_eq,
    closure_spec, reflTransGen_iff_eq_or_transGen]

theorem cycle_spec (adj : Fin n → Fin n → Bool) :
    (cycle adj).1 = true ↔ ∃ i, TransGen (fun u v => adj u v = true) i i := by
  simp only [cycle, Bool.not_eq_true', ← Bool.not_eq_true, every_spec, closure_spec]
  simp

def allowance (s : ℕ) :=
  1 + s*(s*(s*(4*(2*s+1)+2+s+2)+s+2)+s+2) + s*s*(2*s+2) +
    (s*(s*(3*s+3+s+2)+1+s+2)+1) + (s*(2*s+2+s+2)+1) + s+3

noncomputable def timePoly : Polynomial ℕ :=
  1 + X*(X*(X*(4*(2*X+1)+2+X+2)+X+2)+X+2) + X*X*(2*X+2) +
    (X*(X*(3*X+3+X+2)+1+X+2)+1) + (X*(2*X+2+X+2)+1) + X+3

lemma time_eq (s : ℕ) : timePoly.eval s = allowance s := by simp [timePoly, allowance]

lemma costs (adj : Fin n → Fin n → Bool) :
    (inspect adj).2 + n.size+2 ≤ timePoly.eval (graphBits n) ∧
    (cycle adj).2 ≤ timePoly.eval (graphBits n) := by
  let s := graphBits n
  have hn : n ≤ s := vertices _
  have hb := (size_le n).trans hn
  have hc : (closure adj).2 ≤
      1+s*(s*(s*(4*(2*s+1)+2+s+2)+s+2)+s+2)+s*s*(2*s+2) := by
    have hr := (invariant (build adj) (List.finRange n)).2.2.2
    simp only [closure, hr, List.length_finRange, layer]
    gcongr
  have a := pair_cost (t := 3*s+3) (fun i j =>
    (decide (j = i) || get (closure adj).1 i j, 3*n.size+3))
    hn (by intro i j; dsimp; omega)
  have b := every_cost (p := fun i => (!get (closure adj).1 i i, 2*n.size+2))
    (t := 2*s+2) (by intro i; dsimp; omega)
  have b' := b.trans (Nat.add_le_add_right
    (Nat.mul_le_mul hn (show 2*s+2+n.size+2 ≤ 2*s+2+s+2 by omega)) 1)
  rw [time_eq]
  simp only [inspect,cycle,allowance]
  change _ ≤ 1 + s*_ + _ + _ + _ + s + 3 ∧ _ ≤ _
  dsimp [s] at *
  constructor <;> omega

structure Digraph where
  n : ℕ
  adj : Fin n → Fin n → Bool

def Strong (d : Digraph) : Prop :=
  ∀ i j, ReflTransGen (fun u v => d.adj u v = true) i j

/-- A directed cycle has positive length and no repeated vertex before
returning to its starting point. -/
def HasCycle (d : Digraph) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∃ f : ℕ → Fin d.n, f k = f 0 ∧
    (∀ i < k, d.adj (f i) (f (i+1)) = true) ∧
    Set.InjOn f (Set.Iio k)

lemma walk_iff {V : Type} (r : V → V → Prop) (a b : V) :
    TransGen r a b ↔ ∃ k : ℕ, 0 < k ∧ ∃ f : ℕ → V, f 0 = a ∧ f k = b ∧
      ∀ i < k, r (f i) (f (i+1)) := by
  constructor
  · intro h
    induction h with
    | @single b e =>
      refine ⟨1,by decide,fun i => if i = 0 then a else b, rfl, rfl, ?_⟩
      intro i hi
      obtain rfl : i = 0 := by omega
      exact e
    | @tail b c _ e ih =>
      obtain ⟨k,hk,f,h0,hb,hf⟩ := ih
      refine ⟨k+1,by omega,fun i => if i ≤ k then f i else c, by simp [h0], by simp, ?_⟩
      intro i hi
      by_cases h : i = k
      · subst i; simpa [hb] using e
      · simpa [show i ≤ k by omega, show i+1 ≤ k by omega] using hf i (by omega)
  · rintro ⟨k,hk,f,rfl,rfl,hf⟩
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => exact .single (hf 0 (by decide))
      | succ k => exact .tail (ih (by omega) fun i hi => hf i (by omega)) (hf _ (by omega))

lemma cycle_iff (d : Digraph) :
    (∃ i, TransGen (fun u v => d.adj u v = true) i i) ↔ HasCycle d := by
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨k,hk,f,h0,hk',hf⟩ := (walk_iff ..).mp hi
    let P := fun k : ℕ => 0 < k ∧ ∃ f : ℕ → Fin d.n, f k = f 0 ∧
      ∀ i < k, d.adj (f i) (f (i+1)) = true
    have hex : ∃ k, P k := ⟨k,hk,f,hk'.trans h0.symm,hf⟩
    classical
    let l := Nat.find hex
    obtain ⟨hl,g,hg,he⟩ := Nat.find_spec hex
    have smaller (a b : ℕ) (hab : a < b) (hb : b < l) (eq : g a = g b) : False := by
      refine Nat.find_min hex (m := b-a) (by change b-a < l; omega) ?_
      refine ⟨by omega,fun j => g (a+j), ?_, ?_⟩
      · simpa [Nat.add_sub_of_le hab.le] using eq.symm
      · intro j hj
        exact he (a+j) (by change a+j < l; omega)
    refine ⟨l,hl,g,hg,he,?_⟩
    intro a ha b hb eq
    rcases lt_trichotomy a b with h|h|h
    · exact (smaller a b h hb eq).elim
    · exact h
    · exact (smaller b a h ha eq.symm).elim
  · rintro ⟨k,hk,f,e,h,_⟩
    exact ⟨f 0, (walk_iff ..).mpr ⟨k,hk,f,rfl,e,h⟩⟩

def connected (g : Graph) : Test :=
  let z := inspect g.adj
  (decide (0 < g.n) && z.1, z.2+g.n.size+2)

lemma connected_spec (g : Graph) : (connected g).1 = true ↔ g.simple.Connected := by
  simp only [connected,Bool.and_eq_true,decide_eq_true_eq,inspect_spec]
  constructor
  · rintro ⟨hn,h⟩
    letI : Nonempty (Fin g.n) := ⟨⟨0,hn⟩⟩
    exact ⟨fun i j => (SimpleGraph.reachable_iff_reflTransGen i j).mpr (h i j)⟩
  · intro h
    obtain ⟨v⟩ := h.nonempty
    exact ⟨Nat.zero_lt_of_lt v.isLt,
      fun i j => (SimpleGraph.reachable_iff_reflTransGen i j).mp (h.preconnected i j)⟩

theorem exercise_1_12_vi :
    (problem (fun g : Graph => graphBits g.n) (fun g => g.simple.Connected)).inNP ∧
    (problem (fun g : Graph => graphBits g.n) (fun g => g.simple.Connected)).inCoNP :=
  both connected timePoly (fun g => (costs g.adj).1) connected_spec

theorem exercise_1_12_vii :
    (problem (fun d : Digraph => graphBits d.n) Strong).inNP ∧
    (problem (fun d : Digraph => graphBits d.n) Strong).inCoNP :=
  both (fun d => inspect d.adj) timePoly
    (fun d => by have := (costs d.adj).1; dsimp; omega) (fun d => inspect_spec d.adj)

theorem exercise_1_12_viii :
    (problem (fun d : Digraph => graphBits d.n) HasCycle).inNP ∧
    (problem (fun d : Digraph => graphBits d.n) HasCycle).inCoNP :=
  both (fun d => cycle d.adj) timePoly (fun d => (costs d.adj).2)
    (fun d => (cycle_spec d.adj).trans (cycle_iff d))

end ChapterOneCheck.Warshall

namespace ChapterOneCheck.Euler
open Polynomial Relation Warshall

local instance (g : Graph) : DecidableRel g.simple.Adj :=
  fun i j => inferInstanceAs (Decidable (g.adj i j = true))

/-- Count the selected vertices in a row. One scan for selection,
one for the length. Each possible selection includes two vertex addresses,
a copy of the selected index, counter scans and the Boolean gate. -/
def degree (g : Graph) (i : Fin g.n) : ℕ × ℕ :=
  (((List.finRange g.n).filter (g.adj i)).length, g.n*(6*g.n.size+6)+g.n.size+2)

lemma degree_spec (g : Graph) (i : Fin g.n) : (degree g i).1 = g.simple.degree i := by
  unfold degree
  rw [SimpleGraph.degree, ← List.toFinset_card_of_nodup
    ((List.nodup_finRange g.n).filter (g.adj i))]
  suffices ((List.finRange g.n).filter (g.adj i)).toFinset = g.simple.neighborFinset i by
    exact congrArg Finset.card this
  ext j
  simp [Graph.simple]

def par (g : Graph) (i : Fin g.n) : Test :=
  let d := degree g i
  (decide (d.1 % 2 = 0), d.2+g.n.size+1)

def meet (g : Graph) (r : Grid g.n) (i j : Fin g.n) : Test :=
  let a := degree g i
  let b := degree g j
  (decide (a.1 = 0) || decide (b.1 = 0) || decide (j = i) || get r i j,
    a.2+b.2+5*g.n.size+6)

def verify (g : Graph) : Test :=
  let z := closure g.adj
  let p := every (par g)
  let h := every fun i => every (meet g z.1 i)
  (decide (0 < g.n) && (p.1 && h.1), z.2+p.2+h.2+g.n.size+3)

lemma meet_spec (g : Graph) (i j : Fin g.n) :
    (meet g (closure g.adj).1 i j).1 = true ↔
    0 < g.simple.degree i → 0 < g.simple.degree j → g.simple.Reachable i j := by
  simp only [meet, Bool.or_eq_true, decide_eq_true_eq, degree_spec, closure_spec,
    SimpleGraph.reachable_iff_reflTransGen, reflTransGen_iff_eq_or_transGen]
  change ((_ ∨ _) ∨ _) ∨ TransGen g.simple.Adj i j ↔ _
  by_cases a : g.simple.degree i = 0
  · simp [a]
  by_cases b : g.simple.degree j = 0
  · simp [b]
  simp [a,b,Nat.pos_of_ne_zero a,Nat.pos_of_ne_zero b]

lemma spec (g : Graph) : (verify g).1 = true ↔ HasTour g.simple := by
  rw [criterion]
  simp only [verify, Bool.and_eq_true,decide_eq_true_eq,every_spec,par,degree_spec,meet_spec,
    Nat.even_iff,Joined,Fin.pos_iff_nonempty]

noncomputable def budget : Polynomial ℕ :=
  let d := X*(6*X+6)+X+2
  timePoly + (X*(d+X+1+X+2)+1) +
    (X*(X*(d+d+5*X+6+X+2)+1+X+2)+1) + X + 3

lemma cost (g : Graph) : (verify g).2 ≤ budget.eval (graphBits g.n) := by
  let s := graphBits g.n
  let d := s*(6*s+6)+s+2
  have hn : g.n ≤ s := vertices _
  have hl := (size_le g.n).trans hn
  have hd (i) : (degree g i).2 ≤ d := by
    simp only [degree,d]
    gcongr
  have hz : (closure g.adj).2 ≤ timePoly.eval s := by
    have h := (costs g.adj).1
    unfold inspect at h
    dsimp only at h
    unfold s
    omega
  have hp : (every (par g)).2 ≤ s*(d+s+1+s+2)+1 := by
    refine (every_cost (t := d+s+1) (fun i => ?_)).trans ?_
    · simp only [par]
      exact Nat.add_le_add (Nat.add_le_add (hd i) hl) le_rfl
    · gcongr
  have hm := pair_cost (meet g (closure g.adj).1) (t := d+d+5*s+6) hn
    (fun i j => by simp only [meet]; gcongr <;> apply hd)
  simpa only [budget,eval_add,eval_mul,eval_X,eval_one,eval_ofNat,verify,d,s] using
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hz hp) hm) hl) (le_refl 3)

theorem exercise_1_12_v :
    (problem (fun g : Graph => graphBits g.n) (fun g => HasTour g.simple)).inNP ∧
    (problem (fun g : Graph => graphBits g.n) (fun g => HasTour g.simple)).inCoNP :=
  both verify budget cost spec

end ChapterOneCheck.Euler
