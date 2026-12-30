/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_7.ch7_sec7_7_exercise_7_22.Select

/-! Materialized layers. The table of results is evaluated before its
values and bills are projected. Neither projection calls the producer. -/
namespace Mix722.Machine
variable {n : ℕ}

def collect {α : Type} (L : ℕ) (f : Fin n → α × ℕ) : Vector α n × ℕ :=
  let cache := Vector.ofFn f
  (cache.map Prod.fst, scan L + ∑ i, ((cache.get i).2 + 3*scan L))

@[simp] lemma collect_get {α : Type} (L : ℕ) (f : Fin n → α × ℕ) (i : Fin n) :
    ((collect L f).1.get i) = (f i).1 := by simp [collect]

/-- Initialization, then counter, write and projection transfers per slot.
If a slot holds a whole row, a full scan still pays for that row. -/
def batch (L w : ℕ) := scan L + L*(w+3*scan L)

lemma collect_work {α : Type} {L w : ℕ} {f : Fin n → α × ℕ} (hn : n ≤ L)
    (h : ∀ i, (f i).2 ≤ w) : (collect L f).2 ≤ batch L w := by
  unfold collect batch
  simp only [Vector.get_ofFn]
  apply Nat.add_le_add_left
  exact (Finset.sum_le_card_nsmul _ _ (w+3*scan L)
    (fun i _ => Nat.add_le_add_right (h i) _)).trans (by
      simp only [Finset.card_univ,Fintype.card_fin,smul_eq_mul]
      exact Nat.mul_le_mul_right _ hn)

variable (b : Fin n → ℚ) (y : Fin (n+1) → ℚ)

def layers (L : ℕ) : ℕ → Table n × ℕ
  | 0 => collect L fun i => collect L fun j => (direct i j,scan L)
  | d+1 =>
    let prev := layers L d
    let next := collect L fun i => collect L fun j =>
      choose b y L prev.1 i j (List.finRange n)
    (next.1,prev.2+next.2)

/-- Extensional agreement with the uncharged routes, including the tie rule. -/
lemma layers_eq (L d : ℕ) (i j : Fin n) :
    atPair (layers b y L d).1 i j = routes b y d i j := by
  induction d generalizing i j with
  | zero => simp [atPair,layers,routes]
  | succ d ih =>
    rw [layers,routes]
    simp only [atPair,collect_get,choose_eq,choices,Vector.get_ofFn]
    simp only [atPair] at ih ⊢
    simp only [ih]

def cellBill (L : ℕ) := scan L + L*trial L
def layerBill (L : ℕ) := batch L (batch L (cellBill L))
def allLayers (L : ℕ) := (L+1)*layerBill L

lemma layer_bound (d : ℕ) (hd : d ≤ n) :
    let L := size b y
    let T := layers b y L d
    (∀ i j, (atPair T.1 i j).length ≤ d+1) ∧ T.2 ≤ (d+1)*layerBill L := by
  have hn := n_le b y
  induction d with
  | zero =>
    constructor
    · intro i j
      simp only [atPair,layers,collect_get]
      unfold direct
      split <;> simp
    · simp only [layers,Nat.zero_add,one_mul]
      exact collect_work hn fun _ => collect_work hn fun _ => Nat.le_add_right _ _
  | succ d ih =>
    obtain ⟨ht,hw⟩ := ih (by omega)
    have hc (i j : Fin n) := choose_bound b y (layers b y (size b y) d).1 i j
      (List.finRange n) (d+1) hd ht
    simp only [layers]
    constructor
    · intro i j
      simp only [atPair,collect_get]
      exact (hc i j).1
    · rw [Nat.succ_mul _ (layerBill _)]
      apply Nat.add_le_add hw
      refine collect_work hn fun i => collect_work hn fun j => ?_
      have h := (hc i j).2
      rw [List.length_finRange] at h
      exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hn) _)

theorem layers_spec :
    let L := size b y
    let T := layers b y L n
    (∀ i j, atPair T.1 i j = routes b y n i j) ∧
    (∀ i j, (atPair T.1 i j).length ≤ n+1) ∧ T.2 ≤ allLayers L :=
  ⟨layers_eq b y _ _,(layer_bound b y n le_rfl).1,(layer_bound b y n le_rfl).2.trans
    (Nat.mul_le_mul_right _ (Nat.succ_le_succ (n_le b y)))⟩

end Mix722.Machine
