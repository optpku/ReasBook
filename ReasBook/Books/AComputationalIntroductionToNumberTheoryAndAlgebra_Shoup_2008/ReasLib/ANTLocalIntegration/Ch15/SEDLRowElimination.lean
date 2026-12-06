/-
Authors: Yankun Wang
-/

module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic
@[expose] public section
open scoped BigOperators
namespace ANTLocal.Ch15.SEDLElim
variable {K : Type*} [Field K] [DecidableEq K] {n d : ℕ}

/-- Augmented relation matrix over the actual odd or even prime field.
The witness columns start at the identity. A free row has not served as a pivot. -/
structure Rows (K : Type*) (n d : ℕ) where
  value : Fin n → Fin d → K
  witness : Fin n → Fin n → K
  free : Finset (Fin n)

def initial (A : Fin n → Fin d → K) : Rows K n d :=
  ⟨A,fun i j=>if i=j then 1 else 0,Finset.univ⟩

def candidates (s : Rows K n d) (c : Fin d) := s.free.filter fun i=>s.value i c≠0

def pivot (s : Rows K n d) (c : Fin d) : Option (Fin n) :=
  if h:(candidates s c).Nonempty then some ((candidates s c).min' h) else none

theorem pivot_none {s : Rows K n d} {c : Fin d} (h:pivot s c=none) :
    ∀ i∈s.free,s.value i c=0 := by
  intro i hi
  by_contra nz
  have haveOne:(candidates s c).Nonempty:=⟨i,Finset.mem_filter.mpr ⟨hi,nz⟩⟩
  simp [pivot,haveOne] at h

theorem pivot_valid {s : Rows K n d} {c : Fin d} {p : Fin n} (h:pivot s c=some p) :
    p∈s.free ∧ s.value p c≠0 := by
  unfold pivot at h
  split at h
  · cases h;exact Finset.mem_filter.mp (Finset.min'_mem ..)
  · contradiction

/-- For every unmarked non-pivot row, multiply by the nonzero pivot and
subtract its old pivot-column coefficient times the pivot row. This clears
the column without normalizing any row or computing a multiplicative inverse. -/
def clear (s : Rows K n d) (c : Fin d) (p : Fin n) : Rows K n d :=
  let fresh:=s.free.erase p
  let upd {J : Type} (t : Fin n→J→K) i j :=
    if i∈fresh then s.value p c*t i j-s.value i c*t p j else t i j
  ⟨upd s.value,upd s.witness,fresh⟩

def step (s : Rows K n d) (c : Fin d) : Rows K n d :=
  match pivot s c with | none => s | some p => clear s c p

def sweep (s : Rows K n d) (cols : List (Fin d)) : Rows K n d := cols.foldl step s

structure Valid (A : Fin n → Fin d → K) (done_ : List (Fin d)) (s : Rows K n d) : Prop where
  deficit : n ≤ s.free.card+done_.length
  zero : ∀ i∈s.free, ∀ j∈done_, s.value i j=0
  coeff : ∀ i j, ∑ b : Fin n, s.witness i b*A b j=s.value i j
  diagonal : ∀ i∈s.free,s.witness i i≠0
  apart : ∀ i∈s.free,∀ p∈s.free,i≠p → s.witness i p=0

theorem valid_initial (A : Fin n → Fin d → K) : Valid A [] (initial A) := by
  refine ⟨by simp [initial],by simp,?_,by simp [initial],?_⟩
  · intro i j; classical
    simp [initial,ite_mul]
  · intro i _ j _ ne;simp [initial,ne]

theorem valid_step {A : Fin n → Fin d → K} {old : List (Fin d)} {s : Rows K n d}
    (ok : Valid A old s) (c : Fin d) : Valid A (c::old) (step s c) := by
  cases choice : pivot s c with
  | none =>
    simp only [step,choice]
    exact ⟨by have h:=ok.deficit;simp only [List.length_cons];omega,
      fun i hi j hj=>by rcases List.mem_cons.mp hj with rfl|member;exact pivot_none choice i hi;exact ok.zero i hi _ member,
      ok.coeff,ok.diagonal,ok.apart⟩
  | some p =>
    obtain ⟨used,nonzero⟩:=pivot_valid choice
    simp only [step,choice]
    have head := ok.deficit
    refine ⟨?_,?_,?_,?_,?_⟩
    · simp only [clear,Finset.card_erase_of_mem used,List.length_cons]
      have pos:=Finset.card_pos.mpr ⟨p,used⟩;omega
    · intro i hi j hj
      change i∈s.free.erase p at hi
      obtain ⟨ne,mem⟩:=Finset.mem_erase.mp hi
      rcases List.mem_cons.mp hj with rfl|prev
      · simp only [clear,if_pos hi];ring
      · simp [clear,hi,ok.zero i mem _ prev,ok.zero p used _ prev]
    · intro i j
      by_cases mem:i∈s.free.erase p
      · simp only [clear,if_pos mem,sub_mul,Finset.sum_sub_distrib,mul_assoc,←Finset.mul_sum,ok.coeff]
      · simpa only [clear,if_neg mem] using ok.coeff i j
    · intro i hi
      change i∈s.free.erase p at hi
      obtain ⟨ne,mem⟩:=Finset.mem_erase.mp hi
      simp only [clear,if_pos hi,ok.apart p used i mem ne.symm,mul_zero,sub_zero];exact mul_ne_zero nonzero (ok.diagonal i mem)
    · intro i hi b hb ne
      change i∈s.free.erase p at hi
      change b∈s.free.erase p at hb
      obtain ⟨_,im⟩:=Finset.mem_erase.mp hi
      obtain ⟨bp,bm⟩:=Finset.mem_erase.mp hb
      simp [clear,hi,ok.apart i im b bm ne,ok.apart p used b bm bp.symm]

theorem valid_sweep (A : Fin n→Fin d→K) (s : Rows K n d) (done_ cols : List (Fin d))
    (h : Valid A done_ s) : Valid A (cols.reverse++done_) (sweep s cols) := by
  induction cols generalizing s done_ with
  | nil => simpa [sweep] using h
  | cons c tail ih =>
    simpa only [sweep,List.foldl_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
      using ih (step s c) (c::done_) (valid_step h c)

/-- The source has one extra row. Its first remaining non-pivot row gives
a deterministic, nonzero dependency on exponent rows that inspects neither
of the two vectors of sampled discrete-log exponents. -/
theorem kernel {A : Fin n→Fin d→K} (more : d<n) :
    let z:=sweep (initial A) (List.finRange d)
    ∃ i∈z.free, z.witness i i≠0 ∧
      (∀ j : Fin d, ∑ k : Fin n,z.witness i k*A k j=0) ∧ ∀ p∈z.free,i≤p := by
  classical
  let z:=sweep (initial A) (List.finRange d)
  have checked:=valid_sweep A (initial A) [] (List.finRange d) (valid_initial A)
  have num:=checked.deficit
  change n≤z.free.card+((List.finRange d).reverse++[]).length at num
  simp only [List.append_nil,List.length_reverse,List.length_finRange] at num
  have p:z.free.Nonempty:=Finset.card_pos.mp (by omega)
  let i:=z.free.min' p
  have free:i∈z.free:=Finset.min'_mem ..
  refine ⟨i,free,checked.diagonal i free,?_,fun b hb=>Finset.min'_le _ _ hb⟩
  intro j
  exact (checked.coeff i j).trans (checked.zero i free j (by simp))
end ANTLocal.Ch15.SEDLElim
