/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EDFOutput
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section
namespace ANTLocal.Ch20.EDFMachine
open Polynomial ANTLocal.Computation
open ANTLocal.Ch20.EqualDegreeOutput (equal_degree_leaf)

variable {F : Type*} [Field F]

/-- The agenda contains a finalized prefix and an active suffix in the same
slot order. Every slot carries a monic polynomial of positive degree. -/
structure FactorAgenda (f : F[X]) (k : ℕ) (finished todo : List F[X]) : Prop where
  product : (finished++todo).prod=f
  positive : ∀ p∈finished++todo, p.Monic ∧ 0 < p.natDegree
  leaves : ∀ p∈finished, Irreducible p ∧ p.natDegree=k

theorem FactorAgenda.initial {f : F[X]} {k : ℕ} (hm : f.Monic) (d : 0 < f.natDegree) :
    FactorAgenda f k [] [f] := by
  refine ⟨by simp,?_,by simp⟩
  intro p hp
  obtain rfl : p=f := by simpa using hp
  exact ⟨hm,d⟩

theorem FactorAgenda.dvd {f p : F[X]} {k : ℕ} {done todo : List F[X]}
    (h : FactorAgenda f k done todo) (hp : p ∈ done++todo) : p ∣ f :=
  h.product ▸ List.dvd_prod hp

theorem FactorAgenda.step_leaf {f p : F[X]} {k : ℕ} {done todo : List F[X]}
    (h : FactorAgenda f k done (p::todo)) (irr : Irreducible p) (deg : p.natDegree=k) :
    FactorAgenda f k (done++[p]) todo := by
  have reorganize : (done++[p])++todo = done++p::todo := by simp [List.append_assoc]
  refine ⟨by simpa only [reorganize] using h.product,by simpa only [reorganize] using h.positive,?_⟩
  intro g hg
  rcases List.mem_append.mp hg with old|last
  · exact h.leaves g old
  · obtain rfl : g=p := by simpa using last
    exact ⟨irr,deg⟩

theorem FactorAgenda.step_split {f p a b : F[X]} {k : ℕ} {done todo : List F[X]}
    (h : FactorAgenda f k done (p::todo)) (identity : a*b=p)
    (ha : a.Monic ∧ 0 < a.natDegree) (hb : b.Monic ∧ 0 < b.natDegree) :
    FactorAgenda f k done (a::todo++[b]) := by
  refine ⟨?_,?_,h.leaves⟩
  · calc
      (done++(a::(todo++[b]))).prod = done.prod*(a*b*todo.prod) := by simp only [List.prod_append,List.prod_cons,List.prod_nil,mul_one]; ring
      _ = f := by rw [identity]; simpa [List.prod_append,mul_assoc] using h.product
  · intro g hg
    change g ∈ done++(a::(todo++[b])) at hg
    simp only [List.mem_append,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hg
    rcases hg with old|rfl|old|rfl
    · exact h.positive _ (by simp [old])
    · exact ha
    · exact h.positive _ (by simp [old])
    · exact hb

theorem degree_of_agenda {ls : List F[X]} (hm : ∀ p∈ls, p.Monic) :
    ls.prod.Monic ∧ ls.prod.natDegree=(ls.map natDegree).sum := by
  induction ls with
  | nil => simp
  | cons p ls ih =>
    have mon := hm p (by simp)
    obtain ⟨hm',deg⟩ := ih (fun p hp => hm p (by simp [hp]))
    exact ⟨mon.mul hm',by rw [List.prod_cons,natDegree_mul mon.ne_zero hm'.ne_zero,deg]; rfl⟩

theorem FactorAgenda.totalDegree {f : F[X]} {k : ℕ} {done todo : List F[X]}
    (h : FactorAgenda f k done todo) :
    ((done++todo).map natDegree).sum=f.natDegree := by
  rw [←(degree_of_agenda (fun p hp => (h.positive p hp).1)).2,h.product]

theorem positive_degree_length (ps : List F[X]) (pos : ∀ p∈ps, 0 < p.natDegree) :
    ps.length ≤ (ps.map natDegree).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have h := pos p (by simp)
    have g := ih (fun q hq => pos q (by simp [hq]))
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem FactorAgenda.slotCount {f : F[X]} {k : ℕ} {done todo : List F[X]}
    (h : FactorAgenda f k done todo) : (done++todo).length ≤ f.natDegree :=
  (positive_degree_length _ (fun p hp => (h.positive p hp).2)).trans_eq h.totalDegree

theorem FactorAgenda.width {f p : F[X]} {k : ℕ} {done todo : List F[X]}
    (h : FactorAgenda f k done todo) (inAgenda : p ∈ done++todo) :
    p.natDegree+1 ≤ f.natDegree+1 := by
  have mono := (degree_of_agenda (fun q hq => (h.positive q hq).1)).1
  have le := Polynomial.natDegree_le_of_dvd (h.dvd inAgenda) (h.product ▸ mono.ne_zero)
  omega

theorem FactorAgenda.current_leaf {f p : F[X]} {k : ℕ} {done todo : List F[X]}
    (h : FactorAgenda f k done (p::todo)) (sf : Squarefree f) (posK : 0 < k)
    (common : ∀ q : F[X], Irreducible q → q ∣ f → q.natDegree=k)
    (small : p.natDegree=k) : Irreducible p := by
  have mem : p∈done++p::todo := by simp
  have dvd := h.dvd mem
  exact (equal_degree_leaf p k 2 (h.positive p mem).1 (sf.squarefree_of_dvd dvd) posK small
    (fun q hq hdiv => common q hq (hdiv.trans dvd))).1

theorem squarefree_list_nodup (ps : List F[X]) (h : Squarefree ps.prod)
    (proper : ∀ q∈ps, ¬IsUnit q) : ps.Nodup := by
  induction ps with
  | nil => simp
  | cons a as ih =>
    have product : Squarefree (a*as.prod) := by simpa using h
    refine List.nodup_cons.mpr ⟨?_,ih product.of_mul_right (fun q hq => proper q (by simp [hq]))⟩
    intro mem
    have twice : a*a ∣ a*as.prod := mul_dvd_mul_left _ (List.dvd_prod mem)
    exact (proper a (by simp)) (product a twice)

def factorSpec (f : F[X]) (k : ℕ) (out : FieldRAM.Output F) : Prop :=
  ∃ factors : List (F[X] × ℕ), ANTLocal.Ch20.factorizationOutput out factors ∧
    (∀ z ∈ factors, z.1.Monic ∧ Irreducible z.1 ∧ z.1.natDegree=k ∧ z.2=1) ∧
    factors.Pairwise (fun a b ↦ a.1 ≠ b.1) ∧ (factors.map Prod.fst).prod=f

noncomputable def denseOutput (ps : List F[X]) (k : ℕ) : FieldRAM.Output F :=
  ⟨(ps.map (fun _ => [k+1,1])).flatten,(ps.map polynomialCoefficients).flatten⟩

theorem FactorAgenda.final_spec {f : F[X]} {k : ℕ} {done : List F[X]}
    (h : FactorAgenda f k done []) (sf : Squarefree f) :
    factorSpec f k (denseOutput done k) := by
  let pairs := done.map (fun x => (x,(1:ℕ)))
  have orig : done.prod=f := by simpa using h.product
  have nd : done.Nodup := squarefree_list_nodup _ (orig.symm ▸ sf)
    (fun p hp => (h.leaves p hp).1.not_isUnit)
  refine ⟨pairs,⟨?_,?_⟩,?_,?_,?_⟩
  · change (done.map fun _ => [k+1,1]).flatten =
      ((pairs.map fun r => [r.1.natDegree+1,r.2])).flatten
    congr 1
    simp only [pairs,List.map_map,Function.comp_apply]
    apply List.map_congr_left
    intro p hp
    change [k+1,1]=[p.natDegree+1,1]
    rw [(h.leaves p hp).2]
  · simp [denseOutput,pairs,List.map_map,Function.comp_def]
  · intro r hr
    obtain ⟨g,here,rfl⟩ := List.mem_map.mp hr
    exact ⟨(h.positive g (by simp [here])).1,(h.leaves g here).1,(h.leaves g here).2,rfl⟩
  · exact List.pairwise_map.mpr nd
  · simpa [pairs,List.map_map,Function.comp_def] using orig

def potential (todo : List F[X]) : ℕ := (todo.map (fun p => p.natDegree^2)).sum

theorem potential_le_degree_sum (ps : List F[X]) :
    potential ps ≤ ((ps.map natDegree).sum)^2 := by
  induction ps with
  | nil => simp [potential]
  | cons p ps ih =>
    change p.natDegree^2+potential ps ≤ (p.natDegree+(ps.map natDegree).sum)^2
    nlinarith [Nat.zero_le (p.natDegree*(ps.map natDegree).sum)]

theorem FactorAgenda.potential_le {f : F[X]} {k : ℕ} {done todo : List F[X]}
    (h : FactorAgenda f k done todo) : potential todo ≤ f.natDegree^2 := by
  have eq := h.totalDegree
  rw [List.map_append,List.sum_append] at eq
  have small : (todo.map natDegree).sum ≤ f.natDegree := by omega
  exact (potential_le_degree_sum todo).trans (Nat.pow_le_pow_left small _)

end ANTLocal.Ch20.EDFMachine
end
