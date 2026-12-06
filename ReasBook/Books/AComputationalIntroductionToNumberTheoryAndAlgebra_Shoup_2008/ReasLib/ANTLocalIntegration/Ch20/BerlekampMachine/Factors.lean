/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Algorithm_20_6_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Agenda
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.UniqueFactorization

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.B2Machine
open Polynomial UniqueFactorizationMonoid ANTLocal.Computation

variable {F : Type*} [Field F]

/-- All live blocks are represented by their actual monic polynomials. -/
structure BlockAgenda (f : F[X]) (parts : List F[X]) : Prop where
  product : parts.prod = f
  positive : ∀ p ∈ parts, p.Monic ∧ 0 < p.natDegree

theorem BlockAgenda.initial {f : F[X]} (hm : f.Monic) (hp : 0 < f.natDegree) :
    BlockAgenda f [f] :=
  ⟨by simp, fun p h => List.mem_singleton.mp h ▸ ⟨hm,hp⟩⟩

theorem BlockAgenda.totalDegree {f : F[X]} {parts : List F[X]}
    (h : BlockAgenda f parts) : (parts.map natDegree).sum = f.natDegree := by
  rw [←(EDFMachine.degree_of_agenda (fun p hp => (h.positive p hp).1)).2,h.product]

theorem BlockAgenda.slotCount {f : F[X]} {parts : List F[X]}
    (h : BlockAgenda f parts) : parts.length ≤ f.natDegree :=
  (EDFMachine.positive_degree_length _ (fun p hp => (h.positive p hp).2)).trans_eq h.totalDegree

theorem BlockAgenda.dvd {f p : F[X]} {parts : List F[X]}
    (h : BlockAgenda f parts) (hp : p ∈ parts) : p ∣ f :=
  h.product ▸ List.dvd_prod hp

theorem BlockAgenda.width {f p : F[X]} {parts : List F[X]}
    (h : BlockAgenda f parts) (inAgenda : p ∈ parts) : p.natDegree+1 ≤ f.natDegree+1 := by
  apply Nat.succ_le_succ
  have mono := (EDFMachine.degree_of_agenda (fun q hq => (h.positive q hq).1)).1
  exact Polynomial.natDegree_le_of_dvd (h.dvd inAgenda) (h.product ▸ mono.ne_zero)

theorem BlockAgenda.split {f p a b : F[X]} {left right : List F[X]}
    (h : BlockAgenda f (left++p::right)) (identity : a*b=p)
    (ha : a.Monic ∧ 0 < a.natDegree) (hb : b.Monic ∧ 0 < b.natDegree) :
    BlockAgenda f (left++a::(right++[b])) := by
  refine ⟨?_,?_⟩
  · calc
      (left++a::(right++[b])).prod = left.prod*(a*b*right.prod) := by
        simp only [List.prod_append,List.prod_cons,List.prod_nil,mul_one]
        ring
      _ = f := by rw [identity]; simpa [List.prod_append,mul_assoc] using h.product
  · intro g hg
    simp only [List.mem_append,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hg
    rcases hg with old|rfl|old|rfl
    · exact h.positive _ (by simp [old])
    · exact ha
    · exact h.positive _ (by simp [old])
    · exact hb

variable [DecidableEq F]

/-- Splitting may only increase the number of agenda slots. -/
theorem BlockAgenda.slotCount_normalized {f : F[X]} {parts : List F[X]}
    (h : BlockAgenda f parts) : parts.length ≤ (normalizedFactors f).card := by
  have aux (ps : List F[X]) (good : ∀ p∈ps, p.Monic ∧ 0 < p.natDegree) :
      ps.length ≤ (normalizedFactors ps.prod).card := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      have positive := good p (by simp)
      have rest : ∀ q∈ps, q.Monic ∧ 0 < q.natDegree := fun q hq => good q (by simp [hq])
      have mon := (EDFMachine.degree_of_agenda (fun q hq => (rest q hq).1)).1
      have len := ih rest
      have nonempty : 0 < (normalizedFactors p).card := by
        by_contra! hcard
        have hone := (normalizedFactors_eq_zero_iff positive.1.ne_zero).mp (Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard))
        exact (Polynomial.not_isUnit_of_natDegree_pos p positive.2) hone
      rw [List.prod_cons,normalizedFactors_mul positive.1.ne_zero mon.ne_zero,Multiset.card_add]
      simp only [List.length_cons]
      omega
  rw [←h.product]
  exact aux parts h.positive

/-- If the number of slots equals the number of irreducible factors, every
slot has a single normalized irreducible factor. -/
theorem BlockAgenda.irreducible_of_length {f : F[X]} {parts : List F[X]}
    (h : BlockAgenda f parts) (length : parts.length = (normalizedFactors f).card) :
    ∀ p∈parts, Irreducible p := by
  have aux : ∀ (ps : List F[X]), BlockAgenda ps.prod ps →
      ps.length = (normalizedFactors ps.prod).card → ∀ p∈ps, Irreducible p := by
    intro ps
    induction ps with
    | nil => simp
    | cons p ps ih =>
      intro agenda count q hq
      have positive := agenda.positive p (by simp)
      have rest : BlockAgenda ps.prod ps :=
        ⟨rfl,fun x hx => agenda.positive x (by simp [hx])⟩
      have mon := (EDFMachine.degree_of_agenda (fun x hx => (rest.positive x hx).1)).1
      have pnonempty : 0 < (normalizedFactors p).card := by
        by_contra! hcard
        have hone := (normalizedFactors_eq_zero_iff positive.1.ne_zero).mp (Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard))
        exact (Polynomial.not_isUnit_of_natDegree_pos p positive.2) hone
      rw [List.prod_cons,normalizedFactors_mul positive.1.ne_zero mon.ne_zero,Multiset.card_add,List.length_cons] at count
      have nle := rest.slotCount_normalized
      rcases List.mem_cons.mp hq with rfl | hq
      · have one : (normalizedFactors q).card=1 := by omega
        obtain ⟨b,hb⟩ := Multiset.card_eq_one.mp one
        have member : b ∈ normalizedFactors q := by rw [hb];simp
        have assoc : Associated b q := by
          simpa only [hb,Multiset.prod_singleton] using prod_normalizedFactors positive.1.ne_zero
        exact assoc.irreducible (irreducible_of_normalized_factor b member)
      · exact ih rest (by omega) q hq
  exact aux parts ⟨rfl,h.positive⟩ (by rwa [h.product])

noncomputable def packedOutput (ps : List F[X]) : FieldRAM.Output F :=
  ⟨(ps.map fun p => [p.natDegree+1,1]).flatten,(ps.map polynomialCoefficients).flatten⟩

theorem BlockAgenda.finalSpec {f : F[X]} {parts : List F[X]}
    (h : BlockAgenda f parts) (sf : Squarefree f)
    (length : parts.length = (normalizedFactors f).card) :
    CompleteFactorization f (packedOutput parts) := by
  let pairs := parts.map (fun p => (p,(1:ℕ)))
  have irred := h.irreducible_of_length length
  have nd : parts.Nodup := EDFMachine.squarefree_list_nodup _ (h.product.symm ▸ sf)
    (fun p hp => (irred p hp).not_isUnit)
  refine ⟨pairs,⟨?_,?_⟩,?_,List.pairwise_map.mpr nd,?_⟩
  · simp [packedOutput,pairs,List.map_map,Function.comp_def]
  · simp [packedOutput,pairs,List.map_map,Function.comp_def]
  · intro p hp
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
    exact ⟨(h.positive a ha).1,irred a ha,rfl⟩
  · simpa [pairs,List.map_map,Function.comp_def] using h.product

end ANTLocal.Ch20.Berlekamp.B2Machine
end
