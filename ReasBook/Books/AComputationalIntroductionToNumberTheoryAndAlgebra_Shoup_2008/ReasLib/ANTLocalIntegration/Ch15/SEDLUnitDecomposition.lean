/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.SmoothRelations
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Complement
import Mathlib.Tactic
@[expose] public section
noncomputable section
open scoped ENNReal
namespace ANTLocal.Ch15.SEDLUnits
open ANTLocal.SmoothRelations

/-- The source's q-torsion generator and q-th power subgroup really are
complementary. This uses q squared not dividing p minus one. -/
theorem complementary (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hq:q∣p-1) (hqs:¬q^2∣p-1) (γ:(ZMod p)ˣ) (hγ:orderOf γ=q) :
    (Subgroup.zpowers γ).IsComplement' (powMonoidHom q : (ZMod p)ˣ →* (ZMod p)ˣ).range := by
  have hcard:Nat.card (ZMod p)ˣ=p-1:=by
    rw [Nat.card_eq_fintype_card,ZMod.card_units]
  have gc:Nat.card (Subgroup.zpowers γ)=q:=by rw [Nat.card_zpowers,hγ]
  have hc:Nat.card (powMonoidHom q : (ZMod p)ˣ →* (ZMod p)ˣ).range=(p-1)/q:=by
    rw [IsCyclic.card_powMonoidHom_range,hcard,Nat.gcd_eq_right hq]
  apply Subgroup.isComplement'_of_coprime
  · rw [gc,hc,hcard]
    exact Nat.mul_div_cancel' hq
  · rw [gc,hc]
    apply (Fact.out : q.Prime).coprime_iff_not_dvd.mpr
    intro hd
    apply hqs
    rw [pow_two]
    exact (Nat.mul_dvd_mul_left q hd).trans (by rw [Nat.mul_div_cancel' hq])

/-- Correct decomposition, with inverse furnished by the actual
complementary subgroups, not by assuming every unit is a q-th power. -/
def decomposition (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hq:q∣p-1) (hqs:¬q^2∣p-1) (γ:(ZMod p)ˣ) (hγ:orderOf γ=q) :
    (ZMod p)ˣ ≃ (Subgroup.zpowers γ) × (powMonoidHom q : (ZMod p)ˣ →* (ZMod p)ˣ).range :=
  (complementary p q hq hqs γ hγ).equiv

theorem decomposition_product (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hq:q∣p-1) (hqs:¬q^2∣p-1) (γ:(ZMod p)ˣ) (hγ:orderOf γ=q) (u:(ZMod p)ˣ) :
    ((decomposition p q hq hqs γ hγ u).1:(ZMod p)ˣ)*
      ((decomposition p q hq hqs γ hγ u).2:(ZMod p)ˣ)=u :=
  (complementary p q hq hqs γ hγ).equiv_fst_mul_equiv_snd u

/-- Every source candidate value has a real preimage in the sampling
variables: an exponent modulo q and a q-th power of a unit. -/
theorem sample_surjective (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hq:q∣p-1) (hqs:¬q^2∣p-1) (γ:(ZMod p)ˣ) (hγ:orderOf γ=q) :
    Function.Surjective (fun x:Fin q × (ZMod p)ˣ => γ^x.1.val*x.2^q) := by
  intro u
  let v:=decomposition p q hq hqs γ hγ u
  obtain ⟨r,hr,he⟩:∃r:ℕ,r<q∧γ^r=(v.1:(ZMod p)ˣ) := by
    obtain ⟨r,hr,he⟩:∃r:ℕ,r<orderOf γ∧γ^r=(v.1:(ZMod p)ˣ) :=
      by
        simpa only [Finset.mem_image,Finset.mem_range] using
          (isOfFinOrder_of_finite γ).mem_zpowers_iff_mem_range_orderOf.mp v.1.property
    exact ⟨r,hγ ▸ hr,he⟩
  obtain ⟨d,hd⟩:=v.2.property
  refine ⟨(⟨r,hr⟩,d),?_⟩
  change γ^r*d^q=u
  rw [he,show d^q=(v.2:(ZMod p)ˣ) from hd]
  exact decomposition_product p q hq hqs γ hγ u

end ANTLocal.Ch15.SEDLUnits
end
