/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFResidueLaw
import Mathlib.Tactic

/-! Replacing uniform units by uniform residues affects rejection times
only by input-length factors. The proof holds for every positive n;
it does not need a prime-number theorem or an asymptotic totient bound. -/
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal
namespace ANTLocal.Ch15.SEFResidues
open AntStatements.Ch15
attribute [local instance] Classical.propDecidable

private theorem telescopes (s : Finset ℕ) (large : ∀ p∈s, 2 ≤ p) :
    (∏ p∈s,p) ≤ (s.card+1)*∏ p∈s,(p-1) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s before ih =>
    have absent : a∉s := fun h => lt_irrefl _ (before a h)
    have hi := large a (Finset.mem_insert_self ..)
    have lo (p : ℕ) (hp : p∈s) := large p (Finset.mem_insert_of_mem hp)
    have prior := ih lo
    have card := Finset.card_le_card (t:=Finset.Ico 2 a) (s:=s)
      (fun p hp => Finset.mem_Ico.mpr ⟨lo p hp,before p hp⟩)
    rw [Nat.card_Ico] at card
    have aa : a*(s.card+1) ≤ (s.card+1+1)*(a-1) := by
      obtain ⟨v,rfl⟩ : ∃ v, a=v+2 := ⟨a-2,by omega⟩
      have vcard : s.card ≤ v := by omega
      have one : v+2-1=v+1 := by omega
      rw [one];nlinarith
    rw [Finset.prod_insert absent,Finset.prod_insert absent,Finset.card_insert_of_notMem absent]
    calc
      a*(∏ p∈s,p) ≤ a*((s.card+1)*∏ p∈s,(p-1)) := Nat.mul_le_mul_left _ prior
      _ = (a*(s.card+1))*∏ p∈s,(p-1) := by ring
      _ ≤ ((s.card+1+1)*(a-1))*∏ p∈s,(p-1) := Nat.mul_le_mul_right _ aa
      _ = _ := by ring

theorem n_le_totient_length (n : ℕ) (pos : 0<n) : n ≤ n.totient*(n.size+1) := by
  let S := n.primeFactors
  have each (p : ℕ) (hp : p∈S) : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  have card : S.card ≤ n.size := by
    have exp : 2^S.card ≤ (∏ p∈S,p) := by
      rw [← Finset.prod_const (s:=S) (2:ℕ)]
      exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) each
    have small := Nat.le_of_dvd pos (Nat.prod_primeFactors_dvd n)
    have lt : 2^S.card < 2^n.size := exp.trans_lt (small.trans_lt (Nat.lt_size_self n))
    exact ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp lt).le
  have good : 0 < ∏ p∈S,(p-1) := Finset.prod_pos (f:=fun p => p-1) (fun p h => by have := each p h;omega)
  have compare := Nat.mul_le_mul_left n.totient (telescopes S each)
  rw [Nat.totient_mul_prod_primeFactors] at compare
  have q : n*(∏ p∈S,(p-1)) ≤ (n.totient*(S.card+1))*(∏ p∈S,(p-1)) := by simpa only [S,Nat.mul_assoc] using compare
  exact (Nat.le_of_mul_le_mul_right q good).trans (Nat.mul_le_mul_left _ (by omega))

private theorem firstCard {n y : ℕ} [NeZero n] (hv : SourceSEFValid n y) :
    Fintype.card (RawPairs n y)=Fintype.card (UnitPairs n y) := Fintype.card_congr (firstEquiv hv)

private theorem fixedCard {n y : ℕ} [NeZero n] (hv : SourceSEFValid n y) (d : (ZMod n)ˣ) :
    Fintype.card (RawAt n y d)=Fintype.card (UnitAt n y d) := Fintype.card_congr (fixedEquiv hv d)

def fraction {T : Type*} [Fintype T] (A : Set T) [Fintype A] : ℝ := (Fintype.card A:ℝ)/Fintype.card T

/-- When the first pair is redrawn together, uniform residue proposals give
the same accepted pairs, with the indicated lower one-attempt mass. -/
theorem first_fraction {n y : ℕ} [NeZero n] (hv : SourceSEFValid n y) :
    fraction (RawPairs n y)=((n.totient:ℝ)/n)^2*fraction (UnitPairs n y) := by
  have hp : (0:ℝ)<n := by exact_mod_cast (show 0<n from NeZero.pos n)
  have ht : (0:ℝ)<n.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos n)
  simp only [fraction,firstCard hv,Fintype.card_prod,ZMod.card,ZMod.card_units_eq_totient,Nat.cast_mul]
  field_simp

/-- After fixing a successful shift, only the proposed root ranges over all
residues, costing one factor n/φ(n) in expected trial count. -/
theorem fixed_fraction {n y : ℕ} [NeZero n] (hv : SourceSEFValid n y) (d : (ZMod n)ˣ) :
    fraction (RawAt n y d)=((n.totient:ℝ)/n)*fraction (UnitAt n y d) := by
  have hp : (0:ℝ)<n := by exact_mod_cast (show 0<n from NeZero.pos n)
  have ht : (0:ℝ)<n.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos n)
  simp only [fraction,fixedCard hv,ZMod.card,ZMod.card_units_eq_totient]
  field_simp

end ANTLocal.Ch15.SEFResidues
