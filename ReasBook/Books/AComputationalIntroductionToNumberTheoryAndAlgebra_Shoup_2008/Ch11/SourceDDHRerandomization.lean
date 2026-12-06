/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.SourceDiscreteLog
public import Mathlib.Data.Nat.ModEq
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace AntStatements.Ch11
attribute [local instance] Classical.propDecidable

/-- Exponent addition is represented multiplicatively, rather than incorrectly using residue-ring multiplication. -/
def sourceRhoHom {G : Type*} [CommGroup G] (q : ℕ) [NeZero q]
    (γ α γT αT : G) (hγ : γ ^ q = 1) (hα : α ^ q = 1)
    (hγT : γT ^ q = 1) (hαT : αT ^ q = 1) :
    Multiplicative (ZMod q × ZMod q) →* G × G where
  toFun x := (γ ^ x.toAdd.1.val * γT ^ x.toAdd.2.val,
    α ^ x.toAdd.1.val * αT ^ x.toAdd.2.val)
  map_one' := by sorry
  map_mul' := by sorry

/-- Four-scalar DDH rerandomization; the first scalar is nonzero, the other three are uniform field elements. -/
def sourceDDHRandomize {p q : ℕ} [NeZero p] [NeZero q] (γ : (ZMod p)ˣ)
    (Γ : (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ)
    (key : (ZMod q)ˣ × ZMod q × ZMod q × ZMod q) :
    (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ :=
  let r : ZMod q := key.1
  let s := key.2.1
  let t := key.2.2.1
  let u := key.2.2.2
  (Γ.1 ^ r.val * γ ^ s.val, Γ.2.1 ^ t.val * γ ^ u.val,
    Γ.2.2 ^ (r*t).val * Γ.1 ^ (r*u).val * Γ.2.1 ^ (s*t).val * γ ^ (s*u).val)

def sourceDDHRandomizedLaw {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (γ : (ZMod p)ˣ) (Γ : (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ) :
    PMF ((ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ) :=
  (PMF.uniformOfFintype ((ZMod q)ˣ × ZMod q × ZMod q × ZMod q)).map
    (sourceDDHRandomize γ Γ)

end AntStatements.Ch11
