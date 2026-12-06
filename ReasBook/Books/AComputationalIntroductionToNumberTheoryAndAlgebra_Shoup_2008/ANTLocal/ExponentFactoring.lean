/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomIntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Primality
public import Mathlib.NumberTheory.ArithmeticFunction.Carmichael
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Data.Nat.GCD.BigOperators
@[expose] public section
noncomputable section
namespace ANTLocal.ExponentFactoring
open ANTLocal.Primality
attribute [local instance] Classical.propDecidable
abbrev reducedTotient : ℕ → ℕ := ArithmeticFunction.carmichael
def twoExp (f : ℕ) : ℕ := f.factorization 2
def oddPart (f : ℕ) : ℕ := f/2^twoExp f
def ProperFactor (n d : ℕ) : Prop := 1<d ∧ d<n ∧ d∣n
def signedPowerPreimage (n exponent : ℕ) : Subgroup (ZMod n)ˣ :=
  (Subgroup.zpowers (-1)).comap (powMonoidHom exponent)
def blumTrial (n f a : ℕ) : Option ℕ :=
  let d := Nat.gcd a n
  if d≠1 then some d else
    let b := (a:ZMod n)^oddPart f
    let d' := Nat.gcd (b.val+1) n
    if 1<d' ∧ d'<n then some d' else none
def squareLoop (n : ℕ) : ℕ → ZMod n → Option ℕ
  | 0, _ => none
  | fuel+1, b =>
      let d := Nat.gcd (b.val+1) n
      if 1<d ∧ d<n then some d else squareLoop n fuel (b^2)
def trial (n f a : ℕ) : Option ℕ :=
  let d := Nat.gcd a n
  if d≠1 then some d else squareLoop n (twoExp f) ((a:ZMod n)^oddPart f)
def successfulBases (n f : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (n-1)).filter (fun a => ∃ d, trial n f a=some d ∧ ProperFactor n d)
def blumSuccessfulBases (n f : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (n-1)).filter (fun a => ∃ d, blumTrial n f a=some d ∧ ProperFactor n d)
def maximumH {n r : ℕ} (F : OddFactorization n r) : ℕ :=
  (List.ofFn (componentH F)).foldl max 0
def mainExponent {n r : ℕ} (F : OddFactorization n r) (f : ℕ) : ℕ :=
  oddPart f*2^(maximumH F-1)
theorem componentPow_dvd {n r : ℕ} (F : OddFactorization n r) (i : Fin r) :
    F.p i ^ F.e i ∣ n :=
  (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans
    ⟨1, by simpa only [Nat.mul_one] using F.product_eq⟩

theorem pairwise_componentPow_coprime {n r : ℕ} (F : OddFactorization n r) :
    Pairwise (fun i j : Fin r ↦ (F.p i ^ F.e i).Coprime (F.p j ^ F.e j)) := by
  intro i j hij
  apply Nat.Coprime.pow
  apply (F.prime i).coprime_iff_not_dvd.mpr
  intro hd
  exact hij (F.distinct (((F.prime j).dvd_iff_eq (F.prime i).ne_one).mp hd).symm)

def factorProjection {n r : ℕ} (F : OddFactorization n r) (i : Fin r) :
    (ZMod n)ˣ →* (ZMod (F.p i ^ F.e i))ˣ :=
  Units.map (ZMod.castHom (componentPow_dvd F i) _).toMonoidHom

def crt {n r : ℕ} (F : OddFactorization n r) :
    (ZMod n)ˣ →* (Π i : Fin r, (ZMod (F.p i^F.e i))ˣ) where
  toFun a := fun i => factorProjection F i a
  map_one' := by funext i; exact map_one (factorProjection F i)
  map_mul' a b := by funext i; exact map_mul (factorProjection F i) a b
/-- Chinese remaindering along the actual indexed prime-power factorization. -/
noncomputable def crtEquiv {n r : ℕ} (F : OddFactorization n r) :
    (ZMod n)ˣ ≃* (Π i : Fin r, (ZMod (F.p i ^ F.e i))ˣ) :=
  (Units.mapEquiv ((ZMod.ringEquivCongr F.product_eq).trans
    (ZMod.prodEquivPi (fun i ↦ F.p i ^ F.e i) (pairwise_componentPow_coprime F))).toMulEquiv).trans
    MulEquiv.piUnits

theorem crtEquiv_apply {n r : ℕ} (F : OddFactorization n r) (a : (ZMod n)ˣ) :
    crtEquiv F a = crt F a := by
  funext i
  apply Units.ext
  let θ := (ZMod.ringEquivCongr F.product_eq).trans
    (ZMod.prodEquivPi (fun i ↦ F.p i ^ F.e i) (pairwise_componentPow_coprime F))
  change θ a.val i = ZMod.castHom (componentPow_dvd F i) _ a.val
  let hom := (Pi.evalRingHom (fun j : Fin r ↦ ZMod (F.p j ^ F.e j)) i).comp θ.toRingHom
  exact RingHom.congr_fun (Subsingleton.elim hom _) a.val

def componentImage {n r : ℕ} (F : OddFactorization n r) (f : ℕ) (i : Fin r) :
    Subgroup (ZMod (F.p i^F.e i))ˣ := (powMonoidHom (mainExponent F f)).range
def FactorList (n : ℕ) (out : List ℤ) : Prop :=
  ∃ ps : List ℕ, (∀ p∈ps, p.Prime) ∧ ps.prod=n ∧ out=ps.map Int.ofNat
end ANTLocal.ExponentFactoring
