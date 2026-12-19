/-
Authors: Yankun Wang
-/

import ErdosStrausCongruences_Lopez_2024.ESExperiment.Base
import ErdosStrausCongruences_Lopez_2024.Work.Bounds
import ErdosStrausCongruences_Lopez_2024.Work.DivisorAlignment
import ErdosStrausCongruences_Lopez_2024.Work.SigmaSource
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
The 57 source entries, expressed as typed goals rather than assumed theorems.
Defining a Prop introduces no axiom and proves none of its mathematical claims.
Source context and exact limitations are recorded in the accompanying manifest.
All polynomial subtraction is in Int, not truncated Nat subtraction.
-/
namespace ESExperiment

def OrderedSolution (p x y z : Nat) : Prop := Solution p x y z ∧ x ≤ y ∧ y ≤ z
def Egyptian2 (r : ℚ) : Prop :=
  0 < r ∧ ∃ y z : Nat, 0 < y ∧ 0 < z ∧ r = 1 / y + 1 / z
def ACongruence (p d : Nat) : Prop :=
  ∃ n : Nat, 0 < n ∧ (4 * d * n - 1) ∣ p + 4 * d
def PrimeABCover : Prop :=
  ∀ p : Nat, Nat.Prime p → ∃ d : Nat, 0 < d ∧ (ACongruence p d ∨ BCongruence p d)
def ErdosStraus : Prop := ∀ n : Nat, 2 ≤ n → HasES n
def TypeCWith (p u v w : Nat) : Prop :=
  0 < u ∧ 0 < v ∧ 0 < w ∧ Solution p (u * v) (u * w * p) (v * w * p)
def HasTypeC (p : Nat) : Prop := ∃ u v w : Nat, TypeCWith p u v w
def CCongruence (p d : Nat) : Prop :=
  ∃ m : Nat, 0 < m ∧ (4 * d * m - 1) ∣ p + 4 * d ^ 2
def PrimeABCCover : Prop :=
  ∀ p : Nat, Nat.Prime p → ∃ d : Nat, 0 < d ∧
    (ACongruence p d ∨ BCongruence p d ∨ CCongruence p d)
def P (x y t : ℤ) : ℤ := (4 * x * y - 1) * (3 + 4 * t) - 4 * x ^ 2 * y
def Q (x y t : ℤ) : ℤ := (4 * x * y - 1) * (3 + 4 * t) - 4 * y
def R (x y t z : ℤ) : ℤ := (4 * x * y * z - 1) * (3 + 4 * t) - 4 * x ^ 2 * y
def S (x y t : ℤ) : ℤ := R x 1 t y
def InP (p : Nat) : Prop := ∃ x y t : Nat, (p : ℤ) = P x y t
def InQ (p : Nat) : Prop := ∃ x y t : Nat, (p : ℤ) = Q x y t
def InR (p : Nat) : Prop := ∃ x y t z : Nat, (p : ℤ) = R x y t z
def InS (p : Nat) : Prop := ∃ x z t : Nat, (p : ℤ) = R x 1 t z
def QuadraticResidue (a q : Nat) : Prop := ∃ x : Nat, x ^ 2 % q = a % q
def SharedAB (p : Nat) : Prop :=
  ∃ d u v D U V : Nat, TypeAWith p d u v ∧ 0 < D ∧ 0 < U ∧ 0 < V ∧
    4 * (D * (U * V)) = p + U + V ∧
    List.Perm [d * u, d * v, d * u * v] [D * U * V, D * U * p, D * V * p]
def IsTypeATriple (p x y z : Nat) : Prop :=
  ∃ d u v : Nat, TypeAWith p d u v ∧
    List.Perm [x, y, z] [d*u, d*v, d*u*v]
def InheritedSolution (p x y z : Nat) : Prop :=
  ∃ a m X Y Z : Nat, 1 < m ∧ 0 < a ∧ p = m * a ∧
    Solution a X Y Z ∧ x = m * X ∧ y = m * Y ∧ z = m * Z
def SigmaMap (n : ℂ) (v : Fin 6 → ℂ) : Fin 3 → ℂ :=
  ![v 0 * v 1 * v 3, v 0 * v 2 * v 3 * n, v 1 * v 2 * v 3 * n]
def OnSurface (n : ℂ) (v : Fin 3 → ℂ) : Prop :=
  4 * v 0 * v 1 * v 2 = n * (v 1 * v 2 + v 0 * v 2 + v 0 * v 1)
def ConsecutiveChains : Prop :=
  ∀ length : Nat, ∃ start : Nat, 2 ≤ start ∧ ∀ i : Nat, i < length → HasES (start + i)

def PrimeTypeAClassification : Prop := ∀ p d u v : Nat, Nat.Prime p → u ≤ v →
  TypeAWith p d u v → TypeII p (d*u) (d*v) (d*u*v)
def PrimeTypeBClassification : Prop := ∀ p d u v : Nat, Nat.Prime p →
  0 < d → 0 < u → 0 < v → 4*(d*(u*v)) = p+u+v →
  TypeII p (d*u*v) (d*u*p) (d*v*p)

namespace Items

/-- An ordering convention; this goal states that it loses no solutions. -/
def item01 : Prop := ∀ p, HasES p ↔ ∃ x y z, OrderedSolution p x y z
def item02 : Prop := ∀ p, HasES p ↔
  ∃ x y z : Nat, 0 < p ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
    (4 : ℚ) / p = 1 / x + 1 / y + 1 / z
def item03 : Prop := ∀ p x y z : Nat, OrderedSolution p x y z →
  (TypeI p x y z ↔ Nat.gcd p x = 1 ∧ Nat.gcd p y = 1 ∧ Nat.gcd p z = p) ∧
  (TypeII p x y z ↔ Nat.gcd p y = p ∧ Nat.gcd p z = p ∧ Nat.gcd p x = 1)

def item04 : Prop :=
  (∀ k, Nat.Prime (4 * k + 1) → (HasTypeA (4 * k + 1) ↔ ACriterion k)) ∧
  (∀ k w, Nat.Prime (4 * k + 1) → 0 < w → w ∣ k + 1 →
    w % 3 = 2 → HasTypeA (4 * k + 1))
def item05 : Prop := ∀ k t w : Nat, Nat.Prime (4*k+1) →
  0 < w → w ∣ k+1+t → (3+4*t) ∣ w+1 →
  let p := 4*k+1
  let d := (k+1+t)/w
  let n := (w+1)/(3+4*t)
  let u := (1+n*p)/(4*d*n-1)
  TypeAWith p d u (n*p)

def item06 : Prop := ∀ k w : Nat, w ∣ k + 1 → w % 3 = 2 →
  ∃ q : Nat, Nat.Prime q ∧ q ∣ k + 1 ∧ q % 3 = 2
/-- Coprimality is for the constructed witnesses, not arbitrary composite representations. -/
def item07 : Prop := ∀ k t w : Nat, Nat.Prime (4*k+1) →
  0 < w → w ∣ k+1+t → (3+4*t) ∣ w+1 →
  let p := 4*k+1
  let d := (k+1+t)/w
  let n := (w+1)/(3+4*t)
  let u := (1+n*p)/(4*d*n-1)
  Nat.Coprime u (n*p)

def item08 : Prop := ∀ k d u v : Nat, Nat.Prime (4 * k + 1) → u ≤ v →
  TypeAWith (4 * k + 1) d u v →
  TypeII (4 * k + 1) (d * u) (d * v) (d * u * v)
/-- The proof fragment inherits the preceding nondivisibility hypothesis. -/
def item09 : Prop := ∀ k d u v : Nat, Nat.Prime (4*k+1) →
  ¬ (4*k+1) ∣ d*u → TypeAWith (4*k+1) d u v →
  (4*k+1) ∣ v ∧ TypeII (4*k+1) (d*u) (d*v) (d*u*v)

def item10 : Prop := PrimeTypeAClassification ∧
  OrderedSolution 2 1 2 2 ∧
  (∀ x y z : Nat, OrderedSolution 2 x y z → x=1 ∧ y=2 ∧ z=2) ∧
  ∃ n : Nat, 2 ≤ n ∧ ¬ HasTypeII n

def item11 : Prop :=
  (∀ p, 0 < p → (HasTypeA p ↔ ∃ d u v : Nat,
    0 < d ∧ 0 < u ∧ 0 < v ∧ Solution p (d*u) (d*v) (d*u*v))) ∧
  PrimeTypeAClassification

def item12 : Prop :=
  (∀ n : Nat, 5 ≤ n → Odd n → ¬ 3 ∣ n → n ^ 2 % 24 = 1) ∧
  (∀ p : Nat, Nat.Prime p → 3 < p → p ^ 2 % 24 = 1)
def item13 : Prop := ∀ p d u v m : Nat, Nat.Prime p → 1 < m →
  u ≤ v → TypeAWith p d u v →
  TypeII p (d*u) (d*v) (d*u*v) ∧
  TypeAWith (m*p) (m*d) u v ∧
  Solution (m*p) (m*d*u) (m*d*v) (m*d*u*v) ∧
  m ≤ Nat.gcd (m*p) (m*d*u) ∧
  ¬ TypeII (m*p) (m*d*u) (m*d*v) (m*d*u*v)

def item14 : Prop :=
  (∀ k : Nat, 1 < 4*k+1 → ¬ Nat.Prime (4*k+1) →
    ACriterion k → HasTypeA (4*k+1)) ∧
  HasTypeA 25 ∧ ¬ ACriterion 6 ∧
  (∀ d u v : Nat, TypeAWith 25 d u v →
    ¬ TypeII 25 (d*u) (d*v) (d*u*v))

def item15 : Prop :=
  (∀ p : Nat, p ≤ 9000 → Nat.Prime p → (¬ HasTypeA p ↔ p=193 ∨ p=2521)) ∧
  TypeB 193 ∧ TypeB 2521

def item16 : Prop := Solution 193 50 1930 4825 ∧
  50 = 5 * (2 * 5) ∧ 1930 = 5 * (2 * 193) ∧ 4825 = 5 * (5 * 193)
def item17 : Prop := Solution 2521 638 55462 804199 ∧
  638 = 11 * (2 * 29) ∧ 55462 = 11 * (2 * 2521) ∧ 804199 = 11 * (29 * 2521)
def item18 : Prop := ∀ p : Nat, 0 < p →
  (TypeB p ↔ ∃ d u v : Nat, 0 < d ∧ 0 < u ∧ 0 < v ∧
    Solution p (d * u * v) (d * u * p) (d * v * p))
def item19 : Prop :=
  (∀ p d : Nat, Nat.Prime p → 0 < d → (TypeBAt p d ↔ BCongruence p d)) ∧
  (∀ p : Nat, Nat.Prime p → (TypeB p ↔ ∃ d : Nat, 0 < d ∧ BCongruence p d)) ∧
  PrimeTypeBClassification

def item20 : Prop :=
  (∀ p : Nat, 0 < p → (TypeB p ↔ ∃ d : Nat, 0 < d ∧ BCongruence p d)) ∧
  (∃ d u v : Nat, 0 < d ∧ 0 < u ∧ 0 < v ∧
    4*(d*(u*v)) = 6+u+v ∧
    Solution 6 (d*u*v) (d*u*6) (d*v*6) ∧
    ¬ TypeII 6 (d*u*v) (d*u*6) (d*v*6)) ∧
  ¬ TypeB 15 ∧ PrimeTypeAClassification ∧ PrimeTypeBClassification

def item21 : Prop :=
  (∀ s : Nat, 1 < s → ¬ HasTypeI (s ^ 2) ∧ ¬ HasTypeII (s ^ 2)) ∧
  (∀ s d u v : Nat, 1 < s → TypeAWith (s ^ 2) d u v →
    InheritedSolution (s ^ 2) (d * u) (d * v) (d * u * v))
def item22 : Prop := ∀ s : Nat, 0 < s → ¬ TypeB (s ^ 2)
def item23 : Prop := ∀ d n : Nat, 0 < d → 0 < n →
  jacobiSym (-(n : ℤ)) (4 * d * n - 1) = -1 ∧
  (Nat.Prime (4 * d * n - 1) →
    jacobiSym (n : ℤ) (4 * d * n - 1) = 1 ∧ QuadraticResidue n (4 * d * n - 1))
def item24 : Prop := ∀ k : Nat, Nat.Prime (4*k+1) →
  (TypeB (4*k+1) ↔ IndividualFactorCondition k)

def item25 : Prop := ∀ k : Nat, TypeB (4 * k + 1) ↔ FactorCondition k
def item26 : Prop :=
  (∃ p : Nat, Nat.Prime p ∧ TypeB p) ∧
  (∃ n : Nat, 1 < n ∧ ¬ Nat.Prime n ∧ TypeB n) ∧
  (∃ p m d u v : Nat, Nat.Prime p ∧ 1 < m ∧ 0 < d ∧ 0 < u ∧ 0 < v ∧
    4*(d*(u*v)) = p+u+v ∧
    Solution (m*p) (m*d*u*v) (m*d*u*p) (m*d*v*p) ∧ ¬ TypeB (m*p))

def item27 : Prop := PrimeABCover ∧ (PrimeABCover → ErdosStraus)
def item28 : Prop :=
  (∀ p : Nat, Nat.Prime p → p ≤ 104729 →
    ∃ d : Nat, 0 < d ∧ (ACongruence p d ∨ BCongruence p d)) ∧
  ((Finset.range (104729+1)).filter Nat.Prime).card = 10000 ∧
  Nat.Prime 83449 ∧ ¬ TypeB 83449 ∧
  (∃ x y z X Y Z : Nat, OrderedSolution 83449 x y z ∧
    OrderedSolution 83449 X Y Z ∧ IsTypeATriple 83449 x y z ∧
    IsTypeATriple 83449 X Y Z ∧ TypeII 83449 x y z ∧ TypeII 83449 X Y Z ∧
    (x,y,z) ≠ (X,Y,Z) ∧ ∀ a b c : Nat,
    OrderedSolution 83449 a b c → IsTypeATriple 83449 a b c →
      (a,b,c)=(x,y,z) ∨ (a,b,c)=(X,Y,Z))

def item29 : Prop :=
  (¬ HasTypeA 193 ∧ TypeB 193) ∧ (¬ HasTypeA 2521 ∧ TypeB 2521) ∧
  (¬ HasTypeA 66529 ∧ TypeB 66529) ∧ (¬ TypeB 23929 ∧ HasTypeA 23929)
def item30 : Prop :=
  (∃ d u v : Nat, 0 < d ∧ 0 < u ∧ 0 < v ∧ 4*(d*(u*v)) = 2521+u+v) ∧
  (∀ d u v : Nat, 0 < d → 0 < u → 0 < v →
    4*(d*(u*v)) = 2521+u+v →
    d=11 ∧ ((u=2 ∧ v=29) ∨ (u=29 ∧ v=2))) ∧
  87 = 4*11*2-1 ∧ 1275 = 4*11*29-1 ∧
  87 ∣ 2521+2 ∧ 1275 ∣ 2521+29 ∧
  ¬ Nat.Prime 87 ∧ ¬ Nat.Prime 1275 ∧
  (∀ a : Nat, 1 ≤ a → a ≤ 10 → QuadraticResidue a 2521) ∧
  (∀ p : Nat, Nat.Prime p → p % 840=1 →
    ∀ a : Nat, 1 ≤ a → a ≤ 10 → QuadraticResidue a p)

def item31 : Prop :=
  (∀ (n : ℂ), n ≠ 0 → ∀ v : SigmaSource.Coordinates,
    SigmaSource.projection n v = (v.a*v.b*v.d, v.a*v.c*v.d*n, v.b*v.c*v.d*n)) ∧
  (∀ (n x y z : ℂ), n ≠ 0 → (SigmaSource.Surface n x y z ↔
    4*x*y*z = n*(y*z+x*z+x*y))) ∧
  (∀ (n : ℂ), n ≠ 0 → ∀ v : SigmaSource.Coordinates,
    4*v.a*v.b*v.c*v.d = v.a+v.b+n*v.c →
    SigmaSource.Surface n (v.a*v.b*v.d) (v.a*v.c*v.d*n) (v.b*v.c*v.d*n)) ∧
  (∀ (n : ℂ), n ≠ 0 → ∀ domain : Set SigmaSource.Coordinates,
    (∀ v ∈ domain, 4*v.a*v.b*v.c*v.d = v.a+v.b+n*v.c) →
    ∃ Pi : domain → SigmaSource.SurfacePoint n,
      ∀ v, (Pi v).val =
        (v.val.a*v.val.b*v.val.d,v.val.a*v.val.c*v.val.d*n,v.val.b*v.val.c*v.val.d*n))

def item32 : Prop :=
  (∀ n b c d : Nat, 0<n → 0<b → 0<c → 0<d →
    4*b*c*d = 1+b+n*c → TypeAWith n d b (c*n)) ∧
  (∀ n a c d : Nat, 0<n → 0<a → 0<c → 0<d →
    4*a*c*d = a+1+n*c → TypeAWith n d a (c*n)) ∧
  (∀ n a b d : Nat, 0<n → 0<a → 0<b → 0<d →
    4*a*b*d = a+b+n → TypeBAt n d) ∧
  (∀ n a b c d : Nat, 0<n → 0<a → 0<b → 0<c → 0<d →
    4*a*b*c*d = a+b+n*c →
    (TypeII n (a*b*d) (a*c*d*n) (b*c*d*n) ↔ Nat.gcd n (a*b*d)=1)) ∧
  (∀ p a b c d : Nat, Nat.Prime p → 0<a → 0<b → 0<c → 0<d →
    4*a*b*c*d = a+b+p*c → Nat.gcd p (a*b*d)=1) ∧
  (∃ n a b c d : Nat, 1<n ∧ ¬ Nat.Prime n ∧ 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧
    4*a*b*c*d = a+b+n*c ∧ Nat.gcd n (a*b*d) ≠ 1)

def item33 : Prop := ∀ p : Nat, Nat.Prime p → p % 4 = 1 →
  (InP p ↔ TypeB p) ∧ (InQ p ↔ HasTypeA p) ∧ (InR p ↔ HasTypeII p)
def item34 : Prop := ∀ x y t : Nat,
  R x y t 1 = P x y t ∧ R 1 y t x = Q x y t

def item35 : Prop :=
  (∀ y t : Nat, P 1 y t = Q 1 y t) ∧
  (∀ x y t : Nat, 0 < y → P x y t = Q x y t →
    0 = P x y t - Q x y t ∧
      P x y t - Q x y t = 4 * (y : ℤ) * (x + 1) * (x - 1)) ∧
  (∀ x y t : Nat, 0 < y → (P x y t = Q x y t ↔ x = 1)) ∧
  (∀ p y t : Nat, Nat.Prime p → (p : ℤ) = P 1 y t → SharedAB p)
def item36 : Prop := item34 ∧ item35
def item37 : Prop :=
  (∀ p d u v : Nat, Nat.Prime p → p % 4 = 1 → TypeAWith p d u v →
    d ≤ (p + 3) / 8) ∧
  (∃ p d u v : Nat, Nat.Prime p ∧ p % 4 = 1 ∧ TypeAWith p d u v ∧ d = (p + 3) / 8)
def item38 : Prop := ∀ k t w : Nat, Nat.Prime (4*k+1) →
  HasTypeA (4*k+1) → 0<w → w ∣ k+1+t → (3+4*t) ∣ w+1 →
  t ≤ (k-1)/3

def item39 : Prop :=
  (∀ u : Nat, let k := 3*u+1
    let t := u
    let w := k+1+t
    0<w ∧ w ∣ k+1+t ∧ (3+4*t) ∣ w+1 ∧ t=(k-1)/3) ∧
  (∃ w : Nat, 0<w ∧ w ∣ 4+1+1 ∧ (3+4*1) ∣ w+1 ∧ 1=(4-1)/3)

def item40 : Prop :=
  (∀ p d u v : Nat, p % 2 = 1 → 0 < d → 0 < u → 0 < v →
    4 * (d * (u * v)) = p + u + v → d ≤ (p + 3) / 8) ∧
  (∀ k t a b : Nat, 0 < a → 0 < b → a * b ∣ k + 1 + t →
    a + b = 3 + 4 * t → t ≤ (k - 1) / 3)
def item41 : Prop :=
  (∀ p d u v : Nat, Nat.Prime p → p % 2 = 1 → 0 < d → 0 < u → 0 < v →
    4 * (d * (u * v)) = p + u + v → d ≤ (p + 3) / 8) ∧
  (∃ p d u v : Nat, Nat.Prime p ∧ p % 2 = 1 ∧ 0 < d ∧ 0 < u ∧ 0 < v ∧
    4 * (d * (u * v)) = p + u + v ∧ d = (p + 3) / 8)
def item42 : Prop := ∀ k t a b : Nat, Nat.Prime (4*k+1) →
  TypeB (4*k+1) → 0<a → 0<b → a ∣ k+1+t → b ∣ k+1+t →
  a+b=3+4*t → t ≤ (k-1)/3

def item43 : Prop :=
  (∀ p d n u : Nat, 0<p → 0<d → 0<n → 0<u →
    (((4*d*n-1) ∣ p+n ∧ u=(p+n)/(4*d*n-1)) ↔
     ((4*d*u-1) ∣ p+u ∧ n=(p+u)/(4*d*u-1)))) ∧
  (∀ p d n : Nat, 0<p → 0<d → 0<n → (4*d*n-1) ∣ p+n →
    let u := (p+n)/(4*d*n-1)
    let q := (4*d*p+1)/(4*d*n-1)
    0<u ∧ 0<q ∧ u*(4*d*n-1)=p+n ∧ q=4*d*u-1 ∧
    (4*d*n-1)*q=4*d*p+1 ∧ q ∣ p+u ∧ (p+u)/q=n ∧
    Solution p (d*u*n) (d*u*p) (d*n*p) ∧
    List.Perm [d*u*n,d*u*p,d*n*p] [d*n*u,d*n*p,d*u*p])

def item44 : Prop :=
  (∀ p d n u : Nat, 0<p → 0<d → 0<n → 0<u →
    (((4*d*n-1) ∣ p+n ∧ u=(p+n)/(4*d*n-1)) ↔
     ((4*d*u-1) ∣ p+u ∧ n=(p+u)/(4*d*u-1)))) ∧
  (∀ p d n : Nat, 0<p → 0<d → 0<n → (4*d*n-1) ∣ p+n →
    SwapWitness p d (SwapWitness p d n)=n ∧
    let u := SwapWitness p d n
    Solution p (d*u*n) (d*u*p) (d*n*p) ∧
    List.Perm [d*u*n,d*u*p,d*n*p] [d*n*u,d*n*p,d*u*p])

def item45 : Prop :=
  (∀ p d u v : Nat, 0 < d → 0 < u → 0 < v →
    4 * (d * (u * v)) = p + u + v →
    (4 * d * u - 1) ∣ p + u ∧ (4 * d * v - 1) ∣ p + v) ∧
  (87 ∣ 2521 + 2 ∧ 1275 ∣ 2521 + 29)
def item46 : Prop := ∀ p : Nat, Nat.Prime p →
  (SharedAB p ↔ ∃ d : Nat, 0 < d ∧ (4 * d - 1) ∣ p + 1)
def item47 : Prop := item33 ∧ item34 ∧
  (∀ x z t : Nat, R x 1 t z = (4*(x:ℤ)*z-1)*(3+4*(t:ℤ))-4*(x:ℤ)^2) ∧
  (∀ p x y t : Nat, Nat.Prime p → p%4=1 →
    (p:ℤ)=R 1 y t x → HasTypeA p) ∧
  (∀ p x y t : Nat, Nat.Prime p → p%4=1 →
    (p:ℤ)=R x y t 1 → TypeB p)

def item48 : Prop := ∀ k : Nat,
  (InS (4 * k + 1) ↔ ∃ d : Nat, 0 < d ∧ CCongruence (4 * k + 1) d) ∧
  ((∃ d : Nat, 0 < d ∧ CCongruence (4 * k + 1) d) ↔ HasTypeC (4 * k + 1)) ∧
  (HasTypeC (4 * k + 1) ↔ ∃ t a b : Nat,
    0 < a ∧ 0 < b ∧ a * b = k + 1 + t ∧ (3 + 4 * t) ∣ a + b)
def item49 : Prop := ∀ k d m : Nat, 0 < d → 0 < m →
  (4 * d * m - 1) ∣ (4 * k + 1) + 4 * d ^ 2 →
  let q := 4 * d * m - 1
  let u := d * m
  jacobiSym (-1) q = -1 ∧ ¬ QuadraticResidue (4 * k + 1) q ∧
  ∃ x : Nat, 0 < x ∧ x < q ∧
    (x ^ 2 + (4 * k + 1)) % q = 0 ∧
    ((q - x) ^ 2 + (4 * k + 1)) % q = 0 ∧
    ((Even x ∧ ¬ Even (q - x) ∧ 0 < x / 2 ∧ x / 2 ∣ u) ∨
      (Even (q - x) ∧ ¬ Even x ∧ 0 < (q - x) / 2 ∧ (q - x) / 2 ∣ u))
def item50 : Prop := PrimeABCCover ∧ (PrimeABCCover → ErdosStraus)
def item51 : Prop :=
  (∀ x y t : Nat, S x y t - P x y t = 4*(x:ℤ)^2*((y:ℤ)-1)) ∧
  (∀ s t : Nat, 1≤s → ∃ a b : Nat, 0<a ∧ 0<b ∧
    (a:ℤ)=P 1 ((s:ℤ)+1) t ∧ (b:ℤ)=S 1 ((s:ℤ)+1) t ∧
    a%4=1 ∧ b%4=1 ∧ b=a+4*s ∧ HasES a ∧ HasES b) ∧
  (∀ s : Nat, 1≤s → ∀ bound : Nat, ∃ a b : Nat,
    bound<a ∧ a%4=1 ∧ b%4=1 ∧ b=a+4*s ∧ HasES a ∧ HasES b)

def item52 : Prop := ConsecutiveChains
def item53 : Prop := ConsecutiveChains
def item54 : Prop := ∀ k : Nat,
  HasTypeII (4 * k + 1) ↔ ∃ d : Nat, 0 < d ∧
    Nat.gcd (4 * k + 1) (k + d) = 1 ∧ Egyptian2 (((4 * d - 1 : Nat) : ℚ) / (k + d))
def item55 : Prop :=
  (∀ p : Nat, Nat.Prime p → (HasTypeA p ↔ ∃ d : Nat, 0<d ∧ ACongruence p d)) ∧
  (∀ p d u v : Nat, Nat.Prime p → TypeAWith p d u v → Nat.Coprime u v) ∧
  PrimeTypeAClassification

def item56 : Prop := ∀ p d : Nat, 0 < p → 0 < d →
  ((∃ u v : Nat, 0 < u ∧ 0 < v ∧
    (4 : ℚ) / p = 1 / (d * u * v : ℚ) + 1 / (d * u * p : ℚ) + 1 / (d * v * p : ℚ)) ↔
    BCongruence p d)
def item57 : Prop := ∀ r : ℚ, Egyptian2 r ↔
  0 < r ∧ ∃ y z : Nat, 0 < y ∧ 0 < z ∧ r = 1 / y + 1 / z

end Items
end ESExperiment
