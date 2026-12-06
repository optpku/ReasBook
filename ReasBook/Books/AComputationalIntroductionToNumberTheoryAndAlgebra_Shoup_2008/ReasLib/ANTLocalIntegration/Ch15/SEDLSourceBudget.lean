/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLCollectorResult
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch5.Theorem_5_1_2
import Mathlib.Tactic

/-! Chebyshev bounds the actual cutoff scan by the factor-base size times
the modulus bit length, as required by the all-cutoffs contract. -/
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEDLRowPack
open ANTLocal.SmoothRelations
open ANTLocal.IntRAM (bitLength serialize serializeInteger binaryDigits)
open scoped ENNReal

theorem cutoff_size {p y : ℕ} (hy : 2≤y) (yp : y≤p) :
    y≤2*(primeBase y).card*p.size := by
  have four := Nat.primeCountingReal_ge_half_log_two_mul_div_log y hy
  have pc : Nat.primeCountingReal (y:ℝ)=((primeBase y).card:ℝ) := by
    change (Nat.primeCounting ⌊(y:ℝ)⌋₊ : ℝ)=_
    rw [Nat.floor_natCast,←Nat.primesLE_card_eq_primeCounting]
    rfl
  rw [pc] at four
  have pos : 0<Real.log (y:ℝ) := Real.log_pos (by exact_mod_cast (show 1<y by omega))
  have log2 : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have top : (y:ℝ)≤(2:ℝ)^p.size := by exact_mod_cast yp.trans (Nat.lt_size_self p).le
  have bound := Real.log_le_log (show (0:ℝ)<y by positivity) top
  rw [Real.log_pow] at bound
  have pre := (div_le_iff₀ (show 0<2*Real.log (y:ℝ) by positivity)).mp four
  have expanded : (y:ℝ)*Real.log 2≤(2*((primeBase y).card:ℝ)*p.size)*Real.log 2 := calc
    _ ≤ ((primeBase y).card:ℝ)*(2*Real.log y) := pre
    _ ≤ ((primeBase y).card:ℝ)*(2*(p.size*Real.log 2)) := by gcongr
    _ = _ := by ring
  exact_mod_cast (le_of_mul_le_mul_right expanded log2)

theorem packet_size {p q y g a : ℕ} (pos : 0<p) (hq : q≤p) (hy : y≤p) (hg : g≤p) (ha : a≤p) :
    (serialize [p,q,y,g,a]).length≤11+5*p.size := by
  have width (z : ℕ) (uz : z≤p) : (binaryDigits z).length≤p.size := by
    rw [ANT.Ch4.AdaptiveDivision.binaryDigits_width]
    exact max_le (Nat.size_pos.mpr pos) (Nat.size_le_size uz)
  have qw:=width q hq;have yw:=width y hy;have gw:=width g hg;have aw:=width a ha;have pw:=width p le_rfl
  simp [serialize,serializeInteger];omega

/-- Numerical bound for the five-field packet, unary cutoff decoder, prime
table scan, word padding and descriptor writes in the finite prefix. -/
theorem entry_budget {p y n sq yp v : ℕ} (hy : 2≤y) (small : y≤p)
    (packet : n≤11+5*p.size) (qSize : sq≤p.size) (ySize : yp≤p.size) (vSize : v≤p.size) :
    ((5*n+36)+(4*y+9*yp+9)+(5+(y-1)*(10+6*y)))+(26+6*(sq+(v+1)))+125 ≤
      1000*((primeBase y).card+1)^3*(p.size+2)^3 := by
  have cut := cutoff_size hy small
  let k := (primeBase y).card
  change y≤2*k*p.size at cut
  change _≤1000*(k+1)^3*(p.size+2)^3
  calc _ ≤ ((5*(11+5*p.size)+36)+(4*(2*k*p.size)+9*p.size+9)+
      (5+(2*k*p.size)*(10+6*(2*k*p.size))))+(26+6*(p.size+(p.size+1)))+125 := by
        gcongr;omega
       _ ≤ _ := by ring_nf;omega

theorem source_budget {p y fuel : ℕ} (pos : 0<p) (hy : 2≤y)
    (front : fuel≤1000*((primeBase y).card+1)^3*(p.size+2)^3) :
    (fuel:ℝ≥0∞)+(((primeBase y).card+1:ℕ):ℝ≥0∞)*
      (16*(trialCost y (p.size+1):ℝ≥0∞)/smoothDensity (p-1) y)+(exitCost y (p.size+1)+1:ℕ)
    ≤ 100000000*(((primeBase y).card:ℝ≥0∞)^2/smoothDensity (p-1) y+((primeBase y).card:ℝ≥0∞)^3)*
      (bitLength (p:ℤ):ℝ≥0∞)^3 := by
  let k:=(primeBase y).card
  let b:=p.size
  have hk : 1≤k := Finset.card_pos.mpr ⟨2,by simp [primeBase,Nat.prime_two];omega⟩
  have hb : 1≤b := Nat.size_pos.mpr pos
  have k' : k+1≤2*k := by omega
  have b' : b+2≤3*b := by omega
  have bits : bitLength (p:ℤ)=b := by simpa [bitLength,b] using (max_eq_right hb : max 1 b=b)
  have f : fuel≤1000*(k+1)^3*(b+2)^3 := front
  have c1 : 16*(k+1)*trialCost y (p.size+1)≤100000000*k^2*b^3 := by
    change 16*(k+1)*(40000*(k+1)*(b+2)^3)≤_
    calc _ ≤ 16*(2*k)*(40000*(2*k)*(3*b)^3) := by gcongr
         _ ≤ _ := by ring_nf;omega
  have c2 : fuel+(exitCost y (p.size+1)+1)≤100000000*k^3*b^3 := by
    change fuel+(40000*(k+1)^3*(b+2)^3+1)≤_
    calc _ ≤ 1000*(2*k)^3*(3*b)^3+(40000*(2*k)^3*(3*b)^3+1) := by
          apply Nat.add_le_add (f.trans ?_) ?_ <;> gcongr
         _ ≤ _ := by
           have one : 1≤k^3*b^3 := Nat.mul_pos (Nat.pow_pos hk) (Nat.pow_pos hb)
           ring_nf at *;omega
  let D := smoothDensity (p-1) y
  let L : ℝ≥0∞ := trialCost y (p.size+1)
  let Z : ℝ≥0∞ := (exitCost y (p.size+1)+1:ℕ)
  have r1 : (16:ℝ≥0∞)*((k+1:ℕ):ℝ≥0∞)*L≤100000000*(k:ℝ≥0∞)^2*(b:ℝ≥0∞)^3 := by
    dsimp only [L];exact_mod_cast c1
  have r2 : (fuel:ℝ≥0∞)+Z≤100000000*(k:ℝ≥0∞)^3*(b:ℝ≥0∞)^3 := by
    dsimp only [Z];exact_mod_cast c2
  rw [bits]
  change fuel+((k+1:ℕ):ℝ≥0∞)*(16*L/D)+Z≤100000000*((k:ℝ≥0∞)^2/D+(k:ℝ≥0∞)^3)*(b:ℝ≥0∞)^3
  simp only [div_eq_mul_inv]
  calc _ = (16*((k+1:ℕ):ℝ≥0∞)*L)*D⁻¹+(fuel+Z) := by ring
       _ ≤ (100000000*(k:ℝ≥0∞)^2*(b:ℝ≥0∞)^3)*D⁻¹+100000000*(k:ℝ≥0∞)^3*(b:ℝ≥0∞)^3 := by gcongr
       _ = _ := by ring

end ANTLocal.Ch15.SEDLRowPack
