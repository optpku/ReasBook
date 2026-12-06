/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFPairCount
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFWorkBounds
import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEFMachine
open AntStatements.Ch15 SEFResidues SEFCollection
open ANTLocal.SmoothRelations
open scoped ENNReal

def realCost (n y:ℕ):ℝ:=
  let w:=n.size+1
  (SEFEntryFlags.cost n y:ℝ)+(5000*(w+1)^2*(y+1)^2:ℕ)*(2^w:ℝ)*(2^w:ℝ)/(n.totient*smoothCount (n-1) y:ℕ)+
  (100000*(w+1)^3*(y+1)^3:ℕ)

theorem real_cost_bound {n y:ℕ} [NeZero n] (v:SourceSEFValid n y):
    realCost n y ≤ 100000000*((y:ℝ)^2*(((n-1:ℕ):ℝ)/(smoothCount (n-1) y:ℝ))+(y:ℝ)^3)*(ANTLocal.IntRAM.bitLength (n:ℤ):ℝ)^3:=by
  classical
  let b:ℝ:=n.size
  let w:=n.size+1
  let D:ℝ:=smoothCount (n-1) y
  let T:ℝ:=n.totient
  have hn:1<n:=v.1
  have hy:1 ≤ y:=by have:=v.2.2.2.2.1;omega
  have nb:1 ≤ n.size:=Nat.size_pos.mpr (by omega)
  have bb:1 ≤ b:=by dsimp [b];exact_mod_cast nb
  have bits:(ANTLocal.IntRAM.bitLength (n:ℤ):ℝ)=b:=by dsimp [ANTLocal.IntRAM.bitLength,b];simp [max_eq_right nb]
  have Dpos:0<D:=by
    have c:0<smoothCount (n-1) y:=by
      apply Finset.card_pos.mpr
      exact ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide,by omega⟩,
        ⟨by decide,fun q pr dvd=>(pr.not_dvd_one dvd).elim⟩⟩⟩
    dsimp [D];exact_mod_cast c
  have Tpos:0<T:=by dsimp [T];exact_mod_cast Nat.totient_pos.mpr (show 0<n by omega)
  have frac:(2:ℝ)^w*(2:ℝ)^w/(T*D) ≤ 64*b*(((n-1:ℕ):ℝ)/D):=by
    have A:(2:ℝ)^w ≤ 4*n:=by exact_mod_cast (SEFEntrySource.width_value n (by omega)).2.2.2
    have den:(n:ℝ) ≤ T*(2*b):=by
      have raw:(n:ℝ) ≤ T*(n.size+1:ℕ):=by dsimp [T];exact_mod_cast n_le_totient_length n (by omega)
      apply raw.trans;gcongr;dsimp [b];exact_mod_cast (show n.size+1 ≤ 2*n.size by omega)
    have low:(n:ℝ) ≤ 2*((n-1:ℕ):ℝ):=by exact_mod_cast (show n ≤ 2*(n-1) by omega)
    apply (div_le_iff₀ (mul_pos Tpos Dpos)).mpr
    calc
      _ ≤ (4*(n:ℝ))*(4*(n:ℝ)):=mul_le_mul A A (by positivity) (by positivity)
      _ = 16*(n:ℝ)*n:=by ring
      _ ≤ 16*(T*(2*b))*(2*((n-1:ℕ):ℝ)):=by gcongr
      _ = _:=by field_simp;ring
  have W:(w+1:ℝ) ≤ 3*b:=by dsimp [w,b];push_cast;linarith
  have Y:(y+1:ℝ) ≤ 2*y:=by exact_mod_cast (show y+1≤2*y by omega)
  have input:(SEFEntryFlags.cost n y:ℝ) ≤ 400*(3*b)*(2*y)^2:=by
    have init:=entry_cost n y (by omega) (by omega)
    calc _ ≤ 400*(n.size+2:ℕ)*(y+1:ℝ)^2:=by exact_mod_cast init
         _ ≤ _:=by gcongr;dsimp [b];exact_mod_cast (show n.size+2≤3*n.size by omega)
  have b0:0≤b:=by linarith
  have y0:0≤(y:ℝ):=by positivity
  have y1:(1:ℝ)≤y:=by exact_mod_cast hy
  have b1:b≤b^3:=by nlinarith [sq_nonneg (b-1),mul_nonneg (sub_nonneg.mpr bb) (sq_nonneg b)]
  have y2:(y:ℝ)^2≤(y:ℝ)^3:=by nlinarith [mul_nonneg (sq_nonneg (y:ℝ)) (sub_nonneg.mpr y1)]
  have input':(SEFEntryFlags.cost n y:ℝ)≤4800*(b^3)*(y:ℝ)^3:=by
    calc _ ≤ 400*(3*b)*(2*y)^2:=input
         _ = 4800*b*(y:ℝ)^2:=by ring
         _ ≤ _:=by gcongr
  unfold realCost
  dsimp only
  rw [bits]
  push_cast
  rw [show (n.size:ℝ)+1=(w:ℝ) by dsimp [w];push_cast;rfl]
  change (SEFEntryFlags.cost n y:ℝ)+5000*(w+1:ℝ)^2*(y+1:ℝ)^2*2^w*2^w/(T*D)+100000*(w+1:ℝ)^3*(y+1:ℝ)^3 ≤ _
  calc
    _ = (SEFEntryFlags.cost n y:ℝ)+5000*(w+1:ℝ)^2*(y+1:ℝ)^2*((2:ℝ)^w*2^w/(T*D))+100000*(w+1:ℝ)^3*(y+1:ℝ)^3:=by ring
    _ ≤ 4800*b^3*(y:ℝ)^3+5000*(3*b)^2*(2*y)^2*(64*b*(((n-1:ℕ):ℝ)/D))+100000*(3*b)^3*(2*y)^3:=by gcongr
    _ ≤ _:=by
      change _ ≤ 100000000*((y:ℝ)^2*(((n-1:ℕ):ℝ)/D)+(y:ℝ)^3)*b^3
      nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg (y:ℝ)) (div_nonneg (by positivity : (0:ℝ)≤(n-1:ℕ)) Dpos.le)) (pow_nonneg b0 3),
                               mul_nonneg (pow_nonneg y0 3) (pow_nonneg b0 3)]
end ANTLocal.Ch15.SEFMachine
