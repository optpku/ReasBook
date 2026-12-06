/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.AKSBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
namespace AKS.IntProgram

/-- The structural cost of the full machine: input and perfect powers, order
selection, and the polynomial congruences with binary coefficients. -/
def machineBudget (L r : ℕ) : ℕ :=
  (L+1)^7 + (r+1)^2 + (r+1)*(L+1)^2 +
    (2*L*r.sqrt+1)*(r+1)^2*(L+1)^3

theorem machineBudget_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n, 1 < n →
      (machineBudget n.size (aksAdmissibleR n):ℝ) ≤ C * (n.size:ℝ)^(33/2:ℝ) := by
  obtain ⟨A,hA,select⟩ := selected_uniform_bound
  let a : ℝ := A
  have ha : 1 ≤ a := by dsimp [a]; exact_mod_cast hA
  let b := a+1
  have hb : 0 < b := by dsimp [b]; linarith
  refine ⟨128+b^2+4*b+24*b^(5/2:ℝ),by positivity,?_⟩
  intro n hn
  let L : ℝ := n.size
  let R : ℝ := aksAdmissibleR n
  let S : ℝ := (aksAdmissibleR n).sqrt
  have hL : 1 ≤ L := by
    have x : 1 ≤ n.size := Nat.size_pos.mpr (by omega)
    dsimp [L]; exact_mod_cast x
  have hL0 : 0 ≤ L := by linarith
  have hR : 1 ≤ R := by dsimp [R]; exact_mod_cast (le_of_lt (aksAdmissibleR_spec n hn).1)
  have hS : 0 ≤ S := by positivity
  have hselect : R ≤ a*L^5 := by dsimp [R,a,L]; exact_mod_cast (select n hn)
  have hRl : R+1 ≤ b*L^5 := by
    have hone : 1 ≤ L^5 := one_le_pow₀ hL
    dsimp [b]
    nlinarith only [hone,hselect]
  have hsquare : S*S ≤ R := by dsimp [S,R]; exact_mod_cast (Nat.sqrt_le (aksAdmissibleR n))
  have hSsqrt : S ≤ Real.sqrt R := (Real.le_sqrt hS (by linarith : 0 ≤ R)).2 (by simpa [pow_two] using hsquare)
  have hS1 : 1 ≤ Real.sqrt R := by rw [Real.le_sqrt (by norm_num) (by linarith : 0 ≤ R)]; simpa
  have term1 : (L+1)^7 ≤ 128 * L^7 := by
    calc
      _ ≤ (2*L)^7 := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = _ := by ring
  have term2 : (R+1)^2 ≤ b^2*L^10 := by
    calc
      _ ≤ (b*L^5)^2 := pow_le_pow_left₀ (by linarith) hRl _
      _ = _ := by ring
  have term3 : (R+1)*(L+1)^2 ≤ 4*b*L^7 := by
    calc
      _ ≤ (b*L^5)*(2*L)^2 := mul_le_mul hRl
        (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (by positivity)
      _ = _ := by ring
  have term4a : 2*L*S+1 ≤ 3*L*Real.sqrt R := by
    have hm : 2*L*S ≤ 2*L*Real.sqrt R := mul_le_mul_of_nonneg_left hSsqrt (by positivity)
    have hu : 1 ≤ L*Real.sqrt R := one_le_mul_of_one_le_of_one_le hL hS1
    linarith
  have rpowFactor : (R+1)^2 * Real.sqrt R ≤ (R+1)^(5/2:ℝ) := by
    have h := Real.sqrt_le_sqrt (show R ≤ R+1 by linarith)
    calc
      _ ≤ (R+1)^2 * Real.sqrt (R+1) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = _ := by
        rw [Real.sqrt_eq_rpow,← Real.rpow_natCast (R+1) 2,← Real.rpow_add (by linarith : 0 < R+1)]
        norm_num
  have rpowOut : (R+1)^(5/2:ℝ) ≤ b^(5/2:ℝ)*L^(25/2:ℝ) := by
    calc
      _ ≤ (b*L^5)^(5/2:ℝ) := Real.rpow_le_rpow (by linarith) hRl (by norm_num)
      _ = _ := by
        rw [Real.mul_rpow hb.le (by positivity),← Real.rpow_natCast_mul hL0 5]
        norm_num
  have powOut : L^(25/2:ℝ)*L^4=L^(33/2:ℝ) := by
    rw [← Real.rpow_natCast L 4,← Real.rpow_add (by linarith : 0 < L)]
    norm_num
  have term4 : (2*L*S+1)*(R+1)^2*(L+1)^3 ≤ 24*b^(5/2:ℝ)*L^(33/2:ℝ) := by
    calc
      _ ≤ (3*L*Real.sqrt R)*(R+1)^2*(2*L)^3 :=
        mul_le_mul (mul_le_mul_of_nonneg_right term4a (sq_nonneg _))
          (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (by positivity)
      _ = 24*((R+1)^2*Real.sqrt R)*L^4 := by ring
      _ ≤ 24*(b^(5/2:ℝ)*L^(25/2:ℝ))*L^4 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (rpowFactor.trans rpowOut) (by norm_num)) (by positivity)
      _ = _ := by rw [show 24*(b^(5/2:ℝ)*L^(25/2:ℝ))*L^4 =
          24*b^(5/2:ℝ)*(L^(25/2:ℝ)*L^4) by ring,powOut]
  have L7 : L^7 ≤ L^(33/2:ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have L10 : L^10 ≤ L^(33/2:ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  unfold machineBudget
  push_cast
  change (L+1)^7+(R+1)^2+(R+1)*(L+1)^2+(2*L*S+1)*(R+1)^2*(L+1)^3 ≤ _
  calc
    _ ≤ 128*L^7+b^2*L^10+4*b*L^7+24*b^(5/2:ℝ)*L^(33/2:ℝ) :=
      add_le_add (add_le_add (add_le_add term1 term2) term3) term4
    _ ≤ 128*L^(33/2:ℝ)+b^2*L^(33/2:ℝ)+4*b*L^(33/2:ℝ)+
        24*b^(5/2:ℝ)*L^(33/2:ℝ) :=
      add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left L7 (by norm_num : (0:ℝ)≤128))
        (mul_le_mul_of_nonneg_left L10 (sq_nonneg b))) (mul_le_mul_of_nonneg_left L7 (show 0≤4*b by positivity))) le_rfl
    _ = _ := by ring

theorem storage_budget_polynomial (U V d : ℕ) :
    ∃ K D : ℕ, ∀ n, 1 < n →
      U*(V+aksAdmissibleR n+n.size)^d ≤ K*(n.size+1)^D := by
  obtain ⟨A,_,hA⟩ := selected_uniform_bound
  refine ⟨U*(V+A+1)^d,5*d,?_⟩
  intro n hn
  let L := n.size
  have l : 1 ≤ L := Nat.size_pos.mpr (by omega)
  have p : L ≤ (L+1)^5 := by
    calc
      _ ≤ L+1 := Nat.le_succ _
      _ = (L+1)^1 := (pow_one _).symm
      _ ≤ (L+1)^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have v : V ≤ V*(L+1)^5 := by
    simpa using Nat.mul_le_mul_left V (show 1 ≤ (L+1)^5 by omega)
  have ar : aksAdmissibleR n ≤ A*(L+1)^5 :=
    (hA n hn).trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.le_succ _) _))
  calc
    _ ≤ U*(V*(L+1)^5+A*(L+1)^5+(L+1)^5)^d :=
      Nat.mul_le_mul_left U (Nat.pow_le_pow_left (Nat.add_le_add (Nat.add_le_add v ar) p) _)
    _ = _ := by
      rw [show V*(L+1)^5+A*(L+1)^5+(L+1)^5 =
        (V+A+1)*(L+1)^5 by ring, mul_pow, pow_mul, mul_assoc]

end AKS.IntProgram
