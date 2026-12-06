/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFOutputProducts
import Mathlib.Tactic
@[expose] public section
namespace AntStatements.Ch15.SEFParityRows
open scoped BigOperators
def wordDistance (a b:ℕ):ℕ:=((a:ℤ)-(b:ℤ)).natAbs

theorem distance_select (a b:ℕ):wordDistance a b=if b ≤ a then a-b else b-a:=by
  by_cases h:b ≤ a
  · rw [wordDistance,if_pos h,← Nat.cast_sub h];rfl
  · have h':a ≤ b:=by omega
    rw [wordDistance,if_neg h,← Int.natAbs_neg,neg_sub,← Nat.cast_sub h'];rfl

theorem gcd_distance {n:ℕ} [NeZero n] (L R:(ZMod n)ˣ):
    Nat.gcd (wordDistance L.val.val R.val.val) n=Nat.gcd ((L:ZMod n)-(R:ZMod n)).val n:=by
  let t:ℤ:=(L.val.val:ℤ)-(R.val.val:ℤ)
  have cast : (t:ZMod n)=(L:ZMod n)-(R:ZMod n):=by simp [t]
  rw [←cast]
  change Int.gcd t (n:ℤ)=Int.gcd ((t:ZMod n).val:ℤ) (n:ℤ)
  rw [ZMod.val_intCast,Int.gcd_emod]

theorem gcd_whole_iff {n:ℕ} [NeZero n] (L R:(ZMod n)ˣ):
    Nat.gcd (wordDistance L.val.val R.val.val) n=n ↔ L=R:=by
  rw [gcd_distance,Nat.gcd_eq_right_iff_dvd]
  constructor
  · intro d;exact Units.ext (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt d (ZMod.val_lt _))))
  · rintro rfl;simp

theorem gcd_one_iff {n:ℕ} [NeZero n] (odd:Odd n) (L R:(ZMod n)ˣ) (square:(L/R)^2=1):
    Nat.gcd (wordDistance L.val.val R.val.val) n=1 ↔ L= -R:=by
  rw [gcd_distance,← Nat.coprime_iff_gcd_eq_one,←ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val]
  have sr:L^2=R^2:=div_eq_one.mp (by simpa only [div_pow] using square)
  have eq : (L:ZMod n)^2=(R:ZMod n)^2:=by exact_mod_cast congrArg Units.val sr
  constructor
  · intro h
    have zero : ((L:ZMod n)-(R:ZMod n))*((L:ZMod n)+(R:ZMod n))=0:=by rw [mul_comm,←sq_sub_sq,eq];simp
    exact Units.ext (eq_neg_of_add_eq_zero_left (h.mul_right_eq_zero.mp zero))
  · rintro rfl
    have two:IsUnit (2:ZMod n):=by simpa using (ZMod.isUnit_iff_coprime 2 n).mpr odd.coprime_two_left
    have value : (↑(-R):(ZMod n))-(↑R:ZMod n)= -(2*(R:ZMod n)):=by simp;ring
    rw [value];exact (two.mul R.isUnit).neg

theorem gcd_one_iff_sum {n:ℕ} [NeZero n] (hn:1 < n) (odd:Odd n) (L R:(ZMod n)ˣ) (square:(L/R)^2=1):
    Nat.gcd (wordDistance L.val.val R.val.val) n=1 ↔ L.val.val+R.val.val=n:=by
  letI : Fact (1 < n):=⟨hn⟩
  letI : NeZero (R:ZMod n):=⟨Units.ne_zero _⟩
  rw [gcd_one_iff odd L R square,Units.ext_iff,← (ZMod.val_injective n).eq_iff,Units.val_neg,ZMod.val_neg_of_ne_zero]
  have bound:=R.val.val_lt;omega

theorem gcd_output {n:ℕ} [NeZero n] (odd:Odd n) (L R:(ZMod n)ˣ) (square:(L/R)^2=1):
    let g:=Nat.gcd (wordDistance L.val.val R.val.val) n
    (if g=1  ∨  g=n then (-1:ℤ) else (g:ℤ))=productOutput L R:=by
  dsimp only
  have test : (Nat.gcd (wordDistance L.val.val R.val.val) n=1 ∨ Nat.gcd (wordDistance L.val.val R.val.val) n=n) ↔ (L=R ∨ L= -R) := by
    simp only [gcd_one_iff odd L R square,gcd_whole_iff];tauto
  simp only [test,productOutput]
  rw [gcd_distance]
end AntStatements.Ch15.SEFParityRows
