/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPRoundOutcome
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch18.MPReal

/-- Bounds for the actually measured arithmetic in projection, filtering,
scalar reconstruction, lcm multiplication, pairing, and the final scan.
One draw per coordinate is included for counted Las Vegas accounting. -/
theorem round_cost (ell M d b : ℕ) (he : 0<ell) (hm : 0<M) (bd : d+b≤min M ell) :
    let N:=min M ell
    let K:=N-d
    let T:=2*K+1
    2*ell*(2*N)+2*(d+1)*(2*K)+(2*K+1)+(1+(2*T)*(10*T)+2*T+2)+
      2*(d+1)*(d+b+1)+2*(d+b+1)*ell+ell+ell ≤ 512*M*ell := by
  dsimp only
  let N:=min M ell
  let K:=N-d
  let T:=2*K+1
  have hp : 1≤M*ell:=Nat.mul_pos hm he
  have N1 : N≤M:=min_le_left ..
  have N2 : N≤ell:=min_le_right ..
  have e : ell≤M*ell:=Nat.le_mul_of_pos_left _ hm
  have Ncheap : N≤M*ell:=N2.trans e
  have nn : N*N≤M*ell:=Nat.mul_le_mul N1 N2
  have en : ell*N≤M*ell:=by simpa [Nat.mul_comm] using Nat.mul_le_mul_right ell N1
  have kcheap : K≤N:=Nat.sub_le ..
  have dd : d≤N:=by change d+b≤N at bd; omega
  have d1 : d+1≤N+1:=by omega
  have db1 : d+b+1≤N+1 := Nat.succ_le_succ bd
  have a : (d+1)*K≤(N+1)*N:=Nat.mul_le_mul d1 kcheap
  have m : (d+1)*(d+b+1)≤(N+1)*(N+1):=Nat.mul_le_mul d1 db1
  have w : T≤2*N+1:=by dsimp [T]; omega
  have tt : T*T≤(2*N+1)*(2*N+1):=Nat.mul_le_mul w w
  have pe : (d+b+1)*ell≤(N+1)*ell:=Nat.mul_le_mul_right ell db1
  change 2*ell*(2*N)+2*(d+1)*(2*K)+(2*K+1)+(1+(2*T)*(10*T)+2*T+2)+
      2*(d+1)*(d+b+1)+2*(d+b+1)*ell+ell+ell ≤ 512*M*ell
  nlinarith only [hp,Ncheap,e,nn,en,kcheap,N1,dd,a,m,w,tt,pe]

end ANTLocal.Ch18.MPReal
