/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Theorem_4_3_2
import Mathlib.Tactic

/-! A trial divisor is small enough to store as an integer after the
factor base has been enumerated. The sampled representative is consumed
one bit at a time from its binary word. The potentially large quotient
is always kept as a binary word. -/
@[expose] public section
namespace ANTLocal.Ch15.SmoothTrialDivision
open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open CRT.BitRAM (NaturalWord bit)

private def partialDividend (a p k : ℕ) : ℕ :=
  2*((a/2^(k+1))%p)+(a/2^k)%2

private theorem arithmetic_column (a p k : ℕ) (hp : 0<p) :
    let x := partialDividend a p k
    x<2*p ∧ x/p < 2 ∧ x%p=(a/2^k)%p ∧
    x/p=((a/p)/2^k)%2 := by
  let v:=a/2^k
  let u:=v/2
  have half : a/2^(k+1)=u := by simp [u,v,Nat.div_div_eq_div_mul,pow_succ]
  have ex : partialDividend a p k=2*(u%p)+v%2 := by rw [partialDividend,half]
  let x:=partialDividend a p k
  have small : x<2*p := by
    have r:= Nat.mod_lt u hp
    have b:= Nat.mod_lt v (by decide : 0<2)
    dsimp only [x];rw [ex];omega
  have qsmall : x/p<2 := (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [Nat.mul_comm] using small)
  have split : v = x+p*(2*(u/p)) := by
    have h1 := Nat.mod_add_div u p
    have h2 := Nat.mod_add_div v 2
    change v%2+2*u=v at h2
    dsimp only [x];rw [ex];nlinarith [congrArg (fun m : ℕ => 2*m) h1]
  have m : v%p=x%p := by
    conv_lhs => rw [split]
    simp
  have q : v/p=x/p+2*(u/p) := by
    conv_lhs => rw [split]
    rw [Nat.add_mul_div_left _ _ hp]
  have same : (a/p)/2^k=v/p := by simp [v,Nat.div_div_eq_div_mul,Nat.mul_comm]
  refine ⟨small,qsmall,m.symm,?_⟩
  rw [same,q,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt qsmall]

/-- Registers 0/1 hold the cursors just beyond the next dividend and
quotient bit; 2 is the start of the dividend; 3 is the trial prime;
4 holds the carried remainder. -/
def trialCode (pc : ℕ) : Program :=
  [.branch .le (.direct 0) (.direct 2) (pc+10),
   .arithmetic .sub (.direct 0) (.constant 1) (.direct 0),
   .arithmetic .sub (.direct 1) (.constant 1) (.direct 1),
   .arithmetic .mul (.direct 4) (.constant 2) (.direct 4),
   .arithmetic .add (.direct 4) (.indirect 0) (.direct 4),
   .arithmetic .div (.direct 4) (.direct 3) (.direct 5),
   .arithmetic .add (.direct 5) (.constant 0) (.indirect 1),
   .arithmetic .mul (.direct 5) (.direct 3) (.direct 5),
   .arithmetic .sub (.direct 4) (.direct 5) (.direct 4),
   .branch .eq (.constant 0) (.constant 0) pc]

def trialBlock : Block := ⟨10,fun pc => (trialCode pc).map ANTLocal.RandomIntRAM.Instr.deterministic⟩

private theorem column (P : Program) (pc B s d p a k : ℕ) (m : Memory)
    (loc : Occurs P pc trialBlock) (safe : StoreBound B m) (hp : 0<p) (cap : 2*p ≤ B)
    (sl : 6 ≤ s) (dl : 6 ≤ d) (srcBound : s+k+1 ≤ B) (dstBound : d+k+1 ≤ B)
    (sPtr : m 0=((s+k+1:ℕ):ℤ)) (dPtr : m 1=((d+k+1:ℕ):ℤ))
    (first : m 2=(s:ℤ)) (prime : m 3=(p:ℤ)) (carry : m 4=(((a/2^(k+1))%p:ℕ):ℤ))
    (digit : m (s+k)=bit a k) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc,z⟩ 10 B ∧ z 0=((s+k:ℕ):ℤ) ∧ z 1=((d+k:ℕ):ℤ) ∧
      z 4=(((a/2^k)%p:ℕ):ℤ) ∧ z (d+k)=bit (a/p) k ∧
      ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 4 → j ≠ 5 → j ≠ d+k → z j=m j := by
  let r := (a/2^(k+1))%p
  let x := partialDividend a p k
  let q := x/p
  have arithmeticFacts := arithmetic_column a p k hp
  change x<2*p ∧ q<2 ∧ x%p=_ ∧ q=_ at arithmeticFacts
  obtain ⟨xl,ql,modulus,quot⟩ := arithmeticFacts
  have v0 : P.getD pc .halt=.branch .le (.direct 0) (.direct 2) (pc+10) := loc ⟨0,by decide⟩
  have v1 : P.getD (pc+1) .halt=.arithmetic .sub (.direct 0) (.constant 1) (.direct 0) := loc ⟨1,by decide⟩
  have v2 : P.getD (pc+2) .halt=.arithmetic .sub (.direct 1) (.constant 1) (.direct 1) := loc ⟨2,by decide⟩
  have v3 : P.getD (pc+3) .halt=.arithmetic .mul (.direct 4) (.constant 2) (.direct 4) := loc ⟨3,by decide⟩
  have v4 : P.getD (pc+4) .halt=.arithmetic .add (.direct 4) (.indirect 0) (.direct 4) := loc ⟨4,by decide⟩
  have v5 : P.getD (pc+5) .halt=.arithmetic .div (.direct 4) (.direct 3) (.direct 5) := loc ⟨5,by decide⟩
  have v6 : P.getD (pc+6) .halt=.arithmetic .add (.direct 5) (.constant 0) (.indirect 1) := loc ⟨6,by decide⟩
  have v7 : P.getD (pc+7) .halt=.arithmetic .mul (.direct 5) (.direct 3) (.direct 5) := loc ⟨7,by decide⟩
  have v8 : P.getD (pc+8) .halt=.arithmetic .sub (.direct 4) (.direct 5) (.direct 4) := loc ⟨8,by decide⟩
  have v9 : P.getD (pc+9) .halt=.branch .eq (.constant 0) (.constant 0) pc := loc ⟨9,by decide⟩
  have enter : step P ⟨pc,m⟩=some ⟨pc+1,m⟩ := by
    unfold step;rw [v0];simp [ANTLocal.IntRAM.read,comparison,sPtr,first]
  let u1:=Function.update m 0 ((s+k:ℕ):ℤ)
  let u2:=Function.update u1 1 ((d+k:ℕ):ℤ)
  let u3:=Function.update u2 4 ((2*r:ℕ):ℤ)
  let u4:=Function.update u3 4 (x:ℤ)
  let u5:=Function.update u4 5 (q:ℤ)
  let u6:=Function.update u5 (d+k) (q:ℤ)
  let u7:=Function.update u6 5 ((q*p:ℕ):ℤ)
  let z:=Function.update u7 4 ((x%p:ℕ):ℤ)
  have p1 : BoundedPath P ⟨pc+1,m⟩ ⟨pc+2,u1⟩ 1 B := registerWrite_path v1
    (congrArg some sPtr) (y:=1) rfl (by simp [arithmetic]) rfl safe (by change s+k ≤ B;omega)
  have atD : u1 1=((d+k+1:ℕ):ℤ) := by simpa [u1] using dPtr
  have p2 : BoundedPath P ⟨pc+2,u1⟩ ⟨pc+3,u2⟩ 1 B := registerWrite_path v2
    (congrArg some atD) (y:=1) rfl (by simp [arithmetic]) rfl (boundedPath_final p1) (by change d+k ≤ B;omega)
  have atR : u2 4=(r:ℤ) := by simpa [u2,u1,r] using carry
  have pr : 2*r ≤ B := by have small := Nat.mod_lt (a/2^(k+1)) hp;dsimp [r];omega
  have p3 : BoundedPath P ⟨pc+3,u2⟩ ⟨pc+4,u3⟩ 1 B := registerWrite_path v3
    (congrArg some atR) (y:=2) rfl (by simp [arithmetic,mul_comm]) rfl (boundedPath_final p2) pr
  have ptr : u3 0=((s+k:ℕ):ℤ) := by simp [u3,u2,u1]
  have atBit : u3 (s+k)=bit a k := by
    simpa [u3,u2,u1,Function.update_of_ne (show s+k ≠ 4 by omega),Function.update_of_ne (show s+k ≠ 1 by omega),
      Function.update_of_ne (show s+k ≠ 0 by omega)] using digit
  have rbit : ANTLocal.IntRAM.read u3 (.indirect 0)=some (bit a k) := by
    simp only [ANTLocal.IntRAM.read,ptr,Int.natCast_nonneg,if_true,Int.toNat_natCast,atBit]
  have p4 : BoundedPath P ⟨pc+4,u3⟩ ⟨pc+5,u4⟩ 1 B := registerWrite_path v4
    (congrArg some (show u3 4=((2*r:ℕ):ℤ) from Function.update_self ..)) rbit
    (by simp [arithmetic,x,partialDividend,r,bit]) rfl (boundedPath_final p3) (by change x ≤ B;omega)
  have atPrime : u4 3=(p:ℤ) := by simpa [u4,u3,u2,u1] using prime
  have div : arithmetic .div (x:ℤ) (p:ℤ)=some (q:ℤ) := by
    simp [arithmetic, hp.ne',Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg _),q]
  have p5 : BoundedPath P ⟨pc+5,u4⟩ ⟨pc+6,u5⟩ 1 B := registerWrite_path v5
    (congrArg some (show u4 4=(x:ℤ) from Function.update_self ..)) (congrArg some atPrime) div rfl
    (boundedPath_final p4) (by change q ≤ B;omega)
  have atQ : u5 5=(q:ℤ) := Function.update_self ..
  have outPtr : u5 1=((d+k:ℕ):ℤ) := by simp [u5,u4,u3,u2]
  have p6 : BoundedPath P ⟨pc+6,u5⟩ ⟨pc+7,u6⟩ 1 B := registerWrite_path v6
    (congrArg some atQ) (y:=0) rfl (by simp [arithmetic]) (by simp only [address,outPtr,Int.natCast_nonneg,if_true,Int.toNat_natCast])
    (boundedPath_final p5) (by change q ≤ B;omega)
  have pa : u6 3=(p:ℤ) := by simpa [u6,u5,Function.update_of_ne (show 3 ≠ d+k by omega)] using atPrime
  have qa : u6 5=(q:ℤ) := by simpa [u6,Function.update_of_ne (show 5 ≠ d+k by omega)] using atQ
  have nx : q*p ≤ x := Nat.div_mul_le_self _ _
  have p7 : BoundedPath P ⟨pc+7,u6⟩ ⟨pc+8,u7⟩ 1 B := registerWrite_path v7 (congrArg some qa)
    (congrArg some pa) (by simp [arithmetic]) rfl (boundedPath_final p6) (by change q*p ≤ B;omega)
  have xa : u7 4=(x:ℤ) := by simp [u7,u6,u5,u4,Function.update_of_ne (show 4 ≠ d+k by omega)]
  have diff : arithmetic .sub (x:ℤ) ((q*p:ℕ):ℤ)=some ((x%p:ℕ):ℤ) := by
    have e : x=q*p+x%p := (Nat.div_add_mod' x p).symm
    exact congrArg some (by rw [show (x:ℤ)=((q*p:ℕ):ℤ)+(x%p:ℕ) by exact_mod_cast e];ring)
  have p8 : BoundedPath P ⟨pc+8,u7⟩ ⟨pc+9,z⟩ 1 B := registerWrite_path v8 (congrArg some xa)
    (congrArg some (show u7 5=((q*p:ℕ):ℤ) from Function.update_self ..)) diff rfl (boundedPath_final p7)
    (by change x%p ≤ B;have s:=Nat.mod_lt x hp;omega)
  have back : step P ⟨pc+9,z⟩=some ⟨pc,z⟩ := by unfold step;rw [v9];rfl
  have path := boundedPath_trans (unchangedStep enter safe) (boundedPath_trans p1 (boundedPath_trans p2
    (boundedPath_trans p3 (boundedPath_trans p4 (boundedPath_trans p5 (boundedPath_trans p6
      (boundedPath_trans p7 (boundedPath_trans p8 (unchangedStep back (boundedPath_final p8))))))))))
  refine ⟨z,path,?_,?_,?_,?_,?_⟩
  · simp [z,u7,u6,u5,u4,u3,u2,u1,Function.update_of_ne (show 0 ≠ d+k by omega)]
  · simp [z,u7,u6,u5,u4,u3,u2,u1,Function.update_of_ne (show 1 ≠ d+k by omega)]
  · simp [z,modulus]
  · simp [z,u7,u6,Function.update_of_ne (show d+k ≠ 4 by omega),Function.update_of_ne (show d+k ≠ 5 by omega),quot,bit]
  · intro j n0 n1 n4 n5 nd
    simp [z,u7,u6,u5,u4,u3,u2,u1,Function.update_of_ne n0,Function.update_of_ne n1,
      Function.update_of_ne n4,Function.update_of_ne n5,Function.update_of_ne nd]

private theorem scan (P : Program) (pc B s d p a w k : ℕ) (m : Memory)
    (loc : Occurs P pc trialBlock) (safe : StoreBound B m) (hp : 0<p) (cap : 2*p ≤ B)
    (sl : 6 ≤ s) (dl : 6 ≤ d) (sb : s+w ≤ B) (db : d+w ≤ B)
    (separate : s+w ≤ d ∨ d+w ≤ s) (kw : k ≤ w)
    (sp : m 0=((s+k:ℕ):ℤ)) (dp : m 1=((d+k:ℕ):ℤ)) (start : m 2=(s:ℤ)) (divisor : m 3=(p:ℤ))
    (r : m 4=(((a/2^k)%p:ℕ):ℤ)) (input : NaturalWord m s w a) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+10,z⟩ (10*k+1) B ∧
      z 4=((a%p:ℕ):ℤ) ∧ (∀ j<k, z (d+j)=bit (a/p) j) ∧
      ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 4 → j ≠ 5 → (j<d ∨ d+k ≤ j) → z j=m j := by
  induction k generalizing m with
  | zero =>
    have i0 : P.getD pc .halt=.branch .le (.direct 0) (.direct 2) (pc+10) := loc ⟨0,by decide⟩
    have stop : step P ⟨pc,m⟩=some ⟨pc+10,m⟩ := by
      unfold step;rw [i0];simp [ANTLocal.IntRAM.read,comparison,sp,start]
    exact ⟨m,by simpa using unchangedStep stop safe,by simpa using r,fun _ hj => by omega,fun _ _ _ _ _ _ => rfl⟩
  | succ k ih =>
    have sa : s+(k+1)=s+k+1 := by omega
    have da : d+(k+1)=d+k+1 := by omega
    obtain ⟨u,first,sc,dc,rem,digit,fr⟩ := column P pc B s d p a k m loc safe hp cap sl dl
      (by omega) (by omega) (by simpa only [sa] using sp) (by simpa only [da] using dp) start divisor r
      (input.digits _ (by omega))
    have word : NaturalWord u s w a := by
      refine ⟨input.fits,fun i hi => ?_⟩
      exact (fr _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans (input.digits i hi)
    obtain ⟨z,rest,zr,bits,keep⟩ := ih u (boundedPath_final first) (by omega) sc dc
      ((fr 2 (by decide) (by decide) (by decide) (by decide) (by omega)).trans start)
      ((fr 3 (by decide) (by decide) (by decide) (by decide) (by omega)).trans divisor) rem word
    refine ⟨z,boundedPath_mono (boundedPath_trans first rest) (by omega),zr,?_,?_⟩
    · intro j hj
      by_cases lt : j<k
      · exact bits j lt
      · have eq : j=k := by omega
        subst j
        exact (keep _ (by omega) (by omega) (by omega) (by omega) (.inr le_rfl)).trans digit
    · intro j o0 o1 o4 o5 out
      exact (keep j o0 o1 o4 o5 (by omega)).trans (fr j o0 o1 o4 o5 (by omega))

/-- A complete binary long-division pass returning the quotient as a
word and the exact remainder in register 4. The original sampled integer
and all other work arrays remain available to the caller. The largest
temporary arithmetic value is bounded by 2p. -/
theorem trialDivision_run (P : Program) (pc B s d p a w : ℕ) (m : Memory)
    (loc : Occurs P pc trialBlock) (safe : StoreBound B m) (hp : 0<p) (cap : 2*p ≤ B)
    (sl : 6 ≤ s) (dl : 6 ≤ d) (sb : s+w ≤ B) (db : d+w ≤ B) (separate : s+w ≤ d ∨ d+w ≤ s)
    (src : m 0=((s+w:ℕ):ℤ)) (dst : m 1=((d+w:ℕ):ℤ)) (beginPtr : m 2=(s:ℤ)) (divisor : m 3=(p:ℤ))
    (zero : m 4=0) (input : NaturalWord m s w a) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+10,z⟩ (10*w+1) B ∧ z 4=((a%p:ℕ):ℤ) ∧
      NaturalWord z d w (a/p) ∧ NaturalWord z s w a ∧
      ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 4 → j ≠ 5 → (j<d ∨ d+w ≤ j) → z j=m j := by
  obtain ⟨z,path,rem,digits,frame⟩ := scan P pc B s d p a w w m loc safe hp cap sl dl sb db separate
    le_rfl src dst beginPtr divisor (by simpa only [Nat.div_eq_of_lt input.fits,Nat.zero_mod,Nat.cast_zero] using zero) input
  exact ⟨z,path,rem,⟨(Nat.div_le_self _ _).trans_lt input.fits,digits⟩,
    ⟨input.fits,fun i hi => (frame _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans (input.digits i hi)⟩,frame⟩

end ANTLocal.Ch15.SmoothTrialDivision
