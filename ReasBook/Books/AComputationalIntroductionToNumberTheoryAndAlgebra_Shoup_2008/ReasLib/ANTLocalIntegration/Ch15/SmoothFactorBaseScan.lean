/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SmoothPrimeValuation
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.SmoothRelations
import Mathlib.Tactic

/-! Trial division over a factor base supplied in RAM. The initial
candidate and its intermediate cofactors remain binary words. No stage
of the code reads a prime factorization or an exponent oracle. -/
@[expose] public section
namespace ANTLocal.Ch15.SmoothTrialDivision
open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open CRT.BitRAM (NaturalWord)

def cofactor (a p : ℕ) := a/p^(a.factorization p)

def residual (a : ℕ) : List ℕ → ℕ
  | [] => a
  | p::ps => residual (cofactor a p) ps

def powers (a : ℕ) : List ℕ → List ℕ
  | [] => []
  | p::ps => a.factorization p :: powers (cofactor a p) ps

def factorCode (pc : ℕ) : Program :=
  [.branch .ge (.direct 11) (.direct 12) (pc+27),
   .arithmetic .add (.indirect 11) (.constant 0) (.direct 3),
   .arithmetic .add (.constant 0) (.constant 0) (.direct 9)] ++ valuationCode (pc+3) ++
  [.arithmetic .add (.direct 9) (.constant 0) (.indirect 13),
   .arithmetic .add (.direct 11) (.constant 1) (.direct 11),
   .arithmetic .add (.direct 13) (.constant 1) (.direct 13),
   .branch .eq (.constant 0) (.constant 0) pc]

def factorScan : Block := ⟨27,fun pc => (factorCode pc).map ANTLocal.RandomIntRAM.Instr.deterministic⟩

private theorem valuationAt {P : Program} {pc : ℕ} (loc : Occurs P pc factorScan) :
    Occurs P (pc+3) valuation := by
  intro i
  have b : i.val<20 := i.isLt
  have h := loc ⟨3+i.val,by change 3+i.val<27;omega⟩
  rw [show pc+3+i.val=pc+(3+i.val) by omega];convert h using 1;fin_cases i <;> rfl

structure FactorPorts (m : Memory) (s d w t stop f : ℕ) : Prop where
  src : m 6=(s:ℤ)
  dst : m 7=(d:ℤ)
  width : m 8=(w:ℤ)
  table : m 11=(t:ℤ)
  finish : m 12=(stop:ℤ)
  output : m 13=(f:ℤ)

def Apart (s d w j : ℕ) : Prop := (j<s ∨ s+w ≤ j) ∧ (j<d ∨ d+w ≤ j)
theorem Apart.swap {s d w j : ℕ} (h : Apart s d w j) : Apart d s w j := h.symm

private theorem prepare (P : Program) (pc B s d w t stop f p : ℕ) (m : Memory)
    (loc : Occurs P pc factorScan) (safe : StoreBound B m) (h : FactorPorts m s d w t stop f)
    (value : m t=(p:ℤ)) :
    ∃ u, BoundedPath P ⟨pc+1,m⟩ ⟨pc+3,u⟩ 2 B ∧ ValuationPorts u s d w p 0 ∧
      ∀ j, j ≠ 3 → j ≠ 9 → u j=m j := by
  have i1 : P.getD (pc+1) .halt=.arithmetic .add (.indirect 11) (.constant 0) (.direct 3) := loc ⟨1,by decide⟩
  have i2 : P.getD (pc+2) .halt=.arithmetic .add (.constant 0) (.constant 0) (.direct 9) := loc ⟨2,by decide⟩
  let b := Function.update m 3 (p:ℤ)
  let u := Function.update b 9 (0:ℤ)
  have read : ANTLocal.IntRAM.read m (.indirect 11)=some (p:ℤ) := by simp [ANTLocal.IntRAM.read,h.table,value]
  have p1 : BoundedPath P ⟨pc+1,m⟩ ⟨pc+2,b⟩ 1 B := registerWrite_path i1 read (y:=0) rfl
    (by simp [arithmetic]) rfl safe (value ▸ safe t)
  have p2 : BoundedPath P ⟨pc+2,b⟩ ⟨pc+3,u⟩ 1 B := registerWrite_path i2 (x:=0) (y:=0) rfl rfl rfl rfl
    (boundedPath_final p1) (Nat.zero_le _)
  have fr (j : ℕ) (ne3 : j ≠ 3) (ne9 : j ≠ 9) : u j=m j := (Function.update_of_ne ne9 _ _).trans (Function.update_of_ne ne3 _ _)
  exact ⟨u,boundedPath_trans p1 p2,⟨by simp [u,b],(fr _ (by decide) (by decide)).trans h.src,
    (fr _ (by decide) (by decide)).trans h.dst,(fr _ (by decide) (by decide)).trans h.width,Function.update_self ..⟩,fr⟩

private theorem save (P : Program) (pc B s d w t stop f p e : ℕ) (m : Memory) (loc : Occurs P pc factorScan)
    (safe : StoreBound B m) (h : ValuationPorts m s d w p e) (ptr : m 11=(t:ℤ)) (last : m 12=(stop:ℤ))
    (dst : m 13=(f:ℤ)) (fl : 14 ≤ f) (tc : t+1 ≤ B) (fc : f+1 ≤ B) :
    ∃ z, BoundedPath P ⟨pc+23,m⟩ ⟨pc,z⟩ 4 B ∧ FactorPorts z s d w (t+1) stop (f+1) ∧ z f=(e:ℤ) ∧
      ∀ j, j ≠ 11 → j ≠ 13 → j ≠ f → z j=m j := by
  have i23 : P.getD (pc+23) .halt=.arithmetic .add (.direct 9) (.constant 0) (.indirect 13) := loc ⟨23,by decide⟩
  have i24 : P.getD (pc+24) .halt=.arithmetic .add (.direct 11) (.constant 1) (.direct 11) := loc ⟨24,by decide⟩
  have i25 : P.getD (pc+25) .halt=.arithmetic .add (.direct 13) (.constant 1) (.direct 13) := loc ⟨25,by decide⟩
  have i26 : P.getD (pc+26) .halt=.branch .eq (.constant 0) (.constant 0) pc := loc ⟨26,by decide⟩
  let b:=Function.update m f (e:ℤ)
  let u:=Function.update b 11 ((t+1:ℕ):ℤ)
  let z:=Function.update u 13 ((f+1:ℕ):ℤ)
  have p1 : BoundedPath P ⟨pc+23,m⟩ ⟨pc+24,b⟩ 1 B := registerWrite_path i23 (congrArg some h.exponent)
    (y:=0) rfl (by simp [arithmetic]) (by simp [address,dst]) safe (h.exponent ▸ safe 9)
  have bt : b 11=(t:ℤ) := (Function.update_of_ne (by omega : 11 ≠ f) _ _).trans ptr
  have p2 : BoundedPath P ⟨pc+24,b⟩ ⟨pc+25,u⟩ 1 B := registerWrite_path i24 (congrArg some bt)
    (y:=1) rfl (by simp [arithmetic]) rfl (boundedPath_final p1) tc
  have uf : u 13=(f:ℤ) := by simpa [u,b,Function.update_of_ne (show 13 ≠ f by omega)] using dst
  have p3 : BoundedPath P ⟨pc+25,u⟩ ⟨pc+26,z⟩ 1 B := registerWrite_path i25 (congrArg some uf)
    (y:=1) rfl (by simp [arithmetic]) rfl (boundedPath_final p2) fc
  have next : step P ⟨pc+26,z⟩=some ⟨pc,z⟩ := by unfold step;rw [i26];rfl
  have fr (j : ℕ) (o11 : j ≠ 11) (o13 : j ≠ 13) (off : j ≠ f) : z j=m j :=
    (Function.update_of_ne o13 _ _).trans ((Function.update_of_ne o11 _ _).trans (Function.update_of_ne off _ _))
  refine ⟨z,boundedPath_trans p1 (boundedPath_trans p2 (boundedPath_trans p3 (unchangedStep next (boundedPath_final p3)))),
    ⟨?_,?_,?_,by simp [z,u],?_,Function.update_self ..⟩,by simp [z,u,b,Function.update_of_ne (show f ≠ 11 by omega),Function.update_of_ne (show f ≠ 13 by omega)],fr⟩
  all_goals apply (fr _ (by decide) (by decide) (by omega)).trans
  all_goals first | exact h.src | exact h.dst | exact h.width | exact last

private theorem exponent_lt_width {a p w : ℕ} (ha : 0<a) (hp : p.Prime) (fit : a<2^w) :
    a.factorization p<w := by
  have v := Nat.ordProj_le p ha.ne'
  have base := Nat.pow_le_pow_left hp.two_le (a.factorization p)
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (base.trans_lt (v.trans_lt fit))

/-- Visit the whole prime table. Each exponent is written to the
corresponding output cell; the final live word contains the residual
cofactor. The supplied mathematical prime list describes table contents,
and its exponents are never given to the code. -/
theorem factorScan_run (P : Program) (pc B s d w t f a : ℕ) (ps : List ℕ) (m : Memory)
    (loc : Occurs P pc factorScan) (safe : StoreBound B m) (ports : FactorPorts m s d w t (t+ps.length) f)
    (pos : 0<a) (sl : 14 ≤ s) (dl : 14 ≤ d) (tl : 14 ≤ t) (fl : 14 ≤ f)
    (sb : s+w ≤ B) (db : d+w ≤ B) (tb : t+ps.length ≤ B) (fb : f+ps.length ≤ B)
    (buffers : s+w ≤ d ∨ d+w ≤ s) (tables : t+ps.length ≤ f ∨ f+ps.length ≤ t)
    (space : ∀ i<ps.length, Apart s d w (t+i) ∧ Apart s d w (f+i))
    (primes : ∀ p∈ps, p.Prime ∧ 2*p ≤ B)
    (table : ∀ i<ps.length, m (t+i)=(ps.getD i 0:ℤ)) (input : NaturalWord m s w a) :
    ∃ z out tmp, BoundedPath P ⟨pc,m⟩ ⟨pc+27,z⟩ (((10*w+11)*(w+1)+7)*ps.length+1) B ∧
      ((out=s ∧ tmp=d) ∨ (out=d ∧ tmp=s)) ∧ FactorPorts z out tmp w (t+ps.length) (t+ps.length) (f+ps.length) ∧
      NaturalWord z out w (residual a ps) ∧
      (∀ i<ps.length, z (f+i)=((powers a ps).getD i 0:ℤ)) ∧
      ∀ j, 14 ≤ j → Apart s d w j → (j<f ∨ f+ps.length ≤ j) → z j=m j := by
  have i0 : P.getD pc .halt=.branch .ge (.direct 11) (.direct 12) (pc+27) := loc ⟨0,by decide⟩
  induction ps generalizing s d t f a m with
  | nil =>
    have stop : step P ⟨pc,m⟩=some ⟨pc+27,m⟩ := by
      unfold step;rw [i0];simp [ANTLocal.IntRAM.read,comparison,ports.table,ports.finish]
    exact ⟨m,s,d,by simpa using unchangedStep stop safe,.inl ⟨rfl,rfl⟩,by simpa using ports,input,
      fun _ hi => by simp at hi,fun _ _ _ _ => rfl⟩
  | cons p ps ih =>
    let endPtr := t+(p::ps).length
    have entered : step P ⟨pc,m⟩=some ⟨pc+1,m⟩ := by
      unfold step;rw [i0];simp [ANTLocal.IntRAM.read,comparison,ports.table,ports.finish]
    obtain ⟨pp,cap⟩ := primes p (by simp)
    have firstVal : m t=(p:ℤ) := by simpa using table 0 (by simp)
    obtain ⟨u,init,uc,uf⟩ := prepare P pc B s d w t endPtr f p m loc safe ports firstVal
    let e := a.factorization p
    let b:=cofactor a p
    have prod : p^e*b=a := Nat.ordProj_mul_ordCompl_eq_self a p
    have hp : ¬p∣b := Nat.not_dvd_ordCompl pp pos.ne'
    have fit := exponent_lt_width pos pp input.fits
    have iu : NaturalWord u s w (p^e*b) := prod.symm ▸
      (⟨input.fits,fun j hj => (uf _ (by omega) (by omega)).trans (input.digits j hj)⟩ : NaturalWord u s w a)
    obtain ⟨v,out,tmp,trial,alt,vc,vw,vf⟩ := valuation_run P (pc+3) B s d w p 0 e b u (valuationAt loc)
      (boundedPath_final init) uc pp.pos hp cap (by omega) (by omega) sb db buffers (by dsimp [e];omega) iu
    have firstPath := boundedPath_trans (unchangedStep entered safe) (boundedPath_trans init trial)
    have low (j : ℕ) (lo : 11 ≤ j) (hi : j<14) : v j=m j :=
      (vf j lo (.inl (by omega)) (.inl (by omega))).trans (uf _ (by omega) (by omega))
    have control : ValuationPorts v out tmp w p e := by simpa using vc
    obtain ⟨v',written,advanced,writtenE,after⟩ := save P pc B out tmp w (t) endPtr f p e v loc
      (boundedPath_final firstPath) control ((low 11 (by decide) (by decide)).trans ports.table)
      ((low 12 (by decide) (by decide)).trans ports.finish) ((low 13 (by decide) (by decide)).trans ports.output)
      fl (by simp at tb;omega) (by simp at fb;omega)
    have head := boundedPath_trans firstPath written
    have forward (j : ℕ) (hj : 14 ≤ j) (off : Apart s d w j) (other : j ≠ f) : v' j=m j :=
      (after j (by omega) (by omega) other).trans ((vf j (by omega) off.1 off.2).trans (uf j (by omega) (by omega)))
    have sym (j : ℕ) : Apart out tmp w j ↔ Apart s d w j := by
      obtain ⟨rfl,rfl⟩|⟨rfl,rfl⟩ := alt
      · rfl
      · exact and_comm
    have nonzero : 0<b := Nat.ordCompl_pos p pos.ne'
    have nextWord : NaturalWord v' out w b := by
      have distinct : Apart out tmp w f := (sym f).mpr (by simpa using (space 0 (by simp)).2)
      refine ⟨vw.fits,fun j hj => ?_⟩
      have hf := distinct.1
      have hlo : 14 ≤ out := by rcases alt with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
      exact (after _ (by omega) (by omega) (by omega)).trans (vw.digits j hj)
    have ltLen : (p::ps).length=ps.length+1 := rfl
    have len : t+1+ps.length=endPtr := by dsimp [endPtr];omega
    have clean : FactorPorts v' out tmp w (t+1) (t+1+ps.length) (f+1) := len.symm ▸ advanced
    have topOut : 14 ≤ out ∧ 14 ≤ tmp ∧ out+w ≤ B ∧ tmp+w ≤ B ∧ (out+w ≤ tmp ∨ tmp+w ≤ out) := by
      rcases alt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
    have nextSpace (i : ℕ) (hi : i<ps.length) : Apart out tmp w (t+1+i) ∧ Apart out tmp w (f+1+i) := by
      rcases space (i+1) (by simp;omega) with ⟨a1,a2⟩
      rw [show t+1+i=t+(i+1) by omega,show f+1+i=f+(i+1) by omega]
      exact ⟨(sym _).mpr a1,(sym _).mpr a2⟩
    have nextTable (i : ℕ) (hi : i<ps.length) : v' (t+1+i)=(ps.getD i 0:ℤ) := by
      have axis := space (i+1) (by simp;omega)
      have orig := table (i+1) (by simp;omega)
      rw [show t+1+i=t+(i+1) by omega,forward _ (by omega) axis.1 (by omega)]
      exact orig
    obtain ⟨z,S,D,tail,switched,zc,word,exps,keep⟩ := ih out tmp (t+1) (f+1) b v' (boundedPath_final head) clean
      nonzero topOut.1 topOut.2.1 (by omega) (by omega) topOut.2.2.1 topOut.2.2.2.1 (by omega) (by omega)
      topOut.2.2.2.2 (by omega) nextSpace (fun q hq => primes q (List.mem_cons_of_mem _ hq)) nextTable nextWord
    have limits : (10*w+11)*(e+1) ≤ (10*w+11)*(w+1) := Nat.mul_le_mul_left _ (by dsimp [e];omega)
    have result : (S=s ∧ D=d) ∨ (S=d ∧ D=s) := by rcases alt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> first | exact switched | exact switched.symm
    have frange : Apart out tmp w f := (sym f).mpr (by simpa using (space 0 (by simp)).2)
    refine ⟨z,S,D,boundedPath_mono (boundedPath_trans head tail) (by rw [List.length_cons,Nat.mul_succ ((10*w+11)*(w+1)+7) ps.length];omega),
      result,?_,word,?_,?_⟩
    · simpa only [List.length_cons,show f+1+ps.length=f+(ps.length+1) by omega,show t+1+ps.length=t+(ps.length+1) by omega] using zc
    · intro i hi
      cases i with
      | zero => simpa [powers,e] using (keep f fl frange (.inl (by omega))).trans writtenE
      | succ i => simpa [powers,b,Nat.add_assoc,Nat.add_comm 1] using exps i (by simp at hi;omega)
    · intro j hj outside unused
      exact (keep j hj ((sym j).mpr outside) (by omega)).trans (forward j hj outside (by omega))

end ANTLocal.Ch15.SmoothTrialDivision
