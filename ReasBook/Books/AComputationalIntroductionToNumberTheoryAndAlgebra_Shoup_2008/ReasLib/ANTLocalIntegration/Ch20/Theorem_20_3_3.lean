/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Exercise_20_3_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.Theorem_20_3_1
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Algorithm_20_3_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.Theorem_20_5_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomFieldRAM
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.CharP.CharAndCard
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Data.Nat.Size
@[expose] public section
open Polynomial ANTLocal.Computation
open scoped ENNReal


open ANTLocal.Computation.FieldRAM
namespace ANTLocal.Ch20.SquarefreeKernels
variable {F : Type*} [Field F]

/-- Binary field exponentiation. The natural input is the exponent, the sole field
input is the base, and the two field cells hold the running base and accumulator. -/
def binaryPowerProgram : Program :=
  [.natConst 1 1, .natConst 2 0, .natConst 3 2, .fieldConst 1 1,
   .branchNatEq 0 2 11 5, .natMod 4 0 3, .branchNatEq 4 2 8 7,
   .fieldMul 1 1 2, .fieldMul 2 2 2, .natDiv 0 0 3, .jump 4,
   .fieldMove 2 1, .halt]

private noncomputable abbrev powSteps (s : State F) (k : ℕ) := (step binaryPowerProgram)^[k] s

private structure PowReady (s : State F) (e : ℕ) (x z : F) : Prop where
  pc : s.pc=4
  status : s.status=.running
  exponent : s.naturals 0=e
  one : s.naturals 1=1
  zero : s.naturals 2=0
  two : s.naturals 3=2
  base : s.fields 0=x
  accum : s.fields 1=z
  space : s.fieldSpace=2

private def PowResult (s : State F) (a : F) (ops : ℕ) : Prop :=
  s.status=.done ∧ readOutput s = ⟨[],[a]⟩ ∧ s.fieldOps≤ops ∧ s.fieldSpace=2

private theorem pow_round (s : State F) (e : ℕ) (x z : F) (h : PowReady s e x z) (hn : e≠0) :
    let odd := e%2≠0
    let k := if odd then 7 else 6
    let t := powSteps s k
    PowReady t (e/2) (x*x) (if odd then z*x else z) ∧ t.fieldOps ≤ s.fieldOps+2 := by
  classical
  obtain ⟨sp,st,se,s1,s0,s2,sx,sz,sw⟩ := h
  let v := powSteps s 3
  have hv : v.pc=(if e%2=0 then 8 else 7) ∧ v.status=.running ∧
      v.naturals=Function.update s.naturals 4 (e%2) ∧ v.fields=s.fields ∧
      v.fieldOps=s.fieldOps ∧ v.fieldSpace=2 := by
    simp [v,powSteps,Function.iterate_succ_apply,step,binaryPowerProgram,nextNat,
      sp,st,se,s1,s0,s2,sx,sz,sw,hn]
  obtain ⟨vp,vt,vn,vf,vo,vw⟩ := hv
  by_cases even : e%2=0
  · simp only [even,ne_eq,not_true_eq_false,if_false] at vp ⊢
    rw [show powSteps s 6 = powSteps v 3 from Function.iterate_add_apply _ 3 3 s]
    constructor
    · constructor <;> simp [powSteps,Function.iterate_succ_apply,step,binaryPowerProgram,
        nextNat,nextField,touch,vp,vt,vn,vf,vo,vw,se,s1,s0,s2,sx,sz]
    · simp [powSteps,Function.iterate_succ_apply,step,binaryPowerProgram,
        nextNat,nextField,touch,vp,vt,vn,vf,vo,vw,se,s1,s0,s2,sx,sz]
  · simp only [even,ne_eq,not_false_eq_true,if_true,if_false] at vp ⊢
    let u := powSteps v 1
    have hu : u.pc=8 ∧ u.status=.running ∧ u.naturals=v.naturals ∧ u.fields 0=x ∧
        u.fields 1=z*x ∧ u.fieldOps=s.fieldOps+1 ∧ u.fieldSpace=2 := by
      simp [u,powSteps,step,binaryPowerProgram,nextField,touch,vp,vt,vn,vf,vo,vw,se,s1,s0,s2,sx,sz]
    obtain ⟨up,ut,un,ux,uz,uo,uw⟩ := hu
    rw [show powSteps s 7=powSteps u 3 by
      change powSteps s ((3+1)+3) = _
      unfold powSteps
      rw [Function.iterate_add_apply,Function.iterate_add_apply]]
    constructor
    · constructor <;> simp [powSteps,Function.iterate_succ_apply,step,binaryPowerProgram,
        nextNat,nextField,touch,up,ut,un,ux,uz,uo,uw,vn,se,s1,s0,s2]
    · simp [powSteps,Function.iterate_succ_apply,step,binaryPowerProgram,
        nextNat,nextField,touch,up,ut,un,ux,uz,uo,uw,vn,se,s1,s0,s2]

set_option maxHeartbeats 1000000 in
private theorem pow_loop (e : ℕ) (s : State F) (x z : F) (h : PowReady s e x z) :
    ∃ k ≤ 7*e.size+3, PowResult (powSteps s k) (z*x^e) (s.fieldOps+2*e.size) := by
  classical
  induction e using Nat.strong_induction_on generalizing s x z with
  | h e ih =>
    by_cases hn : e=0
    · subst e
      obtain ⟨sp,st,se,s1,s0,s2,sx,sz,sw⟩ := h
      let t := powSteps s 2
      have ht : t.pc=12 ∧ t.status=.running ∧ t.naturals=s.naturals ∧ t.fields 0=z ∧
          t.fieldOps=s.fieldOps ∧ t.fieldSpace=2 := by
        simp [t,powSteps,Function.iterate_succ_apply,step,binaryPowerProgram,
          nextField,touch,sp,st,se,s1,s0,s2,sx,sz,sw]
      obtain ⟨tp,tt,tn,tf,tc,tw⟩ := ht
      refine ⟨3,by decide,?_⟩
      rw [show powSteps s 3 = powSteps t 1 from Function.iterate_add_apply _ 1 2 s]
      simp [PowResult,powSteps,step,binaryPowerProgram,tp,tt,tn,tf,tc,tw,se,s1,
        readOutput,List.ofFn_succ]
    · let k := if e%2≠0 then 7 else 6
      let t := powSteps s k
      let z' := if e%2≠0 then z*x else z
      obtain ⟨hr,ho⟩ := pow_round s e x z h hn
      have size_eq : e.size=(e/2).size+1 := by
        have nn : Nat.bit e.bodd e.div2 ≠ 0 := by simpa using hn
        calc e.size = (Nat.bit e.bodd e.div2).size := congrArg Nat.size (Nat.bit_bodd_div2 e).symm
             _ = e.div2.size+1 := Nat.size_bit nn
             _ = _ := rfl
      have eq : z'*(x*x)^(e/2)=z*x^e := by
        rw [← sq,← pow_mul]
        by_cases hh : e%2=0
        · simp [z',hh,show 2*(e/2)=e by omega]
        · have heq : x^e = x^(2*(e/2))*x := by
            calc x^e = x^(2*(e/2)+1) := congrArg (fun j : ℕ ↦ x^j) (by omega)
                 _ = _ := pow_succ ..
          have hz : z'=z*x := if_pos hh
          rw [heq,hz]
          ring
      obtain ⟨j,hj,done⟩ := ih (e/2) (by omega) t (x*x) z' hr
      obtain ⟨ds,dr,dc,dw⟩ := done
      rw [eq] at dr
      refine ⟨j+k,by dsimp [k];split <;> omega,?_⟩
      rw [show powSteps s (j+k)=powSteps t j from Function.iterate_add_apply ..]
      refine ⟨ds,dr,?_,dw⟩
      change t.fieldOps ≤ s.fieldOps+2 at ho
      omega

/-- The binary program computes the entire field power, including exponent zero,
using at most two field operations per exponent bit and two cells in total. -/
theorem binaryPowerProgram_verified (x : F) (e : ℕ) :
    ∃ fuel ≤ 7*e.size+7, ∃ ops ≤ 2*e.size,
      Executes binaryPowerProgram ⟨[e],[x]⟩ ⟨[],[x^e]⟩ fuel ops 2 := by
  classical
  let I : Input F := ⟨[e],[x]⟩
  let s := powSteps (initial I) 4
  have hs : PowReady s e x 1 ∧ s.fieldOps=0 := by
    constructor
    · constructor <;> simp [s,powSteps,Function.iterate_succ_apply,binaryPowerProgram,step,nextNat,
        nextField,touch,initial,I]
    · simp [s,powSteps,Function.iterate_succ_apply,binaryPowerProgram,step,nextNat,nextField,touch,initial,I]
  obtain ⟨k,hk,ds,do',dop,dw⟩ := pow_loop e s x 1 hs.1
  have run_eq (m : ℕ) : run binaryPowerProgram I m = powSteps (initial I) m := by
    induction m with
    | zero => rfl
    | succ m hm => rw [run,hm];exact (Function.iterate_succ_apply' ..).symm
  refine ⟨k+4,by omega,(powSteps s k).fieldOps,by simpa [hs.2] using dop,?_⟩
  unfold Executes
  rw [run_eq,show powSteps (initial I) (k+4)=powSteps s k from Function.iterate_add_apply ..]
  exact ⟨ds,by simpa using do',rfl,dw⟩

/-- Compact a densely encoded p-th power in place, copying precisely the
coefficients with indices divisible by p. Emit the multiplicity p. -/
def contractProgram : Program :=
  [.natConst 3 1, .natSub 4 2 3, .natDiv 4 4 0, .natAdd 4 4 3, .natConst 5 0,
   .branchNatLt 5 4 6 10, .natMul 6 5 0, .fieldMove 5 6, .natAdd 5 5 3, .jump 5,
   .natAdd 2 4 7, .natAdd 3 0 7, .natAdd 1 4 7, .natConst 0 2, .halt]
private noncomputable abbrev strideSteps (s : State F) (k : ℕ) := (step contractProgram)^[k] s

private structure StrideReady (s : State F) (p m i n : ℕ) (raw : ℕ → F) : Prop where
  pc : s.pc=5
  status : s.status=.running
  stride : s.naturals 0=p
  one : s.naturals 3=1
  outputLength : s.naturals 4=m
  index : s.naturals 5=i
  zero : s.naturals 7=0
  consumed : ∀ j < i, s.fields j=raw (j*p)
  remaining : ∀ j, i≤j → j<n → s.fields j=raw j
  ops : s.fieldOps=0
  space : s.fieldSpace=n

private theorem stride_loop (raw : ℕ → F) (p m n : ℕ) (pp : 0<p) (hm : m≤n)
    (hr : ∀ j < m, j*p<n) (k : ℕ) (s : State F) (i : ℕ) (hk : i+k=m)
    (h : StrideReady s p m i n raw) :
    let z := strideSteps s (5*k+6)
    z.status=.done ∧ z.fieldSpace=n ∧ z.fieldOps=0 ∧ z.naturals 0=2 ∧
      z.naturals 1=m ∧ z.naturals 2=m ∧ z.naturals 3=p ∧
      ∀ j < m, z.fields j=raw (j*p) := by
  classical
  induction k generalizing i s with
  | zero =>
    have heq : i=m := by omega
    obtain ⟨pc,st,sp,so,sm,si,sz,old,_,ops,space⟩ := h
    let t := strideSteps s 3
    have v : t.pc=12 ∧ t.status=.running ∧ t.naturals 2=m ∧ t.naturals 3=p ∧
        t.naturals 4=m ∧ t.naturals 7=0 ∧ t.fieldOps=0 ∧ t.fieldSpace=n ∧ t.fields=s.fields := by
      simp [t,strideSteps,Function.iterate_succ_apply,step,contractProgram,nextNat,
        pc,st,sp,so,sm,si,sz,ops,space,heq]
    obtain ⟨tp,ts,t2,t3,t4,t7,to',tw,tf⟩ := v
    change (strideSteps s (3+3)).status=.done ∧ _
    rw [show strideSteps s (3+3)=strideSteps t 3 from Function.iterate_add_apply ..]
    have post : (strideSteps t 3).status=.done ∧ (strideSteps t 3).fieldSpace=n ∧
        (strideSteps t 3).fieldOps=0 ∧ (strideSteps t 3).naturals 0=2 ∧
        (strideSteps t 3).naturals 1=m ∧ (strideSteps t 3).naturals 2=m ∧
        (strideSteps t 3).naturals 3=p ∧ (strideSteps t 3).fields=s.fields := by
      simp [strideSteps,Function.iterate_succ_apply,step,contractProgram,nextNat,
        tp,ts,t2,t3,t4,t7,to',tw,tf,max_eq_left hm]
    obtain ⟨a,b,c,d,e,f,g,fields⟩ := post
    exact ⟨a,b,c,d,e,f,g,by simpa [fields,← heq] using old⟩
  | succ k ih =>
    obtain ⟨pc,st,sp,so,sm,si,sz,old,rest,ops,space⟩ := h
    have hi : i<m := by omega
    have inh : i + 1 ≤ n := by omega
    have src : i * p < n := hr i hi
    have isrc : i ≤ i*p := by simpa using Nat.mul_le_mul_left i pp
    let t := strideSteps s 3
    have tv : t.pc=8 ∧ t.status=.running ∧ t.naturals=Function.update s.naturals 6 (i*p) ∧
        t.fields=Function.update s.fields i (raw (i*p)) ∧ t.fieldSpace=n ∧ t.fieldOps=0 := by
      have max1 : max n (i+1)=n := by omega
      have max2 : max n (i*p+1)=n := by omega
      simp [t,strideSteps,Function.iterate_succ_apply,contractProgram,step,nextNat,
        nextField,touch,pc,st,sp,so,sm,si,sz,ops,space,hi,rest _ isrc src,max1,max2,
        max_assoc,max_left_comm,max_comm, max_eq_left, max_eq_right, inh,src]
    obtain ⟨tp,ts,tn,tf,tw,to'⟩ := tv
    let u := strideSteps t 2
    have uv : u.pc=5 ∧ u.status=.running ∧ u.naturals=Function.update t.naturals 5 (i+1) ∧
        u.fields=t.fields ∧ u.fieldSpace=n ∧ u.fieldOps=0 := by
      simp [u,strideSteps,Function.iterate_succ_apply,contractProgram,step,nextNat,
        tp,ts,tn,tf,tw,to',si,so]
    obtain ⟨up,us,un,uf,uw,uo⟩ := uv
    have ready : StrideReady u p m (i+1) n raw := by
      refine ⟨up,us,by simp [un,tn,sp],by simp [un,tn,so],by simp [un,tn,sm],
        by simp [un],by simp [un,tn,sz],?_,?_,uo,uw⟩
      · intro j hj
        by_cases eq : j=i
        · simp [eq,uf,tf]
        · simp [uf,tf,Function.update_of_ne eq,old j (by omega)]
      · intro j hj hjn
        simp [uf,tf,Function.update_of_ne (show j≠i by omega),rest j (by omega) hjn]
    have post := ih u (i+1) (by omega) ready
    rw [show 5*(k+1)+6=((5*k+6)+2)+3 by omega]
    unfold strideSteps at post ⊢
    rw [Function.iterate_add_apply,Function.iterate_add_apply]
    exact post

private theorem denseRead (raw : ℕ → F) (n j : ℕ) (hj : j<n) :
    (List.ofFn (fun i : Fin n ↦ raw i))[j]?.getD 0 = raw j := by
  rw [List.getElem?_ofFn,dif_pos hj]
  rfl

private theorem stride_output (s : State F) (raw : ℕ → F) (p m : ℕ)
    (n0 : s.naturals 0=2) (n1 : s.naturals 1=m) (n2 : s.naturals 2=m)
    (n3 : s.naturals 3=p) (hv : ∀ j < m, s.fields j=raw (j*p)) :
    readOutput s=⟨[m,p],List.ofFn (fun i : Fin m ↦ raw (i.val*p))⟩ := by
  simp only [readOutput,n0,n1]
  congr 1
  · simp [List.ofFn_succ,n2,n3]
  · exact congrArg List.ofFn (funext fun j ↦ hv j j.isLt)

set_option maxHeartbeats 900000 in
/-- For canonical p-th powers the length is p*(m-1)+1. The compaction machine
returns m field elements in exactly 5*m+11 instructions and zero charged field
operations. Every move stays within the original coefficient buffer. -/
theorem contractProgram_verified (raw : ℕ → F) (p w m : ℕ) (hp : 0<p) (hm : 0<m) :
    let n := (m-1)*p+1
    Executes contractProgram ⟨[p,w,n],List.ofFn (fun i : Fin n ↦ raw i)⟩
      ⟨[m,p],List.ofFn (fun i : Fin m ↦ raw (i.val*p))⟩ (5*m+11) 0 n := by
  classical
  let n := (m-1)*p+1
  let I : Input F := ⟨[p,w,n],List.ofFn (fun i : Fin n ↦ raw i)⟩
  let s := strideSteps (initial I) 5
  have hmle : m≤n := by
    have := Nat.mul_le_mul_left (m-1) hp
    dsimp [n];omega
  have hq : (n-1)/p+1=m := by simp [n,Nat.mul_div_cancel _ hp];omega
  have nr : ∀ j < m, j*p<n := by
    intro j hj
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_right p (by omega))
  have ready : StrideReady s p m 0 n raw := by
    have hs : s.pc=5 ∧ s.status=.running ∧ s.naturals 0=p ∧ s.naturals 3=1 ∧
        s.naturals 4=m ∧ s.naturals 5=0 ∧ s.naturals 7=0 ∧
        s.fields=(initial I).fields ∧ s.fieldOps=0 ∧ s.fieldSpace=n := by
      simp [s,strideSteps,Function.iterate_succ_apply,step,contractProgram,nextNat,initial,I,n,Nat.mul_div_cancel _ hp]
      omega
    obtain ⟨pc,st,s0,s3,s4,s5,s7,sf,sc,sw⟩ := hs
    exact ⟨pc,st,s0,s3,s4,s5,s7,by simp,by
      intro j _ hj
      rw [sf]
      change (List.ofFn (fun k : Fin n ↦ raw k))[j]?.getD 0 = raw j
      exact denseRead raw n j hj,sc,sw⟩
  obtain ⟨done,space,op,n0,n1,n2,n3,fields⟩ := stride_loop raw p m n hp hmle nr m s 0 (by simp) ready
  have run_eq (k : ℕ) : run contractProgram I k = strideSteps (initial I) k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [run,ih];exact (Function.iterate_succ_apply' ..).symm
  let t := strideSteps s (5*m+6)
  have eq : run contractProgram I (5*m+11) = t := by
    rw [run_eq,show 5*m+11=(5*m+6)+5 by omega]
    exact Function.iterate_add_apply ..
  change Executes contractProgram I ⟨[m,p],List.ofFn (fun i : Fin m ↦ raw (i.val*p))⟩ (5*m+11) 0 n
  unfold Executes
  rw [eq]
  exact ⟨done,stride_output t raw p m n0 n1 n2 n3 fields,op,space⟩

private theorem size_pow_bound (p e : ℕ) :
    (p^e).size ≤ e*p.size+1 := by
  cases e with
  | zero => simp
  | succ k =>
    have h : p^(k+1) < (2^p.size)^(k+1) := Nat.pow_lt_pow_left (Nat.lt_size_self _) (by omega)
    rw [← pow_mul] at h
    exact (Nat.size_le.mpr h).trans (by rw [Nat.mul_comm p.size];omega)

/-- Raising a coefficient to p^(w-1) in a field of size p^w computes its unique
p-th root. The binary machine certifies the field-operation cost of this step. -/
theorem coefficientRoot_verified [Fintype F] (p w : ℕ) (hw : 0<w)
    (hc : Fintype.card F=p^w) (x : F) :
    let e := p^(w-1)
    (x^e)^p=x ∧ ∃ fuel ≤ 7*e.size+7, ∃ ops ≤ 2*((w-1)*p.size+1),
      Executes binaryPowerProgram ⟨[e],[x]⟩ ⟨[],[x^e]⟩ fuel ops 2 := by
  have he : p^(w-1)*p = p^w := by
    rw [← pow_succ,show w-1+1=w by omega]
  refine ⟨?_,?_⟩
  · rw [← pow_mul,he,← hc,FiniteField.pow_card]
  · obtain ⟨k,hk,c,hc',run⟩ := binaryPowerProgram_verified x (p^(w-1))
    exact ⟨k,hk,c,hc'.trans (Nat.mul_le_mul_left 2 (size_pow_bound p (w-1))),run⟩

/-- Contract the exponents and apply inverse Frobenius to every coefficient. -/
noncomputable def extractedRoot [Fintype F] (p w : ℕ) [ExpChar F p] (f : F[X]) : F[X] :=
  (contract p f).map (iterateFrobenius F p (w-1))

/-- Correctness of the zero-derivative branch on an arbitrary finite field. The
actual coefficient read at position j*p is precisely the base for that root call. -/
theorem extractedRoot_correct [Fintype F] (p w : ℕ) [Fact p.Prime] [CharP F p]
    (hw : 0<w) (hc : Fintype.card F=p^w) (f : F[X]) (hg : derivative f=0) :
    (extractedRoot p w f)^p=f ∧ ∀ j : ℕ, (extractedRoot p w f).coeff j=(f.coeff (j*p))^(p^(w-1)) := by
  let root := extractedRoot p w f
  have hp := (Fact.out : Nat.Prime p).ne_zero
  have he : p^(w-1)*p=p^w := by rw [←pow_succ,show w-1+1=w by omega]
  constructor
  · rw [← map_frobenius_expand]
    unfold extractedRoot
    rw [← map_expand,map_map]
    have hh : (frobenius F p).comp (iterateFrobenius F p (w-1)) = RingHom.id F := by
      ext a
      simp [frobenius_def,iterateFrobenius_def,← pow_mul,he,← hc,FiniteField.pow_card]
    rw [hh,map_id,expand_contract p hg hp]
  · intro j
    simp [extractedRoot,coeff_contract hp,iterateFrobenius_def]

/-- In a prime field the inseparable input g^p has unchanged coefficients at
positions 0,p,2p,... . If g is squarefree, compaction is already its entire
squarefree decomposition, with the source-encoded multiplicity p. -/
theorem primeFieldPower_decomposition [Fintype F] (p : ℕ) (hp : p.Prime)
    (hF : Fintype.card F=p) (g : F[X]) (hg : g.Monic) (hs : Squarefree g)
    (hd : 0 < g.natDegree) :
    let f := g^p
    let factors := [(g,p)]
    ∃ out : Output F, ANTLocal.Ch20.factorizationOutput out factors ∧
      ANTLocal.Ch20.squarefreeDecomposition f factors ∧
      ComputesWithWorkspace contractProgram (polynomialInput [p,1] [f]) out 0 0 := by
  classical
  let f := g^p
  let m := g.natDegree+1
  let n := (m-1)*p+1
  have expand_eq : expand F p g = f := by
    change expand F p g = g^p
    rw [← hF]
    exact FiniteField.expand_card g
  have deg : f.natDegree+1=n := by
    dsimp [f,n,m]
    simp [natDegree_pow,Nat.mul_comm]
  have coeff (i : ℕ) : f.coeff (i*p)=g.coeff i := by
    rw [← expand_eq,coeff_expand_mul hp.pos]
  let out : Output F := ⟨[m,p],polynomialCoefficients g⟩
  have raw := contractProgram_verified f.coeff p 1 m hp.pos (by dsimp [m];omega)
  have inp : polynomialInput [p,1] [f] =
      (⟨[p,1,n],List.ofFn (fun i : Fin n ↦ f.coeff i)⟩ : Input F) := by
    simp [polynomialInput,polynomialCoefficients,deg]
  have out_eq : out = (⟨[m,p],List.ofFn (fun i : Fin m ↦ f.coeff (i.val*p))⟩ : Output F) := by
    simp [out,polynomialCoefficients,m,coeff]
  have gn : g ≠ 1 := by intro e; simp [e] at hd
  dsimp only
  refine ⟨out,?_,?_,?_⟩
  · simp [ANTLocal.Ch20.factorizationOutput,out,m]
  · simp [ANTLocal.Ch20.squarefreeDecomposition,hg,gn,hs,hp.pos]
  · refine ⟨5*m+11,0,n,?_,le_rfl,?_⟩
    · change Executes contractProgram (polynomialInput [p,1] [f]) out _ 0 n
      rw [inp,out_eq]
      exact raw
    · change n≤(polynomialInput [p,1] [f]).fields.length+0
      simp [inp,n]

/-- The complete zero-derivative extraction stage from the source input layout.
Compaction reads the original buffer. Each element of its output is fed to a
verified inverse-Frobenius invocation, and the sum uses the actual operation counters. -/
theorem zeroDerivative_kernels_verified [Fintype F] (p w : ℕ) (hp : Nat.Prime p)
    (hw : 0 < w) (hc : Fintype.card F=p^w) (f : F[X]) (hd : derivative f=0) :
    ∃ (g : F[X]) (m : ℕ) (cols : Fin m → F) (ops fuel : Fin m → ℕ),
      g^p=f ∧ m=f.natDegree/p+1 ∧
      (∃ k : ℕ, Executes contractProgram (polynomialInput [p,w] [f])
        ⟨[m,p],List.ofFn cols⟩ k 0 (f.natDegree+1)) ∧
      (∀ j : Fin m, Executes binaryPowerProgram ⟨[p^(w-1)],[cols j]⟩
          ⟨[],[g.coeff j.val]⟩ (fuel j) (ops j) 2) ∧
      (∑ j : Fin m, ops j) ≤ m*(2*((w-1)*p.size+1)) := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  letI : CharP F p := charP_of_card_eq_prime_pow hc
  let m := (contract p f).natDegree+1
  let y : Fin m → F := fun j ↦ f.coeff (j.val*p)
  let g := extractedRoot p w f
  obtain ⟨hg,hcoeff⟩ := extractedRoot_correct p w hw hc f hd
  have hdeg : f.natDegree=(contract p f).natDegree*p := by
    calc f.natDegree = (expand F p (contract p f)).natDegree :=
           congrArg natDegree (expand_contract p hd hp.ne_zero).symm
         _ = _ := natDegree_expand ..
  have hm : 0<m := by dsimp [m];omega
  have hlen : f.natDegree+1=(m-1)*p+1 := by simp [m,hdeg]
  have packed := contractProgram_verified f.coeff p w m hp.pos hm
  have inp : polynomialInput [p,w] [f] = (⟨[p,w,(m-1)*p+1],
      List.ofFn (fun i : Fin ((m-1)*p+1) ↦ f.coeff i)⟩ : Input F) := by
    simp [polynomialInput,polynomialCoefficients,hlen]
  have every (j : Fin m) : ∃ k c, c≤2*((w-1)*p.size+1) ∧
      Executes binaryPowerProgram ⟨[p^(w-1)],[y j]⟩ ⟨[],[g.coeff j.val]⟩ k c 2 := by
    obtain ⟨_,k,_,c,ce,he⟩ := coefficientRoot_verified p w hw hc (y j)
    exact ⟨k,c,ce,by simpa only [g,hcoeff,y] using he⟩
  choose fuel ops hcost hr using every
  refine ⟨g,m,y,ops,fuel,hg,?_,⟨5*m+11,?_⟩,hr,?_⟩
  · simp [m,hdeg,Nat.mul_div_cancel _ hp.pos]
  · rw [inp,hlen]
    exact packed
  · calc ∑ j : Fin m, ops j ≤ ∑ _j : Fin m, 2*((w-1)*p.size+1) :=
           Finset.sum_le_sum (fun j _ ↦ hcost j)
         _ = _ := by simp

end ANTLocal.Ch20.SquarefreeKernels

namespace ANTLocal.Ch20.SquarefreeKernels

theorem peel_spec {F : Type*} [Field F] (G H Z : F[X])
    (eq : G = H * Z) (sq : Squarefree G) :
    Squarefree Z ∧ IsRelPrime H Z := by
  subst G
  constructor
  · intro d hd
    apply sq
    exact dvd_trans hd (dvd_mul_left Z H)
  · intro d hdH hdZ
    apply sq
    simpa only [pow_two] using mul_dvd_mul hdH hdZ

end ANTLocal.Ch20.SquarefreeKernels

namespace ANTLocal.Ch20.SquarefreeKernels

open Polynomial

variable {F : Type*} [Field F]

/-- The no-repeats branch satisfies the project's exact decomposition predicate. -/
theorem squarefree_noRepeats_decomposition (f : F[X])
    (hm : f.Monic) (hs : Squarefree f) (hd : 0 < f.natDegree) :
    ANTLocal.Ch20.squarefreeDecomposition f [(f, 1)] := by
  have hn : f ≠ 1 := by
    intro h
    simp [h] at hd
  simp [ANTLocal.Ch20.squarefreeDecomposition, hm, hn, hs]

/-- Over a finite field, squarefreeness supplies the Bézout certificate for
the gcd-one test, and positive degree rules out a zero derivative. -/
theorem squarefree_noRepeats_branch [Fintype F] (f : F[X])
    (hm : f.Monic) (hs : Squarefree f) (hd : 0 < f.natDegree) :
    derivative f ≠ 0 ∧ IsCoprime f (derivative f) ∧
      ANTLocal.Ch20.squarefreeDecomposition f [(f, 1)] := by
  have hc : IsCoprime f (derivative f) := by
    have hsep : f.Separable := by
      first
      | rwa [Polynomial.separable_iff_squarefree]
      | rwa [PerfectField.separable_iff_squarefree]
      | exact hs.separable
    first
    | exact hsep
    | exact hsep.isCoprime
  refine ⟨?_, hc, squarefree_noRepeats_decomposition f hm hs hd⟩
  intro hz
  obtain ⟨a, b, hab⟩ := hc
  have hdiv : f ∣ (1 : F[X]) := by
    refine ⟨a, ?_⟩
    simpa [hz, mul_comm] using hab.symm
  have hle : f.natDegree ≤ 0 := by
    simpa only [Polynomial.natDegree_one] using
      (Polynomial.natDegree_le_of_dvd
        hdiv (one_ne_zero : (1 : F[X]) ≠ 0))
  exact (not_lt_of_ge hle) hd

/-- The actual singleton output layout, together with its algebraic correctness.
This asserts no execution or complexity bound for the full algorithm. -/
theorem squarefree_noRepeats_encoded (f : F[X])
    (hm : f.Monic) (hs : Squarefree f) (hd : 0 < f.natDegree) :
    ANTLocal.Ch20.factorizationOutput
        (⟨[f.natDegree + 1, 1], ANTLocal.Computation.polynomialCoefficients f⟩ : ANTLocal.Computation.FieldRAM.Output F)
        [(f, 1)] ∧
      ANTLocal.Ch20.squarefreeDecomposition f [(f, 1)] := by
  refine ⟨?_, squarefree_noRepeats_decomposition f hm hs hd⟩
  simp [ANTLocal.Ch20.factorizationOutput]

end ANTLocal.Ch20.SquarefreeKernels

@[expose] public section
namespace ANTLocal.Ch20.SquarefreeKernels

open ANTLocal.Computation.FieldRAM

variable {F : Type*} [Field F]

/-- Input for the derivative kernel: the natural parameter is `n`, and the
field input consists of cells `0,...,n`. The parameter is a padding bound,
not an assertion that the represented polynomial has degree exactly `n`. -/
noncomputable def derivativeCoefficientInput (raw : ℕ → F) (n : ℕ) : Input F :=
  ⟨[n], List.ofFn (fun j : Fin (n + 1) ↦ raw j.val)⟩

/-- The `n` derivative coefficients, without degree normalization. In
particular, this list is empty when `n = 0`. -/
noncomputable def derivativeCoefficientOutput (raw : ℕ → F) (n : ℕ) : Output F :=
  ⟨[], List.ofFn
    (fun j : Fin n ↦ ((j.val + 1 : ℕ) : F) * raw (j.val + 1))⟩

/-- One finite program for all input lengths.

Natural registers `2/3` hold the destination/source indices, `4` holds the
loop bound, and `5` holds the natural increment. Registers `6/7` address
the factor and constant-one cells, at `n+1` and `n+2`.

The loop runs left-to-right in place. Its two charged instructions multiply
the next coefficient by the current factor and increment that factor using
`fieldAdd`; it performs no natural-to-field conversion instruction. -/
def derivativeCoefficientProgram : Program :=
  [.natConst 5 1,
   .natAdd 6 0 5,
   .natAdd 7 6 5,
   .natConst 2 0,
   .natConst 3 1,
   .fieldConst 6 1,
   .fieldConst 7 1,
   .natAdd 1 0 2,
   .natAdd 4 0 2,
   .natConst 0 0,
   .branchNatLt 2 4 11 16,
   .fieldMul 2 6 3,
   .fieldAdd 6 6 7,
   .natAdd 2 2 5,
   .natAdd 3 3 5,
   .jump 10,
   .halt]

private noncomputable abbrev derivCoeffSteps (s : State F) (k : ℕ) :=
  (step derivativeCoefficientProgram)^[k] s

private structure DerivCoeffReady
    (s : State F) (n i : ℕ) (raw : ℕ → F) : Prop where
  pc : s.pc = 10
  status : s.status = .running
  zero : s.naturals 0 = 0
  outputLength : s.naturals 1 = n
  index : s.naturals 2 = i
  source : s.naturals 3 = i + 1
  bound : s.naturals 4 = n
  increment : s.naturals 5 = 1
  factorAddress : s.naturals 6 = n + 1
  oneAddress : s.naturals 7 = n + 2
  consumed : ∀ j < i,
    s.fields j = ((j + 1 : ℕ) : F) * raw (j + 1)
  remaining : ∀ j, i ≤ j → j < n + 1 → s.fields j = raw j
  factor : s.fields (n + 1) = ((i + 1 : ℕ) : F)
  one : s.fields (n + 2) = 1
  ops : s.fieldOps = 2 * i
  space : s.fieldSpace = n + 3

set_option maxRecDepth 4096 in
private theorem derivCoeff_loop
    (raw : ℕ → F) (n k : ℕ) (s : State F) (i : ℕ)
    (hk : i + k = n) (h : DerivCoeffReady s n i raw) :
    let z := derivCoeffSteps s (6 * k + 2)
    z.status = .done ∧
      z.naturals 0 = 0 ∧ z.naturals 1 = n ∧
      z.fieldOps = 2 * n ∧ z.fieldSpace = n + 3 ∧
      ∀ j < n, z.fields j = ((j + 1 : ℕ) : F) * raw (j + 1) := by
  classical
  induction k generalizing i s with
  | zero =>
      have heq : i = n := by omega
      obtain ⟨pc, st, z0, z1, idx, src, bnd, inc, fa, oa,
        old, rest, factor, one, ops, space⟩ := h
      have post :
          (derivCoeffSteps s 2).status = .done ∧
          (derivCoeffSteps s 2).naturals 0 = 0 ∧
          (derivCoeffSteps s 2).naturals 1 = n ∧
          (derivCoeffSteps s 2).fieldOps = 2 * n ∧
          (derivCoeffSteps s 2).fieldSpace = n + 3 ∧
          (derivCoeffSteps s 2).fields = s.fields := by
        simp [derivCoeffSteps, Function.iterate_succ_apply,
          derivativeCoefficientProgram, step, pc, st, z0, z1, idx, bnd,
          ops, space, heq, max_eq_left (show n ≤ n + 3 by omega)]
      obtain ⟨a, b, c, d, e, ff⟩ := post
      refine ⟨a, b, c, d, e, ?_⟩
      intro j hj
      rw [ff]
      exact old j (by omega)
  | succ k ih =>
      obtain ⟨pc, st, z0, z1, idx, src, bnd, inc, fa, oa,
        old, rest, factor, one, ops, space⟩ := h
      have hi : i < n := by omega
      have sourceValue : s.fields (i + 1) = raw (i + 1) :=
        rest (i + 1) (by omega) (by omega)
      have hfi : n + 1 ≠ i := by omega
      have hoi : n + 2 ≠ i := by omega
      have mi : max (n + 3) (i + 1) = n + 3 := by omega
      have ms : max (n + 3) (i + 2) = n + 3 := by omega
      have mf : max (n + 3) (n + 2) = n + 3 := by omega
      let t := derivCoeffSteps s 3
      have tv :
          t.pc = 13 ∧ t.status = .running ∧
          t.naturals = s.naturals ∧
          t.fields =
            Function.update
              (Function.update s.fields i
                (((i + 1 : ℕ) : F) * raw (i + 1)))
              (n + 1) (((i + 1 : ℕ) : F) + 1) ∧
          t.fieldSpace = n + 3 ∧ t.fieldOps = 2 * i + 2 := by
        simp [t, derivCoeffSteps, Function.iterate_succ_apply,
          derivativeCoefficientProgram, step, nextField, touch,
          pc, st, idx, src, bnd, fa, oa, factor, one, ops, space,
          hi, sourceValue, hfi, hoi, Nat.add_assoc, mi, ms, mf]
      obtain ⟨tp, ts, tn, tf, tw, to'⟩ := tv
      let u := derivCoeffSteps t 3
      have uv :
          u.pc = 10 ∧ u.status = .running ∧
          u.naturals =
            Function.update
              (Function.update t.naturals 2 (i + 1)) 3 (i + 2) ∧
          u.fields = t.fields ∧
          u.fieldSpace = n + 3 ∧ u.fieldOps = 2 * i + 2 := by
        simp [u, derivCoeffSteps, Function.iterate_succ_apply,
          derivativeCoefficientProgram, step, nextNat,
          tp, ts, tn, idx, src, inc, tw, to', Nat.add_assoc]
      obtain ⟨up, us, un, uf, uw, uo⟩ := uv
      have ready : DerivCoeffReady u n (i + 1) raw := by
        refine ⟨up, us,
          by simp [un, tn, z0],
          by simp [un, tn, z1],
          by simp [un],
          by simp [un, Nat.add_assoc],
          by simp [un, tn, bnd],
          by simp [un, tn, inc],
          by simp [un, tn, fa],
          by simp [un, tn, oa],
          ?_, ?_, ?_, ?_,
          by simpa [Nat.mul_add] using uo,
          uw⟩
        · intro j hj
          have hjf : j ≠ n + 1 := by omega
          by_cases hji : j = i
          · simp [uf, tf, hji, show i ≠ n + 1 by omega]
          · simp [uf, tf, hjf, hji, old j (by omega)]
        · intro j hj hjn
          have hjf : j ≠ n + 1 := by omega
          have hji : j ≠ i := by omega
          simp [uf, tf, hjf, hji, rest j (by omega) hjn]
        · norm_num [uf, tf, Nat.cast_add, add_assoc]
        · simp [uf, tf, one,
            show n + 2 ≠ n + 1 by omega,
            show n + 2 ≠ i by omega]
      have post := ih u (i + 1) (by omega) ready
      rw [show 6 * (k + 1) + 2 = ((6 * k + 2) + 3) + 3 by omega]
      unfold derivCoeffSteps at post ⊢
      rw [Function.iterate_add_apply, Function.iterate_add_apply]
      exact post

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem derivCoeff_boot (raw : ℕ → F) (n : ℕ) :
    DerivCoeffReady
      (derivCoeffSteps (initial (derivativeCoefficientInput raw n)) 10)
      n 0 raw := by
  classical
  let I : Input F := derivativeCoefficientInput raw n
  let s := derivCoeffSteps (initial I) 10
  have mx1 : max (n + 1) (n + 2) = n + 2 := by omega
  have mx2 : max (n + 2) (n + 3) = n + 3 := by omega
  have boot :
      s.pc = 10 ∧ s.status = .running ∧
      s.naturals 0 = 0 ∧ s.naturals 1 = n ∧
      s.naturals 2 = 0 ∧ s.naturals 3 = 1 ∧
      s.naturals 4 = n ∧ s.naturals 5 = 1 ∧
      s.naturals 6 = n + 1 ∧ s.naturals 7 = n + 2 ∧
      s.fields =
        Function.update
          (Function.update (initial I).fields (n + 1) 1) (n + 2) 1 ∧
      s.fieldOps = 0 ∧ s.fieldSpace = n + 3 := by
    simp [s, derivCoeffSteps, Function.iterate_succ_apply,
      derivativeCoefficientProgram, step, nextNat, nextField, touch,
      initial, I, derivativeCoefficientInput, Nat.add_assoc, mx1, mx2]
  obtain ⟨bp, bst, b0, b1, b2, b3, b4, b5, b6, b7, bf, bop, bw⟩ := boot
  change DerivCoeffReady s n 0 raw
  refine ⟨bp, bst, b0, b1, b2, b3, b4, b5, b6, b7,
    ?_, ?_, ?_, ?_, by simpa using bop, bw⟩
  · intro j hj
    omega
  · intro j hj hjn
    have hj1 : j ≠ n + 1 := by omega
    have hj2 : j ≠ n + 2 := by omega
    rw [bf, Function.update_of_ne hj2, Function.update_of_ne hj1]
    change ((List.ofFn fun i : Fin (n+1) => raw i.val)[j]?).getD 0 = raw j
    rw [List.getElem?_ofFn]
    simp [hjn]
  · simp [bf, show n + 1 ≠ n + 2 by omega]
  · simp [bf]

/-- The derivative coefficient program has an actual terminating FieldRAM
execution. On `n+1` input cells it takes exactly `6*n+12` steps, charges
exactly `2*n` field operations, and uses exactly `n+3` field cells.

The coefficients are computed in place; the two additional field cells
hold the incremented factor and the constant one. -/
theorem derivativeCoefficientProgram_executes (raw : ℕ → F) (n : ℕ) :
    Executes derivativeCoefficientProgram
      (derivativeCoefficientInput raw n)
      (derivativeCoefficientOutput raw n)
      (6 * n + 12) (2 * n) (n + 3) := by
  classical
  let I : Input F := derivativeCoefficientInput raw n
  let s := derivCoeffSteps (initial I) 10
  let z := derivCoeffSteps s (6 * n + 2)
  have ready : DerivCoeffReady s n 0 raw := derivCoeff_boot raw n
  have post :
      z.status = .done ∧
      z.naturals 0 = 0 ∧ z.naturals 1 = n ∧
      z.fieldOps = 2 * n ∧ z.fieldSpace = n + 3 ∧
      ∀ j < n, z.fields j = ((j + 1 : ℕ) : F) * raw (j + 1) :=
    derivCoeff_loop raw n n s 0 (by omega) ready
  obtain ⟨st, z0, z1, ops, space, coeff⟩ := post
  have hout : readOutput z = derivativeCoefficientOutput raw n := by
    have hfun :
        (fun j : Fin n ↦ z.fields j.val) =
        (fun j : Fin n ↦ ((j.val + 1 : ℕ) : F) * raw (j.val + 1)) := by
      funext j
      exact coeff j.val j.isLt
    simp [readOutput, derivativeCoefficientOutput, z0, z1, hfun]
  have run_eq (m : ℕ) :
      run derivativeCoefficientProgram I m =
        derivCoeffSteps (initial I) m := by
    induction m with
    | zero => rfl
    | succ m hm =>
        rw [run, hm]
        exact (Function.iterate_succ_apply' ..).symm
  have finish : run derivativeCoefficientProgram I (6 * n + 12) = z := by
    rw [run_eq, show 6 * n + 12 = (6 * n + 2) + 10 by omega]
    exact Function.iterate_add_apply ..
  change Executes derivativeCoefficientProgram I
    (derivativeCoefficientOutput raw n) (6 * n + 12) (2 * n) (n + 3)
  unfold Executes
  rw [finish]
  exact ⟨st, hout, ops, space⟩

/-- The actual derivative execution has linear charge and uses only two
auxiliary field cells beyond the supplied dense input. -/
theorem derivativeCoefficientProgram_workspace (raw : ℕ → F) (n : ℕ) :
    ComputesWithWorkspace derivativeCoefficientProgram
      (derivativeCoefficientInput raw n)
      (derivativeCoefficientOutput raw n)
      (2 * n) 2 := by
  unfold ComputesWithWorkspace ComputesWithin
  refine ⟨6 * n + 12, 2 * n, n + 3,
    derivativeCoefficientProgram_executes raw n, le_rfl, ?_⟩
  simp [derivativeCoefficientInput, Nat.add_assoc]

/-- For any degree bound `n`, including a strict padding bound, the machine
returns the complete derivative coefficient sequence:
coefficient `i` is `(i+1) * f.coeff (i+1)`.

The list is interpreted with zero beyond its supplied length. Thus this
specification covers every index, not merely the indices stored explicitly,
and does not identify the padding length with the polynomial's degree. -/
theorem polynomial_derivative_coefficients_executes
    (f : Polynomial F) (n : ℕ) (hn : f.natDegree ≤ n) :
    Executes derivativeCoefficientProgram
      (derivativeCoefficientInput (fun j ↦ f.coeff j) n)
      (derivativeCoefficientOutput (fun j ↦ f.coeff j) n)
      (6 * n + 12) (2 * n) (n + 3) ∧
    ∀ i : ℕ,
      (((derivativeCoefficientOutput (fun j ↦ f.coeff j) n).fields)[i]?).getD 0 =
        ((i + 1 : ℕ) : F) * f.coeff (i + 1) := by
  refine ⟨derivativeCoefficientProgram_executes (fun j ↦ f.coeff j) n, ?_⟩
  intro i
  by_cases hi : i < n
  · simp [derivativeCoefficientOutput, List.getElem?_ofFn, hi]
  · have hz : f.coeff (i + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp [derivativeCoefficientOutput, List.getElem?_ofFn, hi, hz]

end ANTLocal.Ch20.SquarefreeKernels
end

@[expose] public section
namespace ANTLocal.Ch20.SquarefreeKernels

open Polynomial

section

attribute [local instance] Classical.propDecidable

private theorem sfd_pow_dvd_mul_iff
    {R : Type*} [CommRing R] [IsDomain R]
    {p b : R} (hp : Prime p) (hb : ¬ p ∣ b)
    (a : R) (n : ℕ) :
    p ^ n ∣ a * b ↔ p ^ n ∣ a := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
      constructor
      · intro hab
        have hpab : p ∣ a * b := by
          apply dvd_trans (show p ∣ p ^ (n + 1) from ?_) hab
          exact ⟨p ^ n, by rw [pow_succ]; exact mul_comm _ _⟩
        have hpa : p ∣ a :=
          (hp.dvd_or_dvd hpab).resolve_right hb
        obtain ⟨a', rfl⟩ := hpa
        obtain ⟨c, hc⟩ := hab
        have hsmall : p ^ n ∣ a' * b := by
          refine ⟨c, ?_⟩
          apply mul_left_cancel₀ hp.ne_zero
          calc
            p * (a' * b) = (p * a') * b := (mul_assoc _ _ _).symm
            _ = p ^ (n + 1) * c := hc
            _ = p * (p ^ n * c) := by
              rw [pow_succ]
              ac_rfl
        obtain ⟨d, hd⟩ := (ih a').mp hsmall
        refine ⟨d, ?_⟩
        rw [hd, pow_succ]
        ac_rfl
      · rintro ⟨c, hc⟩
        refine ⟨c * b, ?_⟩
        rw [hc, mul_assoc]

private theorem sfd_pow_succ_dvd_mul_self_iff
    {R : Type*} [CommRing R] [IsDomain R]
    {p a : R} (hp : p ≠ 0) (n : ℕ) :
    p ^ (n + 1) ∣ p * a ↔ p ^ n ∣ a := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b, ?_⟩
    apply mul_left_cancel₀ hp
    calc
      p * a = p ^ (n + 1) * b := hb
      _ = p * (p ^ n * b) := by
        rw [pow_succ]
        ac_rfl
  · rintro ⟨b, hb⟩
    refine ⟨b, ?_⟩
    rw [hb, pow_succ]
    ac_rfl

variable {F : Type*} [Field F]

private theorem sfd_exact_quotient
    (a b : F[X]) (hab : b ∣ a) :
    a = b * (a / b) := by
  symm
  first
  | exact EuclideanDomain.mul_div_cancel' hab
  | simpa only [mul_comm] using (EuclideanDomain.div_mul_cancel hab)
  | simpa only [EuclideanDomain.mod_eq_zero.mpr hab, zero_add] using
      (EuclideanDomain.mod_add_div a b)

/-- Dividing by a squarefree divisor removes exactly one occurrence of each
irreducible dividing that divisor. For every other irreducible, all prime-power
divisibility tests are unchanged. No normalization of the irreducible is needed. -/
theorem squarefree_peel_prime_power_iff
    {f g t : F[X]} (hft : f = g * t) (hg : Squarefree g)
    {q : F[X]} (hq : Irreducible q) (n : ℕ) :
    (q ^ n ∣ t ↔
      if q ∣ g then q ^ (n + 1) ∣ f else q ^ n ∣ f) := by
  classical
  by_cases hqg : q ∣ g
  · rw [if_pos hqg]
    obtain ⟨c, hc⟩ := hqg
    have hqc : ¬ q ∣ c := by
      rintro ⟨d, hd⟩
      apply hq.not_isUnit
      apply hg q
      have hq2 : q ^ 2 ∣ g := by
        refine ⟨d, ?_⟩
        rw [hc, hd, pow_two]
        ac_rfl
      simpa only [pow_two] using hq2
    have hfac : f = (q * t) * c := by
      rw [hft, hc]
      ac_rfl
    rw [hfac,
      sfd_pow_dvd_mul_iff hq.prime hqc (q * t) (n + 1),
      sfd_pow_succ_dvd_mul_self_iff hq.ne_zero n]
  · rw [if_neg hqg, hft, mul_comm g t,
      sfd_pow_dvd_mul_iff hq.prime hqg t n]

/-- An exact multiplicity, expressed by consecutive prime-power divisibility
tests, decreases by one precisely when the irreducible divides the squarefree
divisor being peeled. Otherwise it is unchanged. -/
theorem squarefree_peel_exact_multiplicity
    {f g t : F[X]} (hft : f = g * t) (hg : Squarefree g)
    {q : F[X]} (hq : Irreducible q) (e : ℕ)
    (he : q ^ e ∣ f) (hnext : ¬ q ^ (e + 1) ∣ f) :
    let e' := if q ∣ g then e - 1 else e
    q ^ e' ∣ t ∧ ¬ q ^ (e' + 1) ∣ t := by
  classical
  dsimp only
  by_cases hqg : q ∣ g
  · simp only [if_pos hqg]
    cases e with
    | zero =>
        exfalso
        apply hnext
        have hqf : q ∣ f := dvd_trans hqg ⟨t, hft⟩
        simpa only [Nat.zero_add, pow_one] using hqf
    | succ n =>
        change q ^ n ∣ t ∧ ¬ q ^ (n + 1) ∣ t
        have hstep (k : ℕ) :
            q ^ k ∣ t ↔ q ^ (k + 1) ∣ f := by
          simpa only [if_pos hqg] using
            (squarefree_peel_prime_power_iff hft hg hq k)
        exact ⟨(hstep n).mpr he,
          fun hx => hnext ((hstep (n + 1)).mp hx)⟩
  · simp only [if_neg hqg]
    have hstep (k : ℕ) :
        q ^ k ∣ t ↔ q ^ k ∣ f := by
      simpa only [if_neg hqg] using
        (squarefree_peel_prime_power_iff hft hg hq k)
    exact ⟨(hstep e).mpr he,
      fun hx => hnext ((hstep (e + 1)).mp hx)⟩

/-- One complete SFD peeling step with a preexisting squarefree control divisor.

`control` specifies the irreducibles tracked by the current inner loop; it may
exclude irreducibles belonging to the characteristic-divisible part. The actual
updates are `t = f / g`, `h = gcd t g`, and `m = g / h`.

The conclusions give exact division, nonzero updated values, squarefreeness and
relative primality of the split control divisor, preservation of the control
invariant, the prime-power and exact-multiplicity update laws, and the precise
selection criteria for `h` and `m`. In particular, `m` selects exactly the
irreducibles of current multiplicity one from `g`. The nonzero-derivative
hypothesis is used only to ensure that the current residue is nonzero. -/
theorem nonzero_derivative_sfd_step
    (f g : F[X])
    (hd : derivative f ≠ 0)
    (hg : Squarefree g)
    (hgf : g ∣ f)
    (control : F[X] → Prop)
    (hcontrol : ∀ q : F[X], Irreducible q →
      (q ∣ g ↔ control q ∧ q ∣ f)) :
    let t := f / g
    let h := gcd t g
    let m := g / h
    f = g * t ∧
    g = h * m ∧
    t ≠ 0 ∧
    h ≠ 0 ∧
    m ≠ 0 ∧
    h ∣ t ∧
    Squarefree h ∧
    Squarefree m ∧
    IsRelPrime h m ∧
    (∀ q : F[X], Irreducible q →
      (q ∣ h ↔ control q ∧ q ∣ t)) ∧
    (∀ q : F[X], Irreducible q → ∀ n : ℕ,
      (q ^ n ∣ t ↔
        if q ∣ g then q ^ (n + 1) ∣ f else q ^ n ∣ f)) ∧
    (∀ q : F[X], Irreducible q → ∀ e : ℕ,
      q ^ e ∣ f → ¬ q ^ (e + 1) ∣ f →
      let e' := if q ∣ g then e - 1 else e
      q ^ e' ∣ t ∧ ¬ q ^ (e' + 1) ∣ t) ∧
    (∀ q : F[X], Irreducible q →
      (q ∣ h ↔ q ∣ g ∧ q ^ 2 ∣ f)) ∧
    (∀ q : F[X], Irreducible q →
      (q ∣ m ↔ q ∣ g ∧ q ∣ f ∧ ¬ q ^ 2 ∣ f)) := by
  classical
  let t : F[X] := f / g
  let h : F[X] := gcd t g
  let m : F[X] := g / h

  have hft : f = g * t := sfd_exact_quotient f g hgf
  have htd : h ∣ t := gcd_dvd_left t g
  have hgd : h ∣ g := gcd_dvd_right t g
  have hgm : g = h * m := sfd_exact_quotient g h hgd
  have htf : t ∣ f := ⟨g, hft.trans (mul_comm g t)⟩
  have hmg : m ∣ g := ⟨h, hgm.trans (mul_comm h m)⟩

  have hf0 : f ≠ 0 := by
    intro hz
    apply hd
    simp [hz]
  have hg0 : g ≠ 0 := by
    intro hz
    apply hf0
    rw [hft, hz, zero_mul]
  have ht0 : t ≠ 0 := by
    intro hz
    apply hf0
    rw [hft, hz, mul_zero]
  have hh0 : h ≠ 0 := by
    intro hz
    apply hg0
    rw [hgm, hz, zero_mul]
  have hm0 : m ≠ 0 := by
    intro hz
    apply hg0
    rw [hgm, hz, mul_zero]

  have hhs : Squarefree h := by
    intro d hdvd
    apply hg d
    exact dvd_trans hdvd hgd
  have hms : Squarefree m := by
    intro d hdvd
    apply hg d
    exact dvd_trans hdvd hmg
  have hcop : IsRelPrime h m := by
    intro d hdh hdm
    apply hg d
    rw [hgm]
    simpa only [pow_two] using mul_dvd_mul hdh hdm

  have hcontrol' (q : F[X]) (hq : Irreducible q) :
      q ∣ h ↔ control q ∧ q ∣ t := by
    constructor
    · intro hqh
      exact ⟨((hcontrol q hq).mp (dvd_trans hqh hgd)).1,
        dvd_trans hqh htd⟩
    · rintro ⟨hc, hqt⟩
      have hqf : q ∣ f := dvd_trans hqt htf
      have hqg : q ∣ g := (hcontrol q hq).mpr ⟨hc, hqf⟩
      exact dvd_gcd hqt hqg

  have hhselect (q : F[X]) (hq : Irreducible q) :
      q ∣ h ↔ q ∣ g ∧ q ^ 2 ∣ f := by
    have hshift (hqg : q ∣ g) :
        q ∣ t ↔ q ^ 2 ∣ f := by
      simpa only [if_pos hqg, pow_one] using
        (squarefree_peel_prime_power_iff hft hg hq 1)
    constructor
    · intro hqh
      have hqg : q ∣ g := dvd_trans hqh hgd
      exact ⟨hqg, (hshift hqg).mp (dvd_trans hqh htd)⟩
    · rintro ⟨hqg, hq2⟩
      exact dvd_gcd ((hshift hqg).mpr hq2) hqg

  have hmselect (q : F[X]) (hq : Irreducible q) :
      q ∣ m ↔ q ∣ g ∧ q ∣ f ∧ ¬ q ^ 2 ∣ f := by
    constructor
    · intro hqm
      have hqg : q ∣ g := dvd_trans hqm hmg
      refine ⟨hqg, dvd_trans hqg hgf, ?_⟩
      intro hq2
      have hqh : q ∣ h := (hhselect q hq).mpr ⟨hqg, hq2⟩
      exact hq.not_isUnit (hcop hqh hqm)
    · rintro ⟨hqg, _, hq2⟩
      have hnot : ¬ q ∣ h := by
        intro hqh
        exact hq2 ((hhselect q hq).mp hqh).2
      have hprod : q ∣ h * m := by
        rw [← hgm]
        exact hqg
      exact (hq.prime.dvd_or_dvd hprod).resolve_left hnot

  refine ⟨hft, hgm, ht0, hh0, hm0, htd, hhs, hms, hcop,
    hcontrol', ?_, ?_, hhselect, hmselect⟩
  · intro q hq n
    exact squarefree_peel_prime_power_iff hft hg hq n
  · intro q hq e he hnext
    exact squarefree_peel_exact_multiplicity hft hg hq e he hnext

end

end ANTLocal.Ch20.SquarefreeKernels
end

@[expose] public section
namespace ANTLocal.Ch20.SquarefreeKernels

open Polynomial ANTLocal.Computation.FieldRAM

/-- Fill a second dense bank with the derivative while retaining the first
bank for the GCD. Controls 61–66 are local. The caller supplies the
degree bound in register 60. -/
def packedDerivativeCode (entry resume : ℕ) : Program :=
  [.natConst 61 1, .natConst 62 1, .natAdd 63 60 61, .natAdd 66 60 61,
   .natAdd 64 63 66, .natAdd 65 64 61, .fieldConst 64 1, .fieldConst 65 1,
   .branchNatLt 62 66 (entry+9) (entry+14), .fieldMul 63 64 62,
   .fieldAdd 64 64 65, .natAdd 62 62 61, .natAdd 63 63 61, .jump (entry+8),
   .fieldConst 63 0, .jump resume]

theorem packedDerivativeCode_length (entry resume : ℕ) :
    (packedDerivativeCode entry resume).length = 16 := rfl

private noncomputable def advance {F : Type*} [Field F] (code : Program)
    (s : State F) (fuel : ℕ) : State F := (step code)^[fuel] s

private theorem advance_split {F : Type*} [Field F] (code : Program)
    (s : State F) (first rest : ℕ) :
    advance code s (first+rest) = advance code (advance code s first) rest := by
  rw [Nat.add_comm,advance,Function.iterate_add_apply]
  rfl

private structure PackedReady {F : Type*} [Field F] (s base : State F)
    (entry n i : ℕ) : Prop where
  pc : s.pc = entry+8
  running : s.status = .running
  regs : ∀ j, j < 61 ∨ 67 ≤ j → s.naturals j = base.naturals j
  nth : s.naturals 61 = 1
  src : s.naturals 62 = i+1
  dst : s.naturals 63 = n+1+i
  factorAddress : s.naturals 64 = 2*n+2
  oneAddress : s.naturals 65 = 2*n+3
  stop : s.naturals 66 = n+1
  kept : ∀ j, j ≤ n ∨ 2*n+4 ≤ j → s.fields j = base.fields j
  output : ∀ j < i, s.fields (n+1+j) = ((j+1 : ℕ) : F)*base.fields (j+1)
  factor : s.fields (2*n+2) = ((i+1 : ℕ) : F)
  one : s.fields (2*n+3) = 1
  charge : s.fieldOps = base.fieldOps+2*i
  room : s.fieldSpace = max base.fieldSpace (2*n+4)

private abbrev PackedFetch (code : Program) (entry resume : ℕ) :=
  ∀ k<16, code[entry+k]? = (packedDerivativeCode entry resume)[k]?

private theorem packed_init {F : Type*} [Field F] (code : Program)
    (base : State F) (e resume n : ℕ) (fetch : PackedFetch code e resume)
    (pc : base.pc=e) (live : base.status=.running) (degree : base.naturals 60=n) :
    PackedReady (advance code base 8) base e n 0 := by
  classical
  have f0 : code[e]?=some (.natConst 61 1) := by simpa [packedDerivativeCode] using fetch 0 (by decide)
  have f1 : code[e+1]?=some (.natConst 62 1) := fetch 1 (by decide)
  have f2 : code[e+2]?=some (.natAdd 63 60 61) := fetch 2 (by decide)
  have f3 : code[e+3]?=some (.natAdd 66 60 61) := fetch 3 (by decide)
  have f4 : code[e+4]?=some (.natAdd 64 63 66) := fetch 4 (by decide)
  have f5 : code[e+5]?=some (.natAdd 65 64 61) := fetch 5 (by decide)
  have f6 : code[e+6]?=some (.fieldConst 64 1) := fetch 6 (by decide)
  have f7 : code[e+7]?=some (.fieldConst 65 1) := fetch 7 (by decide)
  let z := advance code base 8
  have addr : n+1+(n+1)=2*n+2 := by omega
  have space : max (max base.fieldSpace (2*n+3)) (2*n+4) =
      max base.fieldSpace (2*n+4) := by rw [max_assoc, max_eq_right (show 2*n+3≤2*n+4 by omega)]
  have all :
      z.pc=e+8 ∧ z.status=.running ∧
      z.naturals = Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update base.naturals 61 1) 62 1) 63 (n+1)) 66 (n+1))
        64 (2*n+2)) 65 (2*n+3) ∧
      z.fields=Function.update (Function.update base.fields (2*n+2) 1) (2*n+3) 1 ∧
      z.fieldOps=base.fieldOps ∧ z.fieldSpace=max base.fieldSpace (2*n+4) := by
    simp [z,advance,Function.iterate_succ_apply,step,pc,live,
      f0,f1,f2,f3,f4,f5,f6,f7,nextNat,nextField,touch,degree,Nat.add_assoc,addr,space]
  obtain ⟨p,l,ns,fs,op,room⟩ := all
  change PackedReady z base e n 0
  refine ⟨p,l,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,room⟩
  · intro j hj
    rw [ns]
    repeat rw [Function.update_of_ne (by omega)]
  · simp [ns]
  · simp [ns]
  · simp [ns]
  · simp [ns]
  · simp [ns]
  · simp [ns]
  · intro j hj
    rw [fs,Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
  · omega
  · simp [fs,show 2*n+2 ≠ 2*n+3 by omega]
  · simp [fs]
  · simpa using op

private theorem packed_round {F : Type*} [Field F] (code : Program)
    (s base : State F) (e resume n i : ℕ) (fetch : PackedFetch code e resume)
    (h : PackedReady s base e n i) (hi : i<n) :
    PackedReady (advance code s 6) base e n (i+1) := by
  classical
  have f8 : code[e+8]?=some (.branchNatLt 62 66 (e+9) (e+14)) := fetch 8 (by decide)
  have f9 : code[e+9]?=some (.fieldMul 63 64 62) := fetch 9 (by decide)
  have f10 : code[e+10]?=some (.fieldAdd 64 64 65) := fetch 10 (by decide)
  have f11 : code[e+11]?=some (.natAdd 62 62 61) := fetch 11 (by decide)
  have f12 : code[e+12]?=some (.natAdd 63 63 61) := fetch 12 (by decide)
  have f13 : code[e+13]?=some (.jump (e+8)) := fetch 13 (by decide)
  have sSource : s.fields (i+1)=base.fields (i+1) := h.kept _ (Or.inl (by omega))
  have fin : 2*n+2 ≠ n+1+i := by omega
  have oin : 2*n+3 ≠ n+1+i := by omega
  have fNe : 2*n+2 ≠ n+(1+i) := by omega
  have oNe : 2*n+3 ≠ n+(1+i) := by omega
  have innerMax : max (2*n+4) (max (n+(1+(i+1))) (i+2)) = 2*n+4 := by
    apply max_eq_left
    exact max_le (by omega) (by omega)
  let t := advance code s 3
  have tEq :
      t.pc=e+11 ∧ t.status=.running ∧ t.naturals=s.naturals ∧
      t.fields=Function.update (Function.update s.fields (n+1+i)
        (((i+1 : ℕ) : F)*base.fields (i+1))) (2*n+2) (((i+1 : ℕ) : F)+1) ∧
      t.fieldSpace=max base.fieldSpace (2*n+4) ∧ t.fieldOps=base.fieldOps+2*i+2 := by
    simp [t,advance,Function.iterate_succ_apply,step,nextField,touch,f8,f9,f10,
      h.pc,h.running,h.src,h.dst,h.stop,h.factorAddress,h.oneAddress,h.factor,h.one,
      h.room,h.charge,sSource,fNe,oNe,hi,innerMax,Nat.add_assoc]
  obtain ⟨tp,tl,tn,tf,tm,tc⟩ := tEq
  let u := advance code t 3
  have uEq :
      u.pc=e+8 ∧ u.status=.running ∧
      u.naturals=Function.update (Function.update s.naturals 62 (i+1+1)) 63 (n+1+i+1) ∧
      u.fields=t.fields ∧ u.fieldSpace=t.fieldSpace ∧ u.fieldOps=t.fieldOps := by
    simp [u,advance,Function.iterate_succ_apply,step,nextNat,f11,f12,f13,tp,tl,tn,
      h.src,h.dst,h.nth,Nat.add_assoc]
  obtain ⟨up,ul,un,uf,um,uc⟩ := uEq
  rw [show (6:ℕ)=3+3 by decide,advance_split]
  change PackedReady u base e n (i+1)
  refine ⟨up,ul,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,um.trans tm⟩
  · intro j hj
    rw [un,Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
    exact h.regs j hj
  · simp [un,h.nth]
  · simp [un]
  · simp [un,Nat.add_assoc]
  · simp [un,h.factorAddress]
  · simp [un,h.oneAddress]
  · simp [un,h.stop]
  · intro j hj
    rw [uf,tf,Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
    exact h.kept j hj
  · intro j hj
    rw [uf,tf,Function.update_of_ne (by omega)]
    by_cases same : j=i
    · subst j
      exact Function.update_self _ _ _
    · rw [Function.update_of_ne (by omega)]
      exact h.output j (by omega)
  · rw [uf,tf,Function.update_self]
    push_cast
    ring
  · simp [uf,tf,oin,h.one,show 2*n+3≠2*n+2 by omega]
  · rw [uc,tc]
    omega

private theorem packed_loop {F : Type*} [Field F] (code : Program)
    (s base : State F) (e resume n i k : ℕ) (fetch : PackedFetch code e resume)
    (h : PackedReady s base e n i) (total : i+k=n) :
    PackedReady (advance code s (6*k)) base e n n := by
  induction k generalizing i s with
  | zero =>
    have eq : i=n := by omega
    subst i
    exact h
  | succ k ih =>
    rw [show 6*(k+1)=6+6*k by omega,advance_split]
    exact ih (advance code s 6) (i+1) (packed_round code s base e resume n i fetch h (by omega)) (by omega)

/-- In the caller's current execution, place the complete derivative next to
the untouched dense input. The second bank includes its zero top coefficient.
This real program ends at the caller-specified continuation, without halting
or replacing the live machine state. -/
theorem packedDerivative_correct {F : Type*} [Field F] (code : Program)
    (s : State F) (e resume n : ℕ)
    (fetch : ∀ j < 16, code[e+j]? = (packedDerivativeCode e resume)[j]?)
    (pc : s.pc=e) (live : s.status=.running) (degree : s.naturals 60=n)
    (f : F[X]) (size : f.natDegree≤n) (input : ∀ j≤n, s.fields j=f.coeff j) :
    let z := (step code)^[8+6*n+3] s
    z.pc=resume ∧ z.status=.running ∧ z.fieldOps=s.fieldOps+2*n ∧
      z.fieldSpace=max s.fieldSpace (2*n+4) ∧
      (∀ j, j<61 ∨ 67≤j → z.naturals j=s.naturals j) ∧
      (∀ j≤n, z.fields j=f.coeff j ∧ z.fields (n+1+j)=f.derivative.coeff j) ∧
      (∀ j, 2*n+4≤j → z.fields j=s.fields j) := by
  classical
  let t := advance code s (8+6*n)
  have ready : PackedReady t s e n n := by
    change PackedReady (advance code s (8+6*n)) s e n n
    rw [advance_split]
    exact packed_loop code _ s e resume n 0 n fetch
      (packed_init code s e resume n fetch pc live degree) (Nat.zero_add n)
  have f8 : code[e+8]?=some (.branchNatLt 62 66 (e+9) (e+14)) := fetch 8 (by decide)
  have f14 : code[e+14]?=some (.fieldConst 63 0) := fetch 14 (by decide)
  have f15 : code[e+15]?=some (.jump resume) := fetch 15 (by decide)
  let z := advance code t 3
  have loc : n+1+n=2*n+1 := by omega
  have space : max (max s.fieldSpace (2*n+4)) (2*n+1+1) = max s.fieldSpace (2*n+4) :=
    max_eq_left ((by omega : 2*n+1+1≤2*n+4).trans (le_max_right _ _))
  have result : z.pc=resume ∧ z.status=.running ∧ z.fieldOps=t.fieldOps ∧ z.fieldSpace=t.fieldSpace ∧
      z.naturals=t.naturals ∧ z.fields=Function.update t.fields (2*n+1) 0 := by
    simp [z,advance,Function.iterate_succ_apply,step,nextField,touch,f8,f14,f15,
      loc,ready.pc,ready.running,ready.src,ready.stop,ready.dst,ready.room,space,Nat.add_assoc]
  obtain ⟨zp,zl,zo,zm,zn,zf⟩ := result
  have timeline : (step code)^[8+6*n+3] s=z := advance_split code s (8+6*n) 3
  rw [timeline]
  refine ⟨zp,zl,zo.trans ready.charge,zm.trans ready.room,?_,?_,?_⟩
  · intro j hj
    rw [zn]
    exact ready.regs _ hj
  · intro j hj
    refine ⟨?_,?_⟩
    · rw [zf,Function.update_of_ne (by omega),ready.kept _ (Or.inl hj),input _ hj]
    · rw [coeff_derivative]
      by_cases equal : j=n
      · subst j
        rw [zf,loc,Function.update_self,coeff_eq_zero_of_natDegree_lt (by omega),zero_mul]
      · rw [zf,Function.update_of_ne (by omega),ready.output _ (by omega), input _ (by omega),mul_comm]
        simp only [Nat.cast_add,Nat.cast_one]
  · intro j hj
    rw [zf,Function.update_of_ne (by omega),ready.kept _ (Or.inr hj)]

end ANTLocal.Ch20.SquarefreeKernels
end


@[expose] public section
namespace ANTLocal.Ch20.SquarefreeKernels

open Polynomial ANTLocal.Computation.FieldRAM

/-- Compute the active width of the second packed bank. The zero derivative
goes to the caller's power-root branch, the other case enters the GCD. -/
def derivativeWidthCode (entry zero gcd : ℕ) : Program :=
  [.natConst 68 1, .natConst 69 0, .natAdd 0 60 68, .natAdd 1 60 69,
   .branchNatEq 1 69 zero (entry+5), .natAdd 70 60 1,
   .branchFieldZero 70 (entry+7) gcd, .natSub 1 1 68, .jump (entry+4)]

private theorem scan_loop {F : Type*} [Field F] (code : Program)
    (entry zero gcd n k w : ℕ) (s : State F)
    (fetch : ∀ j<9, code[entry+j]?=(derivativeWidthCode entry zero gcd)[j]?)
    (pc : s.pc=entry+4) (live : s.status=.running)
    (r0 : s.naturals 0=n+1) (r1 : s.naturals 1=k) (r60 : s.naturals 60=n)
    (r68 : s.naturals 68=1) (r69 : s.naturals 69=0)
    (wk : w≤k) (kn : k≤n) (room : 2*n+2≤s.fieldSpace)
    (above : ∀ j, w≤j → j<k → s.fields (n+1+j)=0)
    (nonzero : 0<w → s.fields (n+w)≠0) :
    let z := advance code s (5*(k-w)+(if w=0 then 1 else 3))
    z.pc=(if w=0 then zero else gcd) ∧ z.status=.running ∧
      z.naturals 0=n+1 ∧ z.naturals 1=w ∧ z.naturals 60=n ∧
      z.fields=s.fields ∧ z.fieldSpace=s.fieldSpace ∧
      z.fieldOps=s.fieldOps+(k-w)+(if w=0 then 0 else 1) := by
  classical
  have f4 : code[entry+4]?=some (.branchNatEq 1 69 zero (entry+5)) := fetch 4 (by decide)
  have f5 : code[entry+5]?=some (.natAdd 70 60 1) := fetch 5 (by decide)
  have f6 : code[entry+6]?=some (.branchFieldZero 70 (entry+7) gcd) := fetch 6 (by decide)
  have f7 : code[entry+7]?=some (.natSub 1 1 68) := fetch 7 (by decide)
  have f8 : code[entry+8]?=some (.jump (entry+4)) := fetch 8 (by decide)
  induction k generalizing s with
  | zero =>
    have eq : w=0 := by omega
    subst w
    simp [advance,step,pc,live,r0,r1,r60,r69,f4]
  | succ k ih =>
    have cut : max s.fieldSpace (n+(k+2)) = s.fieldSpace := max_eq_left (by omega)
    by_cases hit : w=k+1
    · subst w
      simp [advance,Function.iterate_succ_apply,step,nextNat,touch,pc,live,
        r0,r1,r60,r68,r69,f4,f5,f6,nonzero (by omega),cut,Nat.add_assoc]
    · have hw : w≤k := by omega
      have zc : s.fields (n+(k+1))=0 := by
        rw [show n+(k+1)=n+1+k by omega]
        exact above _ hw (Nat.lt_succ_self _)
      let t := advance code s 5
      have frames :
          t.pc=entry+4 ∧ t.status=.running ∧
            t.naturals 0=n+1 ∧ t.naturals 1=k ∧ t.naturals 60=n ∧ t.naturals 68=1 ∧
            t.naturals 69=0 ∧ t.fields=s.fields ∧ t.fieldSpace=s.fieldSpace ∧
            t.fieldOps=s.fieldOps+1 := by
        simp [t,advance,Function.iterate_succ_apply,step,nextNat,touch,pc,live,
          r0,r1,r60,r68,r69,f4,f5,f6,f7,f8,zc,cut,Nat.add_assoc]
      obtain ⟨tp,tl,t0,t1,t60,t68,t69,tf,ts,top⟩ := frames
      have hnz : 0<w → t.fields (n+w)≠0 := by simpa only [tf] using nonzero
      have higher (j : ℕ) (a : w≤j) (b : j<k) : t.fields (n+1+j)=0 := by
        rw [tf]
        exact above j a (by omega)
      have bounds := ih t tp tl t0 t1 t60 t68 t69 hw (by omega) (by rw [ts]; exact room) higher hnz
      have time : 5*(k+1-w)+(if w=0 then 1 else 3) =
          5+(5*(k-w)+(if w=0 then 1 else 3)) := by omega
      rw [time,advance_split]
      obtain ⟨zp,zlive,z0,z1,z60,zf,zs,zo⟩ := bounds
      refine ⟨zp,zlive,z0,z1,z60,zf.trans tf,zs.trans ts,?_⟩
      rw [zo,top]
      omega

set_option maxHeartbeats 900000 in
open scoped Classical in
/-- Normalize the derivative bank's length in the live machine and prepare
the two input-width registers for the Euclidean routine. No field cell changes. -/
theorem derivativeWidth_correct {F : Type*} [Field F] (code : Program)
    (s : State F) (entry zero gcd n : ℕ)
    (fetch : ∀ j<9, code[entry+j]?=(derivativeWidthCode entry zero gcd)[j]?)
    (pc : s.pc=entry) (live : s.status=.running) (degree : s.naturals 60=n)
    (room : 2*n+2≤s.fieldSpace) (g : F[X])
    (bank : ∀ j<n, s.fields (n+1+j)=g.coeff j)
    (below : g≠0 → g.natDegree<n) :
    let w := if g=0 then 0 else g.natDegree+1
    let z := (step code)^[4+(5*(n-w)+(if w=0 then 1 else 3))] s
    z.pc=(if g=0 then zero else gcd) ∧ z.status=.running ∧
      z.naturals 0=n+1 ∧ z.naturals 1=w ∧ z.naturals 60=n ∧
      z.fields=s.fields ∧ z.fieldSpace=s.fieldSpace ∧
      z.fieldOps=s.fieldOps+(n-w)+(if w=0 then 0 else 1) := by
  classical
  let w := if g=0 then 0 else g.natDegree+1
  have f0 : code[entry]?=some (.natConst 68 1) := by
    simpa [derivativeWidthCode] using fetch 0 (by decide)
  have f1 : code[entry+1]?=some (.natConst 69 0) := fetch 1 (by decide)
  have f2 : code[entry+2]?=some (.natAdd 0 60 68) := fetch 2 (by decide)
  have f3 : code[entry+3]?=some (.natAdd 1 60 69) := fetch 3 (by decide)
  let t := advance code s 4
  have frames :
      t.pc=entry+4 ∧ t.status=.running ∧
        t.naturals 0=n+1 ∧ t.naturals 1=n ∧ t.naturals 60=n ∧ t.naturals 68=1 ∧
        t.naturals 69=0 ∧ t.fields=s.fields ∧ t.fieldSpace=s.fieldSpace ∧
        t.fieldOps=s.fieldOps := by
    simp [t,advance,Function.iterate_succ_apply,step,nextNat,pc,live,f0,f1,f2,f3,degree,Nat.add_assoc]
  obtain ⟨tp,tl,t0,t1,t60,t68,t69,tf,ts,top⟩ := frames
  have wn : w≤n := by
    by_cases h : g=0
    · simp [w,h]
    · simpa [w,h] using below h
  have upper (j : ℕ) (a : w≤j) (b : j<n) : t.fields (n+1+j)=0 := by
    rw [tf,bank _ b]
    by_cases h : g=0
    · simp [h]
    · exact coeff_eq_zero_of_natDegree_lt (by simp only [w,h,if_false] at a;omega)
  have nonzero (pos : 0<w) : t.fields (n+w)≠0 := by
    have h : g≠0 := by intro h; simp [w,h] at pos
    rw [tf,show n+w=n+1+g.natDegree by simp [w,h];omega,bank _ (below h)]
    exact leadingCoeff_ne_zero.mpr h
  have iffZero : w=0 ↔ g=0 := by
    by_cases h : g=0 <;> simp [w,h]
  have timeline : (step code)^[4+(5*(n-w)+(if w=0 then 1 else 3))] s =
      advance code t (5*(n-w)+(if w=0 then 1 else 3)) :=
    advance_split code s 4 _
  dsimp only
  rw [timeline]
  have R := scan_loop code entry zero gcd n n w t fetch tp tl t0 t1 t60 t68 t69
    wn le_rfl (by rw [ts]; exact room) upper nonzero
  obtain ⟨rp,rl,r0,r1,r60,rf,rs,ro⟩ := R
  exact ⟨by simpa only [iffZero] using rp,rl,r0,r1,r60,rf.trans tf,rs.trans ts,by simpa only [top] using ro⟩

end ANTLocal.Ch20.SquarefreeKernels
end

@[expose] public section
namespace ANTLocal.Ch20.SquarefreeKernels

open Polynomial ANTLocal.Computation.FieldRAM

set_option maxHeartbeats 900000 in
open scoped Classical in
/-- Execute SFD's derivative preparation up to the actual case split. The
caller receives a dense GCD input and active width in the nonzero branch,
or the original polynomial unchanged for the characteristic-root branch. -/
theorem packedDerivative_thenWidth_correct {F : Type*} [Field F] (code : Program)
    (s : State F) (entry widthEntry zero gcd n : ℕ)
    (derivativeFetch : ∀ j<16, code[entry+j]?=(packedDerivativeCode entry widthEntry)[j]?)
    (widthFetch : ∀ j<9, code[widthEntry+j]?=(derivativeWidthCode widthEntry zero gcd)[j]?)
    (pc : s.pc=entry) (live : s.status=.running) (degree : s.naturals 60=n)
    (f : F[X]) (size : f.natDegree≤n) (input : ∀ j≤n, s.fields j=f.coeff j) :
    let w := if f.derivative=0 then 0 else f.derivative.natDegree+1
    let z := (step code)^[8+6*n+3+(4+ (5*(n-w)+(if w=0 then 1 else 3)))] s
    z.pc=(if f.derivative=0 then zero else gcd) ∧ z.status=.running ∧
      z.naturals 0=n+1 ∧ z.naturals 1=w ∧ z.naturals 60=n ∧
      z.fieldOps=s.fieldOps+2*n+(n-w)+(if w=0 then 0 else 1) ∧
      z.fieldSpace=max s.fieldSpace (2*n+4) ∧
      (∀ j≤n, z.fields j=f.coeff j ∧ z.fields (n+1+j)=f.derivative.coeff j) ∧
      (∀ j, 2*n+4≤j → z.fields j=s.fields j) := by
  classical
  let w := if f.derivative=0 then 0 else f.derivative.natDegree+1
  let t := advance code s (8+6*n+3)
  obtain ⟨tp,tl,tc,ts,tr,bank,high⟩ :=
    packedDerivative_correct code s entry widthEntry n derivativeFetch pc live degree f size input
  have td : t.naturals 60=n := (tr 60 (Or.inl (by decide))).trans degree
  have room : 2*n+2≤t.fieldSpace := by
    change 2*n+2≤t.fieldSpace
    exact (by omega : 2*n+2≤2*n+4).trans (by rw [show t.fieldSpace=max s.fieldSpace (2*n+4) from ts];exact le_max_right _ _)
  have below (nz : f.derivative≠0) : f.derivative.natDegree<n := by
    by_contra! bad
    have top : f.derivative.coeff f.derivative.natDegree = 0 := by
      rw [coeff_derivative,coeff_eq_zero_of_natDegree_lt (by omega),zero_mul]
    exact (leadingCoeff_ne_zero.mpr nz) top
  obtain ⟨zp,zl,z0,z1,zd,zf,zs,zo⟩ :=
    derivativeWidth_correct code t widthEntry zero gcd n widthFetch tp tl td room f.derivative
      (fun j hj => (bank j hj.le).2) below
  let finishFuel := 4+(5*(n-w)+(if w=0 then 1 else 3))
  have sameFields : (advance code t finishFuel).fields=t.fields := zf
  have timeline : (step code)^[8+6*n+3+finishFuel] s = advance code t finishFuel :=
    advance_split code s (8+6*n+3) finishFuel
  dsimp only
  rw [timeline]
  refine ⟨zp,zl,z0,z1,zd,?_,?_,?_,?_⟩
  · exact zo.trans (by rw [show t.fieldOps=s.fieldOps+2*n from tc])
  · exact zs.trans ts
  · intro j hj
    rw [sameFields]
    exact bank j hj
  · intro j hj
    rw [sameFields]
    exact high j hj

end ANTLocal.Ch20.SquarefreeKernels
end

@[expose] public section
namespace ANTLocal.Ch20.SquarefreeKernels

open Polynomial ANTLocal.Computation.FieldRAM ANTLocal.Ch17.DenseBezout
  ANTLocal.Ch17.LongRemainder ANTLocal.Ch17.InverseTerminal
  ANTLocal.Ch20.FrobeniusTestMachine ANTLocal.Ch20.DistinctDegree

set_option maxHeartbeats 1800000 in
-- Transport the packed bank and operation budget across both execution clocks.
open scoped Classical in
/-- On the nonzero derivative branch, continue the derivative prelude into
the embedded Euclidean loop on the same execution. The loop replaces the
first bank by the gcd and leaves the fields beyond the two banks untouched. -/
theorem packedDerivative_thenGcd_correct {F : Type*} [Field F] (code : Program)
    (input : Input F) (time entry widthEntry zeroEntry gcdEntry n : ℕ)
    (derivativeFetch : ∀ j < 16,
      code[entry + j]? = (packedDerivativeCode entry widthEntry)[j]?)
    (widthFetch : ∀ j < 9,
      code[widthEntry + j]? = (derivativeWidthCode widthEntry zeroEntry gcdEntry)[j]?)
    (gcdFetch : ∀ j < 48, code[gcdEntry + j]? =
      (denseGcdUnitProgram[j]?).map (comparisonRelocate gcdEntry (gcdEntry + 48)))
    (pc : (run code input time).pc = entry) (live : (run code input time).status = .running)
    (degree : (run code input time).naturals 60 = n)
    (f : F[X]) (size : f.natDegree ≤ n) (nonzero : f.derivative ≠ 0)
    (coeffs : ∀ j ≤ n, (run code input time).fields j = f.coeff j) :
    ∃ fuel : ℕ, ∃ flag : Bool,
      let s := run code input time
      let z := run code input (time + fuel)
      z.pc = gcdEntry + 48 ∧ z.status = .running ∧ z.naturals 2 = flag.toNat ∧
      (flag = true ↔ IsCoprime f f.derivative) ∧
      z.naturals 60 = n ∧ z.naturals 0 = width (packedGcd f f.derivative) ∧
      (∀ j ≤ n, z.fields j = (packedGcd f f.derivative).coeff j) ∧
      width (packedGcd f f.derivative) ≤ n + 1 ∧
      z.fieldOps ≤ s.fieldOps + 2 * n + (n - width f.derivative) + 1 +
        ((2 * (n + 1) + 4) * (2 * (n + 1)) + (n + 1) + 1) ∧
      z.fieldSpace ≤ max s.fieldSpace (2 * n + 4) ∧
      (∀ j, 2 * n + 4 ≤ j → z.fields j = s.fields j) := by
  classical
  let s := run code input time
  let w := f.derivative.natDegree + 1
  have wdef : width f.derivative = w := by simp [width, nonzero, w]
  have wpos : w ≠ 0 := by simp [w]
  have wle : w ≤ n := by
    by_contra! h
    have top : f.derivative.coeff f.derivative.natDegree = 0 := by
      rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    exact (leadingCoeff_ne_zero.mpr nonzero) top
  have leftFit : width f ≤ n + 1 := by
    by_cases hf : f = 0
    · simp [width, hf]
    · simpa [width, hf] using Nat.succ_le_succ size
  let prep := 8 + 6 * n + 3 + (4 + (5 * (n - w) + 3))
  let t := time + prep
  let a := run code input t
  have prepLink : a = (step code)^[prep] s := run_then_iterate_inverse code input time prep
  have prelude := packedDerivative_thenWidth_correct code s entry widthEntry zeroEntry gcdEntry n
    derivativeFetch widthFetch pc live degree f size coeffs
  dsimp only at prelude
  rw [if_neg nonzero] at prelude
  change let z := (step code)^[8 + 6 * n + 3 + (4 + (5 * (n - w) + (if w=0 then 1 else 3)))] s
    z.pc = (if f.derivative=0 then zeroEntry else gcdEntry) ∧ z.status = .running ∧
      z.naturals 0 = n + 1 ∧ z.naturals 1 = w ∧ z.naturals 60 = n ∧
      z.fieldOps = s.fieldOps + 2 * n + (n - w) + (if w=0 then 0 else 1) ∧
      z.fieldSpace = max s.fieldSpace (2 * n + 4) ∧
      (∀ j ≤ n, z.fields j = f.coeff j ∧ z.fields (n + 1 + j) = f.derivative.coeff j) ∧
      (∀ j, 2 * n + 4 ≤ j → z.fields j = s.fields j) at prelude
  simp only [if_neg nonzero, if_neg wpos] at prelude
  rw [← prepLink] at prelude
  obtain ⟨ap, al, a0, a1, adeg, aops, aspace, abanks, aframe⟩ := prelude
  obtain ⟨fuel, flag, zp, zl, zflag, ztest, zops, zspace, znats, zframe, z0, zbanks, zfit⟩ :=
    linkedGcdUnit_packed code input t gcdEntry (n + 1) f f.derivative nonzero leftFit
      (by omega) gcdFetch ap al a0 (a1.trans wdef.symm)
      (fun j hj => (abanks j (Nat.le_of_lt_succ hj)).1)
      (fun j hj => (abanks j (by omega)).2)
  refine ⟨prep + fuel, flag, ?_⟩
  dsimp only
  rw [← Nat.add_assoc time prep fuel]
  have threshold : 2 * (n + 1) + 2 = 2 * n + 4 := by omega
  refine ⟨zp, zl, zflag, ztest, (znats 60 (by decide)).trans adeg, z0,
    ?_, zfit, ?_, ?_, ?_⟩
  · intro j hj
    exact zbanks j (Nat.lt_succ_of_le hj)
  · exact zops.trans (by rw [show (run code input t).fieldOps = s.fieldOps + 2 * n + (n - w) + 1
        from aops, wdef])
  · exact zspace.trans (by rw [show (run code input t).fieldSpace = max s.fieldSpace (2 * n + 4)
        from aspace, threshold, max_eq_left (le_max_right _ _)])
  · intro j hj
    exact (zframe j (by omega)).trans (aframe j hj)

/-- The physical bank after scaling the derivative gcd, including the register
and field - cell frame needed by the subsequent squarefree quotient step. -/
structure NormalizedDerivativeGcd {F : Type*} [Field F] [DecidableEq F]
    (s z : State F) (entry n w : ℕ) (f : F[X]) : Prop where
  pc : z.pc = entry + 9
  running : z.status = .running
  width : z.naturals 0 = (gcd f f.derivative).natDegree + 1
  monic : (gcd f f.derivative).Monic
  coefficients : ∀ j ≤ n, z.fields j = (gcd f f.derivative).coeff j
  fields : ∀ j, w ≤ j → z.fields j = s.fields j
  naturals : NormalizeNaturalFrame s z
  ops : z.fieldOps = s.fieldOps + w
  space : z.fieldSpace = max s.fieldSpace w

set_option maxHeartbeats 1200000 in
-- Keep the Euclidean representation opaque while normalizing its leading coefficient.
/-- Scale the raw Euclidean result in the running program to obtain the monic
source gcd used by SFD, leaving the rest of the caller's fields intact. -/
theorem normalizeDerivativeGcd_from_run {F : Type*} [Field F] [DecidableEq F] (code : Program)
    (input : Input F) (time entry n w : ℕ) (f : F[X]) (nonzero : f.derivative ≠ 0)
    (fetch : ∀ j < 9, code[entry + j]? = (normalizePackedCode entry)[j]?)
    (pc : (run code input time).pc = entry) (live : (run code input time).status = .running)
    (reg : (run code input time).naturals 0 = w) (rawWidth : w = width (packedGcd f f.derivative))
    (fit : w ≤ n + 1)
    (rawBank : ∀ j ≤ n, (run code input time).fields j = (packedGcd f f.derivative).coeff j) :
    NormalizedDerivativeGcd (run code input time)
      (run code input (time + normalizePackedFuel w)) entry n w f := by
  let s := run code input time
  let p := packedGcd f f.derivative
  let h := gcd f f.derivative
  have algebra := packedFactor_normalizes (f + X) f.derivative nonzero
  dsimp only at algebra
  rw [add_sub_cancel_right] at algebra
  have np : p ≠ 0 := algebra.1
  have scalar : p * C p.leadingCoeff⁻¹ = h := algebra.2.trans (gcd_comm _ _)
  have wtop : w = p.natDegree + 1 := (show w = width p from rawWidth).trans (if_neg np)
  have top : p.natDegree ≤ n := by omega
  have degree : h.natDegree = p.natDegree :=
    (congrArg Polynomial.natDegree scalar).symm.trans (natDegree_mul_leadingCoeff_self_inv p)
  have pivot : s.fields (w - 1) = p.leadingCoeff := by
    rw [wtop, Nat.add_sub_cancel, rawBank _ top, coeff_natDegree]
  have result := normalizePacked_executes code input time entry w fetch pc live reg
    (by omega) (pivot ▸ leadingCoeff_ne_zero.mpr np)
  have monic : h.Monic := by
    rw [← scalar]
    exact monic_mul_leadingCoeff_inv np
  refine ⟨result.pc, result.running, result.width.trans (wtop.trans (congrArg (·+1) degree.symm)),
    monic, ?_, result.fields, result.naturals, result.ops, result.space⟩
  intro j hj
  have scaled : h.coeff j = p.coeff j * p.leadingCoeff⁻¹ := by rw [← scalar, coeff_mul_C]
  rcases lt_or_ge j w with low | high
  · exact (result.scaled j low).trans (by rw [pivot, rawBank j hj, scaled])
  · have pzero : p.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    calc
      _ = s.fields j := result.fields j high
      _ = 0 := (rawBank j hj).trans pzero
      _ = h.coeff j := by rw [scaled, pzero, zero_mul]

set_option maxHeartbeats 1600000 in
-- Relate the three execution clocks while preserving the operation bound.
open scoped Classical in
/-- The nonzero derivative branch executes the derivative, Euclidean algorithm,
and monic normalization in sequence on the original input. -/
theorem packedDerivative_thenMonicGcd_correct {F : Type*} [Field F] [DecidableEq F]
    (code : Program) (input : Input F) (time entry widthEntry zeroEntry gcdEntry n : ℕ)
    (derivativeFetch : ∀ j < 16,
      code[entry + j]? = (packedDerivativeCode entry widthEntry)[j]?)
    (widthFetch : ∀ j < 9,
      code[widthEntry + j]? = (derivativeWidthCode widthEntry zeroEntry gcdEntry)[j]?)
    (gcdFetch : ∀ j < 48, code[gcdEntry + j]? =
      (denseGcdUnitProgram[j]?).map (comparisonRelocate gcdEntry (gcdEntry + 48)))
    (normalizeFetch : ∀ j < 9,
      code[gcdEntry + 48 + j]? = (normalizePackedCode (gcdEntry + 48))[j]?)
    (pc : (run code input time).pc = entry) (live : (run code input time).status = .running)
    (degree : (run code input time).naturals 60 = n)
    (f : F[X]) (size : f.natDegree ≤ n) (nonzero : f.derivative ≠ 0)
    (coeffs : ∀ j ≤ n, (run code input time).fields j = f.coeff j) :
    ∃ fuel : ℕ, ∃ w : ℕ, ∃ flag : Bool,
      let s := run code input time
      let z := run code input (time + fuel)
      let r := run code input (time + fuel + normalizePackedFuel w)
      NormalizedDerivativeGcd z r (gcdEntry + 48) n w f ∧
      r.naturals 2 = flag.toNat ∧ (flag = true ↔ IsCoprime f f.derivative) ∧
      r.naturals 60 = n ∧
      r.fieldOps ≤ s.fieldOps + 2 * n + (n - width f.derivative) + 1+
        ((2 * (n + 1) + 4) * (2 * (n + 1)) + (n + 1) + 1) + (n + 1) ∧
      r.fieldSpace ≤ max s.fieldSpace (2 * n + 4) ∧
      (∀ j, 2 * n + 4 ≤ j → r.fields j = s.fields j) := by
  obtain ⟨fuel, flag, zp, zl, zflag, ztest, zdeg, z0, zbank, zfit, zops, zspace, zframe⟩ :=
    packedDerivative_thenGcd_correct code input time entry widthEntry zeroEntry gcdEntry n
      derivativeFetch widthFetch gcdFetch pc live degree f size nonzero coeffs
  let w := width (packedGcd f f.derivative)
  have scaled := normalizeDerivativeGcd_from_run code input (time + fuel) (gcdEntry + 48) n w
    f nonzero normalizeFetch zp zl z0 rfl zfit zbank
  refine ⟨fuel, w, flag, scaled, (scaled.naturals 2 (by decide) (by decide) (by decide)).trans zflag,
    ztest, (scaled.naturals 60 (by decide) (by decide) (by decide)).trans zdeg, ?_, ?_, ?_⟩
  · rw [scaled.ops]
    exact Nat.add_le_add zops zfit
  · rw [scaled.space]
    exact max_le zspace (zfit.trans ((by omega : n + 1 ≤ 2 * n + 4).trans (le_max_right _ _)))
  · intro j hj
    exact (scaled.fields j (zfit.trans (by omega))).trans (zframe j hj)

end ANTLocal.Ch20.SquarefreeKernels
end

@[expose] public section
namespace ANTLocal.Ch20.SquarefreeKernels

open Polynomial ANTLocal.Computation.FieldRAM ANTLocal.Ch17.DenseBezout
  ANTLocal.Ch20.FrobeniusTestMachine ANTLocal.Ch20.FrobeniusMachine.IPTOuter
  ANTLocal.Ch20.DistinctDegree

/-- The nonzero branch runs Euclid at offset 25 and scales its output at
offset 73. The zero derivative branch jumps to the supplied root entry. -/
def packedDerivativeGcdBody (entry rootEntry : ℕ) : Program :=
  packedDerivativeCode entry (entry + 16) ++
    derivativeWidthCode (entry + 16) rootEntry (entry + 25) ++
    compareGcdCode (entry + 25) ++ normalizePackedCode (entry + 73)

private theorem fetchAppendBlock (code left block right : Program) (offset j : ℕ)
    (codeEq : code = left ++ block ++ right) (leftLen : left.length = offset)
    (hj : j < block.length) : code[offset + j]? = block[j]? := by
  rw [codeEq, List.append_assoc, List.getElem?_append_right (by omega : left.length ≤ offset + j),
    leftLen, Nat.add_sub_cancel_left, List.getElem?_append_left hj]

set_option maxHeartbeats 1700000 in
-- Discharge the component fetch contracts at their actual offsets in the tape.
/-- Embed the derivative and monic gcd as consecutive instructions in a larger
program, preserving the frame from entry through the next instruction. -/
theorem packedDerivativeGcdBody_executes {F : Type*} [Field F] [DecidableEq F]
    (initial continuation : Program) (input : Input F) (time rootEntry n : ℕ) (f : F[X])
    (size : f.natDegree ≤ n) (nonzero : f.derivative ≠ 0) :
    let e := initial.length
    let code := initial ++ packedDerivativeGcdBody e rootEntry ++ continuation
    let s := run code input time
    s.pc = e → s.status = .running → s.naturals 60 = n →
    (∀ j ≤ n, s.fields j = f.coeff j) →
    ∃ fuel : ℕ, ∃ w : ℕ, ∃ flag : Bool,
      let z := run code input (time + fuel)
      let r := run code input (time + fuel + normalizePackedFuel w)
      NormalizedDerivativeGcd z r (e + 73) n w f ∧
      r.naturals 2 = flag.toNat ∧ (flag = true ↔ IsCoprime f f.derivative) ∧
      r.naturals 60 = n ∧
      r.fieldOps ≤ s.fieldOps + 2 * n + (n - width f.derivative) + 1 +
        ((2 * (n + 1) + 4) * (2 * (n + 1)) + (n + 1) + 1) + (n + 1) ∧
      r.fieldSpace ≤ max s.fieldSpace (2 * n + 4) ∧
      (∀ j, 2 * n + 4 ≤ j → r.fields j = s.fields j) := by
  intro e code s pc live degree coeffs
  let a := packedDerivativeCode e (e + 16)
  let b := derivativeWidthCode (e + 16) rootEntry (e + 25)
  let c := compareGcdCode (e + 25)
  let d := normalizePackedCode (e + 73)
  have la : a.length = 16 := packedDerivativeCode_length _ _
  have lb : b.length = 9 := rfl
  have lc : c.length = 48 := rfl
  have ld : d.length = 9 := rfl
  have same : code = initial ++ a ++ b ++ c ++ d ++ continuation := by
    dsimp [code, packedDerivativeGcdBody, a, b, c, d]
    simp only [List.append_assoc]
  have fetched := packedDerivative_thenMonicGcd_correct code input time e (e + 16)
    rootEntry (e + 25) n
  refine fetched ?_ ?_ ?_ ?_ pc live degree f size nonzero coeffs
  · intro j hj
    exact fetchAppendBlock code initial a (b ++ c ++ d ++ continuation) e j
      (by simpa only [List.append_assoc] using same) rfl (la.symm ▸ hj)
  · intro j hj
    exact fetchAppendBlock code (initial ++ a) b (c ++ d ++ continuation) (e + 16) j
      (by simpa only [List.append_assoc] using same) (by simp [e, la]) (lb.symm ▸ hj)
  · intro j hj
    have instruction := fetchAppendBlock code (initial ++ a ++ b) c (d ++ continuation) (e + 25) j
      (by simpa only [List.append_assoc] using same)
      (by simp only [List.length_append, la, lb, e]) (lc.symm ▸ hj)
    simpa only [c, compareGcdCode, List.getElem?_map, List.getElem?_take_of_lt hj,
      Nat.add_assoc, Nat.reduceAdd] using instruction
  · intro j hj
    have instruction := fetchAppendBlock code (initial ++ a ++ b ++ c) d continuation (e + 73) j
      (by simpa only [List.append_assoc] using same)
      (by simp only [List.length_append, la, lb, lc, e]) (ld.symm ▸ hj)
    simpa only [d, Nat.add_assoc, Nat.reduceAdd] using instruction

end ANTLocal.Ch20.SquarefreeKernels
end

@[expose] public section
open Polynomial ANTLocal.Computation.FieldRAM
namespace ANTLocal.Ch20.SquarefreeKernels

private noncomputable abbrev widthFrameAdvance {F : Type*} [Field F] (code : Program)
    (s : State F) (k : ℕ) := (step code)^[k] s

private theorem widthFrameAdvance_add {F : Type*} [Field F] (code : Program)
    (s : State F) (m n : ℕ) :
    widthFrameAdvance code s (m + n) =
      widthFrameAdvance code (widthFrameAdvance code s m) n := by
  rw [Nat.add_comm m n]
  exact Function.iterate_add_apply _ n m s

private theorem widthScan_withNatFrame {F : Type*} [Field F] (code : Program)
    (entry zero gcd n k w : ℕ) (s : State F)
    (fetch : ∀ j<9, code[entry+j]?=(derivativeWidthCode entry zero gcd)[j]?)
    (pc : s.pc=entry+4) (live : s.status=.running)
    (r0 : s.naturals 0=n+1) (r1 : s.naturals 1=k) (r60 : s.naturals 60=n)
    (r68 : s.naturals 68=1) (r69 : s.naturals 69=0)
    (wk : w≤k) (kn : k≤n) (room : 2*n+2≤s.fieldSpace)
    (above : ∀ j, w≤j → j<k → s.fields (n+1+j)=0)
    (nonzero : 0<w → s.fields (n+w)≠0) :
    let z := widthFrameAdvance code s (5*(k-w)+(if w=0 then 1 else 3))
    z.pc=(if w=0 then zero else gcd) ∧ z.status=.running ∧
      z.naturals 0=n+1 ∧ z.naturals 1=w ∧ z.naturals 60=n ∧
      z.fields=s.fields ∧ z.fieldSpace=s.fieldSpace ∧
      z.fieldOps=s.fieldOps+(k-w)+(if w=0 then 0 else 1) ∧
      (∀ j, j = 62 ∨ j = 63 ∨ 71 ≤ j → z.naturals j = s.naturals j) := by
  classical
  have f4 : code[entry+4]?=some (.branchNatEq 1 69 zero (entry+5)) := fetch 4 (by decide)
  have f5 : code[entry+5]?=some (.natAdd 70 60 1) := fetch 5 (by decide)
  have f6 : code[entry+6]?=some (.branchFieldZero 70 (entry+7) gcd) := fetch 6 (by decide)
  have f7 : code[entry+7]?=some (.natSub 1 1 68) := fetch 7 (by decide)
  have f8 : code[entry+8]?=some (.jump (entry+4)) := fetch 8 (by decide)
  induction k generalizing s with
  | zero =>
    have eq : w=0 := by omega
    subst w
    simp [widthFrameAdvance,step,pc,live,r0,r1,r60,r69,f4]
  | succ k ih =>
    have cut : max s.fieldSpace (n+(k+2)) = s.fieldSpace := max_eq_left (by omega)
    by_cases hit : w=k+1
    · subst w
      simp [widthFrameAdvance,Function.iterate_succ_apply,step,nextNat,touch,pc,live,
        r0,r1,r60,r68,r69,f4,f5,f6,nonzero (by omega),cut,Nat.add_assoc]
      intro j hj
      rw [Function.update_of_ne (by omega : j ≠ 70)]
    · have hw : w≤k := by omega
      have zc : s.fields (n+(k+1))=0 := by
        rw [show n+(k+1)=n+1+k by omega]
        exact above _ hw (Nat.lt_succ_self _)
      let t := widthFrameAdvance code s 5
      have frames :
          t.pc=entry+4 ∧ t.status=.running ∧
            t.naturals 0=n+1 ∧ t.naturals 1=k ∧ t.naturals 60=n ∧ t.naturals 68=1 ∧
            t.naturals 69=0 ∧ t.fields=s.fields ∧ t.fieldSpace=s.fieldSpace ∧
            t.fieldOps=s.fieldOps+1 ∧
            (∀ j, j = 62 ∨ j = 63 ∨ 71 ≤ j → t.naturals j = s.naturals j) := by
        simp [t,widthFrameAdvance,Function.iterate_succ_apply,step,nextNat,touch,pc,live,
          r0,r1,r60,r68,r69,f4,f5,f6,f7,f8,zc,cut,Nat.add_assoc]
        intro j hj
        rw [Function.update_of_ne (by omega : j ≠ 1), Function.update_of_ne (by omega : j ≠ 70)]
      obtain ⟨tp,tl,t0,t1,t60,t68,t69,tf,ts,top,tn⟩ := frames
      have hnz : 0<w → t.fields (n+w)≠0 := by simpa only [tf] using nonzero
      have higher (j : ℕ) (a : w≤j) (b : j<k) : t.fields (n+1+j)=0 := by
        rw [tf]
        exact above j a (by omega)
      have bounds := ih t tp tl t0 t1 t60 t68 t69 hw (by omega) (by rw [ts]; exact room) higher hnz
      have time : 5*(k+1-w)+(if w=0 then 1 else 3) =
          5+(5*(k-w)+(if w=0 then 1 else 3)) := by omega
      rw [time,widthFrameAdvance_add]
      obtain ⟨zp,zlive,z0,z1,z60,zf,zs,zo,zn⟩ := bounds
      refine ⟨zp,zlive,z0,z1,z60,zf.trans tf,zs.trans ts,?_,?_⟩
      · rw [zo,top]
        omega
      · intro j hj
        exact (zn j hj).trans (tn j hj)

set_option maxHeartbeats 900000 in
open scoped Classical in
/-- Normalize the derivative bank's length in the live machine and prepare
the two input-width registers for the Euclidean routine. No field cell changes. -/
theorem derivativeWidth_controls {F : Type*} [Field F] (code : Program)
    (s : State F) (entry zero gcd n : ℕ)
    (fetch : ∀ j<9, code[entry+j]?=(derivativeWidthCode entry zero gcd)[j]?)
    (pc : s.pc=entry) (live : s.status=.running) (degree : s.naturals 60=n)
    (room : 2*n+2≤s.fieldSpace) (g : F[X])
    (bank : ∀ j<n, s.fields (n+1+j)=g.coeff j)
    (below : g≠0 → g.natDegree<n) :
    let w := if g=0 then 0 else g.natDegree+1
    let z := (step code)^[4+(5*(n-w)+(if w=0 then 1 else 3))] s
    z.pc=(if g=0 then zero else gcd) ∧ z.status=.running ∧
      z.naturals 0=n+1 ∧ z.naturals 1=w ∧ z.naturals 60=n ∧
      z.fields=s.fields ∧ z.fieldSpace=s.fieldSpace ∧
      z.fieldOps=s.fieldOps+(n-w)+(if w=0 then 0 else 1) ∧
      (∀ j, j = 62 ∨ j = 63 ∨ 71 ≤ j → z.naturals j = s.naturals j) := by
  classical
  let w := if g=0 then 0 else g.natDegree+1
  have f0 : code[entry]?=some (.natConst 68 1) := by
    simpa [derivativeWidthCode] using fetch 0 (by decide)
  have f1 : code[entry+1]?=some (.natConst 69 0) := fetch 1 (by decide)
  have f2 : code[entry+2]?=some (.natAdd 0 60 68) := fetch 2 (by decide)
  have f3 : code[entry+3]?=some (.natAdd 1 60 69) := fetch 3 (by decide)
  let t := widthFrameAdvance code s 4
  have frames :
      t.pc=entry+4 ∧ t.status=.running ∧
        t.naturals 0=n+1 ∧ t.naturals 1=n ∧ t.naturals 60=n ∧ t.naturals 68=1 ∧
        t.naturals 69=0 ∧ t.fields=s.fields ∧ t.fieldSpace=s.fieldSpace ∧
        t.fieldOps=s.fieldOps ∧
        (∀ j, j = 62 ∨ j = 63 ∨ 71 ≤ j → t.naturals j = s.naturals j) := by
    simp [t,widthFrameAdvance,Function.iterate_succ_apply,step,nextNat,pc,live,f0,f1,f2,f3,degree,Nat.add_assoc]
    intro j hj
    rw [Function.update_of_ne (by omega : j ≠ 1), Function.update_of_ne (by omega : j ≠ 0),
      Function.update_of_ne (by omega : j ≠ 69), Function.update_of_ne (by omega : j ≠ 68)]
  obtain ⟨tp,tl,t0,t1,t60,t68,t69,tf,ts,top,tn⟩ := frames
  have wn : w≤n := by
    by_cases h : g=0
    · simp [w,h]
    · simpa [w,h] using below h
  have upper (j : ℕ) (a : w≤j) (b : j<n) : t.fields (n+1+j)=0 := by
    rw [tf,bank _ b]
    by_cases h : g=0
    · simp [h]
    · exact coeff_eq_zero_of_natDegree_lt (by simp only [w,h,if_false] at a;omega)
  have nonzero (pos : 0<w) : t.fields (n+w)≠0 := by
    have h : g≠0 := by intro h; simp [w,h] at pos
    rw [tf,show n+w=n+1+g.natDegree by simp [w,h];omega,bank _ (below h)]
    exact leadingCoeff_ne_zero.mpr h
  have iffZero : w=0 ↔ g=0 := by
    by_cases h : g=0 <;> simp [w,h]
  have timeline : (step code)^[4+(5*(n-w)+(if w=0 then 1 else 3))] s =
      widthFrameAdvance code t (5*(n-w)+(if w=0 then 1 else 3)) :=
    widthFrameAdvance_add code s 4 _
  dsimp only
  rw [timeline]
  have R := widthScan_withNatFrame code entry zero gcd n n w t fetch tp tl t0 t1 t60 t68 t69
    wn le_rfl (by rw [ts]; exact room) upper nonzero
  obtain ⟨rp,rl,r0,r1,r60,rf,rs,ro,rn⟩ := R
  exact ⟨by simpa only [iffZero] using rp,rl,r0,r1,r60,rf.trans tf,rs.trans ts,by simpa only [top] using ro,
    fun j hj => (rn j hj).trans (tn j hj)⟩

end ANTLocal.Ch20.SquarefreeKernels
end

@[expose] public section
namespace ANTLocal.Ch20.SquarefreeKernels
open Polynomial ANTLocal.Computation.FieldRAM

private theorem derivJoin_run_add {F : Type*} [Field F] (code : Program) (input : Input F)
    (time fuel : ℕ) :
    run code input (time + fuel) = (step code)^[fuel] (run code input time) := by
  induction fuel with
  | zero => rfl
  | succ k ih =>
    rw [show time + (k + 1) = (time + k) + 1 by omega, run, ih]
    exact (Function.iterate_succ_apply' ..).symm

/-- The actual derivative and width blocks lead from the outer-stage input to
the zero-derivative continuation on the same tape. Registers r71 and above and
the high output bank retain their original contents. -/
theorem packedDerivative_toRoot_correct {F : Type*} [Field F]
    (code : Program) (input : Input F) (time entry widthEntry root gcd n : ℕ)
    (f : F[X]) (size : f.natDegree ≤ n) (hz : f.derivative = 0)
    (derivFetch : ∀ j < 16, code[entry + j]? = (packedDerivativeCode entry widthEntry)[j]?)
    (widthFetch : ∀ j < 9, code[widthEntry + j]? = (derivativeWidthCode widthEntry root gcd)[j]?) :
    let s := run code input time
    s.pc = entry → s.status = .running → s.naturals 60 = n →
    (∀ j ≤ n, s.fields j = f.coeff j) →
    let t := run code input (time + (8 + 6 * n + 3) + (4 + (5 * n + 1)))
    t.pc = root ∧ t.status = .running ∧ t.naturals 60 = n ∧
      (∀ j ≤ n, t.fields j = f.coeff j) ∧
      (∀ j, 2 * n + 4 ≤ j → t.fields j = s.fields j) ∧
      (∀ j, 71 ≤ j → t.naturals j = s.naturals j) ∧
      t.fieldOps = s.fieldOps + 3 * n ∧ t.fieldSpace = max s.fieldSpace (2 * n + 4) := by
  intro s pc live rn sf
  let u := run code input (time + (8 + 6 * n + 3))
  have hder := packedDerivative_correct code s entry widthEntry n derivFetch pc live rn f size sf
  have eu : u = (step code)^[8 + 6 * n + 3] s := derivJoin_run_add code input time _
  rw [← eu] at hder
  obtain ⟨up, ul, uop, usp, un, uf, uh⟩ := hder
  have ud : u.naturals 60 = n := (un 60 (by omega)).trans rn
  have room : 2 * n + 2 ≤ u.fieldSpace := by rw [usp]; omega
  have bank (j : ℕ) (hj : j < n) : u.fields (n + 1 + j) = (0 : F[X]).coeff j := by
    simpa [hz] using (uf j hj.le).2
  have hscan := derivativeWidth_controls code u widthEntry root gcd n widthFetch
    up ul ud room (0 : F[X]) bank (by simp)
  dsimp only at hscan
  simp only [if_pos (rfl : (0 : F[X]) = 0), if_true, Nat.sub_zero, if_pos (rfl : (0 : ℕ) = 0), Nat.add_zero] at hscan
  change let t := run code input (time + (8 + 6 * n + 3) + (4 + (5 * n + 1))); _
  dsimp only
  rw [derivJoin_run_add code input (time + (8 + 6 * n + 3)) (4 + (5 * n + 1))]
  obtain ⟨tp, tl, _, _, td, tf, ts, ops, tn⟩ := hscan
  refine ⟨tp, tl, td, ?_, ?_, ?_, ?_, ts.trans usp⟩
  · intro j hj
    rw [tf]
    exact (uf j hj).1
  · intro j hj
    rw [tf]
    exact uh j hj
  · intro j hj
    exact (tn j (by omega)).trans (un j (by omega))
  · rw [ops, uop]
    omega

end ANTLocal.Ch20.SquarefreeKernels
end

@[expose] public section
namespace ANTLocal.Ch20.SquarefreeKernels

open Polynomial ANTLocal.Computation.FieldRAM ANTLocal.Ch17.DenseBezout
open ANTLocal.Ch17.LongRemainder ANTLocal.Ch17.InverseTerminal
open ANTLocal.Ch20.DistinctDegree ANTLocal.Ch20.FrobeniusTestMachine
open ANTLocal.Ch20.FrobeniusMachine.IPTOuter

private noncomputable def chainAdvance {F : Type*} [Field F] (code : Program)
    (s : State F) (fuel : ℕ) : State F := (step code)^[fuel] s

private theorem chainAdvanceSplit {F : Type*} [Field F] (code : Program)
    (s : State F) (first rest : ℕ) :
    chainAdvance code s (first+rest) = chainAdvance code (chainAdvance code s first) rest := by
  rw [Nat.add_comm,chainAdvance,Function.iterate_add_apply]
  rfl

set_option maxHeartbeats 900000 in
open scoped Classical in
theorem packedDerivative_thenWidth_withFrame {F : Type*} [Field F] (code : Program)
    (s : State F) (entry widthEntry zero gcd n : ℕ)
    (derivativeFetch : ∀ j<16, code[entry+j]?=(packedDerivativeCode entry widthEntry)[j]?)
    (widthFetch : ∀ j<9, code[widthEntry+j]?=(derivativeWidthCode widthEntry zero gcd)[j]?)
    (pc : s.pc=entry) (live : s.status=.running) (degree : s.naturals 60=n)
    (f : F[X]) (size : f.natDegree≤n) (input : ∀ j≤n, s.fields j=f.coeff j) :
    let w := if f.derivative=0 then 0 else f.derivative.natDegree+1
    let z := (step code)^[8+6*n+3+(4+ (5*(n-w)+(if w=0 then 1 else 3)))] s
    z.pc=(if f.derivative=0 then zero else gcd) ∧ z.status=.running ∧
      z.naturals 0=n+1 ∧ z.naturals 1=w ∧ z.naturals 60=n ∧
      z.fieldOps=s.fieldOps+2*n+(n-w)+(if w=0 then 0 else 1) ∧
      z.fieldSpace=max s.fieldSpace (2*n+4) ∧
      (∀ j≤n, z.fields j=f.coeff j ∧ z.fields (n+1+j)=f.derivative.coeff j) ∧
      (∀ j, 2*n+4≤j → z.fields j=s.fields j) ∧
      (∀ j, 71 ≤ j → z.naturals j=s.naturals j) := by
  classical
  let w := if f.derivative=0 then 0 else f.derivative.natDegree+1
  let t := chainAdvance code s (8+6*n+3)
  obtain ⟨tp,tl,tc,ts,tr,bank,high⟩ :=
    packedDerivative_correct code s entry widthEntry n derivativeFetch pc live degree f size input
  have td : t.naturals 60=n := (tr 60 (Or.inl (by decide))).trans degree
  have room : 2*n+2≤t.fieldSpace := by
    change 2*n+2≤t.fieldSpace
    exact (by omega : 2*n+2≤2*n+4).trans (by rw [show t.fieldSpace=max s.fieldSpace (2*n+4) from ts];exact le_max_right _ _)
  have below (nz : f.derivative≠0) : f.derivative.natDegree<n := by
    by_contra! bad
    have top : f.derivative.coeff f.derivative.natDegree = 0 := by
      rw [coeff_derivative,coeff_eq_zero_of_natDegree_lt (by omega),zero_mul]
    exact (leadingCoeff_ne_zero.mpr nz) top
  obtain ⟨zp,zl,z0,z1,zd,zf,zs,zo,znat⟩ :=
    derivativeWidth_controls code t widthEntry zero gcd n widthFetch tp tl td room f.derivative
      (fun j hj => (bank j hj.le).2) below
  let finishFuel := 4+(5*(n-w)+(if w=0 then 1 else 3))
  have sameFields : (chainAdvance code t finishFuel).fields=t.fields := zf
  have timeline : (step code)^[8+6*n+3+finishFuel] s = chainAdvance code t finishFuel :=
    chainAdvanceSplit code s (8+6*n+3) finishFuel
  dsimp only
  rw [timeline]
  refine ⟨zp,zl,z0,z1,zd,?_,?_,?_,?_,?_⟩
  · exact zo.trans (by rw [show t.fieldOps=s.fieldOps+2*n from tc])
  · exact zs.trans ts
  · intro j hj
    rw [sameFields]
    exact bank j hj
  · intro j hj
    rw [sameFields]
    exact high j hj
  · intro j hj
    exact (znat j (Or.inr (Or.inr hj))).trans (tr j (Or.inr (by omega)))

set_option maxHeartbeats 1800000 in
open scoped Classical in
theorem packedDerivative_thenGcd_withFrame {F : Type*} [Field F] (code : Program)
    (input : Input F) (time entry widthEntry zeroEntry gcdEntry n : ℕ)
    (derivativeFetch : ∀ j < 16,
      code[entry + j]? = (packedDerivativeCode entry widthEntry)[j]?)
    (widthFetch : ∀ j < 9,
      code[widthEntry + j]? = (derivativeWidthCode widthEntry zeroEntry gcdEntry)[j]?)
    (gcdFetch : ∀ j < 48, code[gcdEntry + j]? =
      (denseGcdUnitProgram[j]?).map (comparisonRelocate gcdEntry (gcdEntry + 48)))
    (pc : (run code input time).pc = entry) (live : (run code input time).status = .running)
    (degree : (run code input time).naturals 60 = n)
    (f : F[X]) (size : f.natDegree ≤ n) (nonzero : f.derivative ≠ 0)
    (coeffs : ∀ j ≤ n, (run code input time).fields j = f.coeff j) :
    ∃ fuel : ℕ, ∃ flag : Bool,
      let s := run code input time
      let z := run code input (time + fuel)
      z.pc = gcdEntry + 48 ∧ z.status = .running ∧ z.naturals 2 = flag.toNat ∧
      (flag = true ↔ IsCoprime f f.derivative) ∧
      z.naturals 60 = n ∧ z.naturals 0 = width (packedGcd f f.derivative) ∧
      (∀ j ≤ n, z.fields j = (packedGcd f f.derivative).coeff j) ∧
      width (packedGcd f f.derivative) ≤ n + 1 ∧
      z.fieldOps ≤ s.fieldOps + 2 * n + (n - width f.derivative) + 1 +
        ((2 * (n + 1) + 4) * (2 * (n + 1)) + (n + 1) + 1) ∧
      z.fieldSpace ≤ max s.fieldSpace (2 * n + 4) ∧
      (∀ j, 2 * n + 4 ≤ j → z.fields j = s.fields j) ∧
      (∀ j, 71 ≤ j → z.naturals j = s.naturals j) := by
  classical
  let s := run code input time
  let w := f.derivative.natDegree + 1
  have wdef : width f.derivative = w := by simp [width, nonzero, w]
  have wpos : w ≠ 0 := by simp [w]
  have wle : w ≤ n := by
    by_contra! h
    have top : f.derivative.coeff f.derivative.natDegree = 0 := by
      rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    exact (leadingCoeff_ne_zero.mpr nonzero) top
  have leftFit : width f ≤ n + 1 := by
    by_cases hf : f = 0
    · simp [width, hf]
    · simpa [width, hf] using Nat.succ_le_succ size
  let prep := 8 + 6 * n + 3 + (4 + (5 * (n - w) + 3))
  let t := time + prep
  let a := run code input t
  have prepLink : a = (step code)^[prep] s := run_then_iterate_inverse code input time prep
  have prelude := packedDerivative_thenWidth_withFrame code s entry widthEntry zeroEntry gcdEntry n
    derivativeFetch widthFetch pc live degree f size coeffs
  dsimp only at prelude
  rw [if_neg nonzero] at prelude
  change let z := (step code)^[8 + 6 * n + 3 + (4 + (5 * (n - w) + (if w=0 then 1 else 3)))] s
    z.pc = (if f.derivative=0 then zeroEntry else gcdEntry) ∧ z.status = .running ∧
      z.naturals 0 = n + 1 ∧ z.naturals 1 = w ∧ z.naturals 60 = n ∧
      z.fieldOps = s.fieldOps + 2 * n + (n - w) + (if w=0 then 0 else 1) ∧
      z.fieldSpace = max s.fieldSpace (2 * n + 4) ∧
      (∀ j ≤ n, z.fields j = f.coeff j ∧ z.fields (n + 1 + j) = f.derivative.coeff j) ∧
      (∀ j, 2 * n + 4 ≤ j → z.fields j = s.fields j) ∧
      (∀ j, 71 ≤ j → z.naturals j = s.naturals j) at prelude
  simp only [if_neg nonzero, if_neg wpos] at prelude
  rw [← prepLink] at prelude
  obtain ⟨ap, al, a0, a1, adeg, aops, aspace, abanks, aframe, anats⟩ := prelude
  obtain ⟨fuel, flag, zp, zl, zflag, ztest, zops, zspace, znats, zframe, z0, zbanks, zfit⟩ :=
    linkedGcdUnit_packed code input t gcdEntry (n + 1) f f.derivative nonzero leftFit
      (by omega) gcdFetch ap al a0 (a1.trans wdef.symm)
      (fun j hj => (abanks j (Nat.le_of_lt_succ hj)).1)
      (fun j hj => (abanks j (by omega)).2)
  refine ⟨prep + fuel, flag, ?_⟩
  dsimp only
  rw [← Nat.add_assoc time prep fuel]
  have threshold : 2 * (n + 1) + 2 = 2 * n + 4 := by omega
  refine ⟨zp, zl, zflag, ztest, (znats 60 (by decide)).trans adeg, z0,
    ?_, zfit, ?_, ?_, ?_, ?_⟩
  · intro j hj
    exact zbanks j (Nat.lt_succ_of_le hj)
  · exact zops.trans (by rw [show (run code input t).fieldOps = s.fieldOps + 2 * n + (n - w) + 1
        from aops, wdef])
  · exact zspace.trans (by rw [show (run code input t).fieldSpace = max s.fieldSpace (2 * n + 4)
        from aspace, threshold, max_eq_left (le_max_right _ _)])
  · intro j hj
    exact (zframe j (by omega)).trans (aframe j hj)
  · intro j hj
    exact (znats j (by omega)).trans (anats j hj)

set_option maxHeartbeats 1600000 in
open scoped Classical in
theorem packedDerivative_thenMonicGcd_withFrame {F : Type*} [Field F] [DecidableEq F]
    (code : Program) (input : Input F) (time entry widthEntry zeroEntry gcdEntry n : ℕ)
    (derivativeFetch : ∀ j < 16,
      code[entry + j]? = (packedDerivativeCode entry widthEntry)[j]?)
    (widthFetch : ∀ j < 9,
      code[widthEntry + j]? = (derivativeWidthCode widthEntry zeroEntry gcdEntry)[j]?)
    (gcdFetch : ∀ j < 48, code[gcdEntry + j]? =
      (denseGcdUnitProgram[j]?).map (comparisonRelocate gcdEntry (gcdEntry + 48)))
    (normalizeFetch : ∀ j < 9,
      code[gcdEntry + 48 + j]? = (normalizePackedCode (gcdEntry + 48))[j]?)
    (pc : (run code input time).pc = entry) (live : (run code input time).status = .running)
    (degree : (run code input time).naturals 60 = n)
    (f : F[X]) (size : f.natDegree ≤ n) (nonzero : f.derivative ≠ 0)
    (coeffs : ∀ j ≤ n, (run code input time).fields j = f.coeff j) :
    ∃ fuel : ℕ, ∃ w : ℕ, ∃ flag : Bool,
      let s := run code input time
      let z := run code input (time + fuel)
      let r := run code input (time + fuel + normalizePackedFuel w)
      NormalizedDerivativeGcd z r (gcdEntry + 48) n w f ∧
      r.naturals 2 = flag.toNat ∧ (flag = true ↔ IsCoprime f f.derivative) ∧
      r.naturals 60 = n ∧
      r.fieldOps ≤ s.fieldOps + 2 * n + (n - width f.derivative) + 1+
        ((2 * (n + 1) + 4) * (2 * (n + 1)) + (n + 1) + 1) + (n + 1) ∧
      r.fieldSpace ≤ max s.fieldSpace (2 * n + 4) ∧
      (∀ j, 2 * n + 4 ≤ j → r.fields j = s.fields j) ∧
      (∀ j, 71 ≤ j → r.naturals j = s.naturals j) := by
  obtain ⟨fuel, flag, zp, zl, zflag, ztest, zdeg, z0, zbank, zfit, zops, zspace, zframe, znats⟩ :=
    packedDerivative_thenGcd_withFrame code input time entry widthEntry zeroEntry gcdEntry n
      derivativeFetch widthFetch gcdFetch pc live degree f size nonzero coeffs
  let w := width (packedGcd f f.derivative)
  have scaled := normalizeDerivativeGcd_from_run code input (time + fuel) (gcdEntry + 48) n w
    f nonzero normalizeFetch zp zl z0 rfl zfit zbank
  refine ⟨fuel, w, flag, scaled, (scaled.naturals 2 (by decide) (by decide) (by decide)).trans zflag,
    ztest, (scaled.naturals 60 (by decide) (by decide) (by decide)).trans zdeg, ?_, ?_, ?_, ?_⟩
  · rw [scaled.ops]
    exact Nat.add_le_add zops zfit
  · rw [scaled.space]
    exact max_le zspace (zfit.trans ((by omega : n + 1 ≤ 2 * n + 4).trans (le_max_right _ _)))
  · intro j hj
    exact (scaled.fields j (zfit.trans (by omega))).trans (zframe j hj)
  · intro j hj
    exact (scaled.naturals j (by omega) (by omega) (by omega)).trans (znats j hj)

private theorem fetchFramedAppendBlock (code left block right : Program) (offset j : ℕ)
    (codeEq : code = left ++ block ++ right) (leftLen : left.length = offset)
    (hj : j < block.length) : code[offset + j]? = block[j]? := by
  rw [codeEq, List.append_assoc, List.getElem?_append_right (by omega : left.length ≤ offset + j),
    leftLen, Nat.add_sub_cancel_left, List.getElem?_append_left hj]

set_option maxHeartbeats 1700000 in
theorem packedDerivativeGcdBody_withFrame {F : Type*} [Field F] [DecidableEq F]
    (initial continuation : Program) (input : Input F) (time rootEntry n : ℕ) (f : F[X])
    (size : f.natDegree ≤ n) (nonzero : f.derivative ≠ 0) :
    let e := initial.length
    let code := initial ++ packedDerivativeGcdBody e rootEntry ++ continuation
    let s := run code input time
    s.pc = e → s.status = .running → s.naturals 60 = n →
    (∀ j ≤ n, s.fields j = f.coeff j) →
    ∃ fuel : ℕ, ∃ w : ℕ, ∃ flag : Bool,
      let z := run code input (time + fuel)
      let r := run code input (time + fuel + normalizePackedFuel w)
      NormalizedDerivativeGcd z r (e + 73) n w f ∧
      r.naturals 2 = flag.toNat ∧ (flag = true ↔ IsCoprime f f.derivative) ∧
      r.naturals 60 = n ∧
      r.fieldOps ≤ s.fieldOps + 2 * n + (n - width f.derivative) + 1 +
        ((2 * (n + 1) + 4) * (2 * (n + 1)) + (n + 1) + 1) + (n + 1) ∧
      r.fieldSpace ≤ max s.fieldSpace (2 * n + 4) ∧
      (∀ j, 2 * n + 4 ≤ j → r.fields j = s.fields j) ∧
      (∀ j, 71 ≤ j → r.naturals j = s.naturals j) := by
  intro e code s pc live degree coeffs
  let a := packedDerivativeCode e (e + 16)
  let b := derivativeWidthCode (e + 16) rootEntry (e + 25)
  let c := compareGcdCode (e + 25)
  let d := normalizePackedCode (e + 73)
  have la : a.length = 16 := packedDerivativeCode_length _ _
  have lb : b.length = 9 := rfl
  have lc : c.length = 48 := rfl
  have ld : d.length = 9 := rfl
  have same : code = initial ++ a ++ b ++ c ++ d ++ continuation := by
    dsimp [code, packedDerivativeGcdBody, a, b, c, d]
    simp only [List.append_assoc]
  have fetched := packedDerivative_thenMonicGcd_withFrame code input time e (e + 16)
    rootEntry (e + 25) n
  refine fetched ?_ ?_ ?_ ?_ pc live degree f size nonzero coeffs
  · intro j hj
    exact fetchFramedAppendBlock code initial a (b ++ c ++ d ++ continuation) e j
      (by simpa only [List.append_assoc] using same) rfl (la.symm ▸ hj)
  · intro j hj
    exact fetchFramedAppendBlock code (initial ++ a) b (c ++ d ++ continuation) (e + 16) j
      (by simpa only [List.append_assoc] using same) (by simp [e, la]) (lb.symm ▸ hj)
  · intro j hj
    have instruction := fetchFramedAppendBlock code (initial ++ a ++ b) c (d ++ continuation) (e + 25) j
      (by simpa only [List.append_assoc] using same)
      (by simp only [List.length_append, la, lb, e]) (lc.symm ▸ hj)
    simpa only [c, compareGcdCode, List.getElem?_map, List.getElem?_take_of_lt hj,
      Nat.add_assoc, Nat.reduceAdd] using instruction
  · intro j hj
    have instruction := fetchFramedAppendBlock code (initial ++ a ++ b ++ c) d continuation (e + 73) j
      (by simpa only [List.append_assoc] using same)
      (by simp only [List.length_append, la, lb, lc, e]) (ld.symm ▸ hj)
    simpa only [d, Nat.add_assoc, Nat.reduceAdd] using instruction

end ANTLocal.Ch20.SquarefreeKernels
end

@[expose] public section
namespace ANTLocal.Ch20.SquarefreeKernels

open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM
open ANTLocal.Ch20.DdfMachine ANTLocal.Ch20.Proposal ANTLocal.Ch20.Proposal.RIP
open ANTLocal.Ch20.FrobeniusMachine.IPTInput

attribute [local irreducible] ANTLocal.Computation.FieldRAM.run

/-- Save the input in a bank beyond the Euclidean and derivative work areas.
The degree survives the preparatory arithmetic and the copy loop. -/
def saveSfdControls : List Assignment :=
  [.const 49 0, .const 54 2, .mul 50 60 54, .const 55 4,
   .add 50 50 55, .const 54 1, .add 51 60 54]

def saveSfdCode (entry : ℕ) : Program :=
  controlTape saveSfdControls ++ copyBankCode (entry + 7)

def saveSfdFuel (n : ℕ) : ℕ := 7 + (2 + 6 * (n + 1) + 1)

structure SavedSfdInput {F : Type*} [Field F] (s z : State F)
    (entry n : ℕ) (f : F[X]) : Prop where
  pc : z.pc = entry + 15
  live : z.status = .running
  degree : z.naturals 60 = n
  naturals : ∀ i, 71 ≤ i → z.naturals i = s.naturals i
  original : ∀ j ≤ n, z.fields j = f.coeff j
  saved : ∀ j ≤ n, z.fields (2 * n + 4 + j) = f.coeff j
  untouched : ∀ j, j < 2 * n + 4 ∨ 3 * n + 5 ≤ j → z.fields j = s.fields j
  ops : z.fieldOps = s.fieldOps
  space : z.fieldSpace ≤ max s.fieldSpace (3 * n + 5)

set_option maxHeartbeats 1200000 in
-- Resolve the concrete integer setup and transport the copy loop through the two clocks.
theorem saveSfdCode_executes {F : Type*} [Field F] [Fintype F]
    (code : Program) (input : Input F) (time entry n : ℕ) (f : F[X])
    (fetch : ∀ j < 15, code[entry+j]? = (saveSfdCode entry)[j]?)
    (pc : (run code input time).pc = entry) (live : (run code input time).status = .running)
    (degree : (run code input time).naturals 60 = n)
    (coeffs : ∀ j ≤ n, (run code input time).fields j = f.coeff j) :
    SavedSfdInput (run code input time) (run code input (time+saveSfdFuel n)) entry n f := by
  let s := run code input time
  let z := run code input (time+7)
  have controlFetch : ∀ i < saveSfdControls.length,
      code[entry+i]? = (controlTape saveSfdControls)[i]? := by
    intro i hi
    rw [fetch i (by change i < 7 at hi; omega), saveSfdCode,
      List.getElem?_append_left (show i < (controlTape saveSfdControls).length from hi)]
  have copyFetch : ∀ i < 8, code[(entry+7)+i]? = (copyBankCode (entry+7))[i]? := by
    intro i hi
    rw [Nat.add_assoc,fetch (7+i) (by omega),saveSfdCode,
      List.getElem?_append_right (show (controlTape saveSfdControls).length ≤ 7+i from by
        change 7 ≤ 7+i; omega),show (controlTape saveSfdControls).length=7 from rfl,
      Nat.add_sub_cancel_left]
  have timeline : z=afterControls s saveSfdControls :=
    controls_on_run code input time entry saveSfdControls controlFetch pc live
  obtain ⟨zp,zlive,zf,zops,zsp⟩ := afterControls_frame s saveSfdControls
  have h49 : z.naturals 49=0 := by
    rw [timeline]
    simp [afterControls,saveSfdControls,Assignment.apply,nextNat]
  have h50 : z.naturals 50=2*n+4 := by
    rw [timeline]
    simp [afterControls,saveSfdControls,Assignment.apply,nextNat,s,degree,Nat.mul_comm]
  have h51 : z.naturals 51=n+1 := by
    rw [timeline]
    simp [afterControls,saveSfdControls,Assignment.apply,nextNat,s,degree]
  have h60 : z.naturals 60=n := by
    rw [timeline]
    simp [afterControls,saveSfdControls,Assignment.apply,nextNat,s,degree]
  have spaceBound : max (0+(n+1)) (2*n+4+(n+1))=3*n+5 := by
    rw [max_eq_right (by omega)]
    omega
  have zpc : z.pc=entry+7 := by
    rw [timeline,zp,show s.pc=entry from pc]
    rfl
  have zstatus : z.status=.running := by rw [timeline,zlive,show s.status=.running from live]
  have zcharge : z.fieldOps=s.fieldOps := by rw [timeline,zops]
  have zspace : z.fieldSpace=s.fieldSpace := by rw [timeline,zsp]
  obtain ⟨wp,wl,wo,wsp,wn,wcopy,wframe⟩ :=
    copyBank_correct copyFetch (time+7) 0 (2*n+4) (n+1) (Or.inl (by omega))
      zpc zstatus h49 h50 h51
  have finalClock : time+saveSfdFuel n=time+7+2+6*(n+1)+1 := by
    simp only [saveSfdFuel,Nat.add_assoc]
  rw [finalClock]
  have transit : z.fields=s.fields := by rw [timeline,zf]
  have zNat (j : ℕ) (hj : 71 ≤ j) : z.naturals j = s.naturals j := by
    rw [timeline]
    simp [afterControls,saveSfdControls,Assignment.apply,nextNat,
      Function.update_of_ne (show j ≠ 49 by omega),Function.update_of_ne (show j ≠ 50 by omega),
      Function.update_of_ne (show j ≠ 51 by omega),Function.update_of_ne (show j ≠ 54 by omega),
      Function.update_of_ne (show j ≠ 55 by omega)]
  have preserved (j : ℕ) (hj : j<2*n+4 ∨ 3*n+5≤j) :
      (run code input (time+7+2+6*(n+1)+1)).fields j=s.fields j :=
    (wframe j (by omega)).trans (congrFun transit j)
  refine ⟨by simpa only [Nat.add_assoc,Nat.reduceAdd] using wp, wl,
    (wn 60 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h60,
    (fun j hj => (wn j (by omega) (by omega) (by omega) (by omega) (by omega)).trans (zNat j hj)),
    ?_, ?_, preserved, wo.trans zcharge, ?_⟩
  · intro j hj
    exact (preserved j (Or.inl (by omega))).trans (coeffs j hj)
  · intro j hj
    have copy := wcopy j (Nat.lt_succ_of_le hj)
    rw [Nat.zero_add] at copy
    exact copy.trans ((congrFun transit j).trans (coeffs j hj))
  · have zspace' : (run code input (time+7)).fieldSpace=(run code input time).fieldSpace := zspace
    simpa only [spaceBound,zspace'] using wsp

end ANTLocal.Ch20.SquarefreeKernels
end

@[expose] public section
namespace ANTLocal.Ch20.SquarefreeKernels

open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM
open ANTLocal.Ch20.DdfMachine ANTLocal.Ch20.Proposal ANTLocal.Ch20.Proposal.RIP
open ANTLocal.Ch20.DistinctDegree.Quotient

attribute [local irreducible] ANTLocal.Computation.FieldRAM.run

/-- Use the normalized gcd at cell 0 to divide the saved original input in
place. The first cell after the input copy is the division scratch slot. -/
def sfdQuotientControls : List Assignment :=
  [.const 13 1, .sub 8 0 13, .const 9 0, .const 10 2, .mul 10 10 60,
   .const 12 4, .add 10 10 12, .add 11 60 13, .add 12 10 11]

def sfdQuotientCode (entry ret : ℕ) : Program :=
  controlTape sfdQuotientControls ++ quotientCode (entry + 9) ret

def sfdQuotientFuel (n e : ℕ) : ℕ := 9 + quotientFuel e (n+1)

structure ExactSfdInputDivision {F : Type*} [Field F] [DecidableEq F] (s z : State F)
    (ret n : ℕ) (f : F[X]) : Prop where
  pc : z.pc = ret
  live : z.status = .running
  originalDegree : z.naturals 60 = n
  factorDegree : z.naturals 8 = (gcd f f.derivative).natDegree
  dividendBase : z.naturals 10 = 2 * n + 4
  dividendWidth : z.naturals 11 = n + 1
  scratchCell : z.naturals 12 = 3 * n + 5
  highNaturals : ∀ j, 71 ≤ j → z.naturals j = s.naturals j
  factor : ∀ i ≤ n, z.fields i = (gcd f f.derivative).coeff i
  quotient : ∀ i < n+1-(gcd f f.derivative).natDegree,
    z.fields (2*n+4+((gcd f f.derivative).natDegree+i)) = (f /ₘ (gcd f f.derivative)).coeff i
  remainder : ∀ i < (gcd f f.derivative).natDegree, z.fields (2*n+4+i) = 0
  reconstruction : f = (gcd f f.derivative) * (f /ₘ (gcd f f.derivative))
  untouched : ∀ i, i < 2*n+4 ∨ 3*n+6 ≤ i → z.fields i = s.fields i
  ops : z.fieldOps = s.fieldOps + 2*(gcd f f.derivative).natDegree*(n+1-(gcd f f.derivative).natDegree)
  space : z.fieldSpace ≤ max s.fieldSpace (3*n+6)

set_option maxHeartbeats 1400000 in
-- Check the control instructions and the separate packed ranges before applying division.
/-- Execute the first exact division of SFD on the saved original input.
The result contains the monic gcd and the exact quotient in separate banks. -/
theorem sfdQuotientCode_executes {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (code : Program) (input : Input F) (time entry ret n : ℕ) (f : F[X])
    (size : f.natDegree ≤ n) (nonzero : f ≠ 0)
    (fetch : ∀ j < 27, code[entry+j]? = (sfdQuotientCode entry ret)[j]?)
    (pc : (run code input time).pc = entry) (live : (run code input time).status = .running)
    (degree : (run code input time).naturals 60 = n)
    (width : (run code input time).naturals 0 = (gcd f f.derivative).natDegree+1)
    (mono : (gcd f f.derivative).Monic)
    (factor : ∀ i ≤ n, (run code input time).fields i = (gcd f f.derivative).coeff i)
    (saved : ∀ i ≤ n, (run code input time).fields (2*n+4+i) = f.coeff i) :
    ExactSfdInputDivision (run code input time)
      (run code input (time+sfdQuotientFuel n (gcd f f.derivative).natDegree)) ret n f := by
  let s := run code input time
  let t := run code input (time+9)
  let g := gcd f f.derivative
  let e := g.natDegree
  let U := 2*n+4
  let S := 3*n+5
  let cap := max s.fieldSpace (S+1)
  have dv : g ∣ f := gcd_dvd_left _ _
  have esmall : e ≤ n := (natDegree_le_of_dvd dv nonzero).trans size
  have fit : f.degree < ((n+1 : ℕ) : WithBot ℕ) := by
    rw [degree_eq_natDegree nonzero]
    exact Nat.cast_lt.mpr (Nat.lt_succ_of_le size)
  have controls : ∀ i<sfdQuotientControls.length,
      code[entry+i]? = (controlTape sfdQuotientControls)[i]? := by
    intro i hi
    rw [fetch i (by change i < 9 at hi; omega),sfdQuotientCode,
      List.getElem?_append_left (show i < (controlTape sfdQuotientControls).length from hi)]
  have division : ∀ i<18, code[(entry+9)+i]? = (quotientCode (entry+9) ret)[i]? := by
    intro i hi
    rw [Nat.add_assoc,fetch (9+i) (by omega),sfdQuotientCode,
      List.getElem?_append_right (show (controlTape sfdQuotientControls).length ≤ 9+i from by
        change 9 ≤ 9+i; omega),show (controlTape sfdQuotientControls).length=9 from rfl,
      Nat.add_sub_cancel_left]
  have timeline : t=afterControls s sfdQuotientControls :=
    controls_on_run code input time entry sfdQuotientControls controls pc live
  obtain ⟨tp,tl,tf,tcharge,tspace⟩ := afterControls_frame s sfdQuotientControls
  have regs : Registers t e 0 U (n+1) S := by
    rw [timeline]
    constructor <;>
      simp [afterControls,sfdQuotientControls,Assignment.apply,nextNat,s,degree,width,U,S,e,g] <;>
      omega
  have regs60 : t.naturals 60=n := by
    rw [timeline]
    simp [afterControls,sfdQuotientControls,Assignment.apply,nextNat,s,degree]
  have bounds : Limits e 0 U (n+1) S cap := by
    have finish : U+(n+1)=S := by dsimp [U,S]; omega
    refine ⟨by dsimp [U]; omega,finish.le.trans ((Nat.le_succ S).trans (le_max_right _ _)),
      le_max_right _ _,Or.inr ?_,Or.inr finish.le⟩
    dsimp [S]
    omega
  have high (j : ℕ) (hj : 71 ≤ j) : t.naturals j=s.naturals j := by
    rw [timeline]
    simp [afterControls,sfdQuotientControls,Assignment.apply,nextNat,
      Function.update_of_ne (show j ≠ 8 by omega),Function.update_of_ne (show j ≠ 9 by omega),
      Function.update_of_ne (show j ≠ 10 by omega),Function.update_of_ne (show j ≠ 11 by omega),
      Function.update_of_ne (show j ≠ 12 by omega),Function.update_of_ne (show j ≠ 13 by omega)]
  have bank : t.fields=s.fields := by rw [timeline,tf]
  have tpc : t.pc=entry+9 := by
    rw [timeline,tp,show s.pc=entry from pc]
    rfl
  have tstatus : t.status=.running := by rw [timeline,tl,show s.status=.running from live]
  have tops : t.fieldOps=s.fieldOps := by rw [timeline,tcharge]
  have troom : t.fieldSpace=s.fieldSpace := by rw [timeline,tspace]
  have got := division_correct (time:=time+9) f g mono rfl fit (esmall.trans (Nat.le_succ _))
    division regs bounds tpc tstatus (troom.le.trans (le_max_left _ _))
    (fun j hj => (congrFun bank (U+j)).trans (saved j (Nat.le_of_lt_succ hj)))
    (fun j hj => by
      rw [Nat.zero_add]
      exact (congrFun bank j).trans (factor j (hj.le.trans esmall)))
  have clock : time+sfdQuotientFuel n e=time+9+quotientFuel e (n+1) := by
    simp only [sfdQuotientFuel,Nat.add_assoc]
  change ExactSfdInputDivision s (run code input (time+sfdQuotientFuel n e)) ret n f
  rw [clock]
  have frame (i : ℕ) (hi : i < U ∨ S + 1 ≤ i) :
      (run code input (time+9+quotientFuel e (n+1))).fields i=s.fields i :=
    (got.fields i (by dsimp [U,S] at *; omega) (by dsimp [U,S] at *; omega)).trans (congrFun bank i)
  refine ⟨got.pc, got.live, (got.naturals 60 (by decide)).trans regs60,
    (got.naturals 8 le_rfl).trans regs.degree,
    (got.naturals 10 (by decide)).trans regs.dividend,
    (got.naturals 11 (by decide)).trans regs.width,
    (got.naturals 12 (by decide)).trans regs.scratch,
    (fun j hj => (got.naturals j (by omega)).trans (high j hj)),
    ?_, got.quotient, got.exact_remainder mono dv, ?_, frame, ?_, got.fieldSpace⟩
  · intro i hi
    exact (frame i (Or.inl (by dsimp [U]; omega))).trans (factor i hi)
  · change f = g * (f /ₘ g)
    have hg : g.Monic := mono
    have exactRem : f %ₘ g = 0 := (modByMonic_eq_zero_iff_dvd hg).mpr dv
    have reconstruct := modByMonic_add_div f g
    rw [exactRem,zero_add] at reconstruct
    exact reconstruct.symm
  · rw [got.fieldOps,tops]

end ANTLocal.Ch20.SquarefreeKernels
end

@[expose] public section
namespace ANTLocal.Ch20.SquarefreeKernels

open Polynomial ANTLocal.Computation.FieldRAM ANTLocal.Ch17.DenseBezout
open ANTLocal.Ch20.DistinctDegree

attribute [local irreducible] run

private theorem getSfdSlice (code left piece right : Program) (i : ℕ)
    (decompose : code = left ++ piece ++ right) (hi : i < piece.length) :
    code[left.length+i]? = piece[i]? := by
  rw [decompose,List.append_assoc,List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left,List.getElem?_append_left hi]

set_option maxHeartbeats 2000000 in
-- Connect the termination times of the copy, Euclid and division blocks.
open scoped Classical in
/-- Run SFD's initial nonzero-derivative stage as one program, from original
polynomial coefficients through the initial gcd and exact monic quotient. -/
theorem sfdInitialQuotient_withFrame {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (initial continuation : Program) (input : Input F) (time rootEntry resume n : ℕ)
    (f : F[X]) (size : f.natDegree ≤ n) (nonzero : f.derivative ≠ 0) :
    let beforeGcd := initial ++ saveSfdCode initial.length
    let afterGcd := sfdQuotientCode (beforeGcd.length+82) resume ++ continuation
    let code := beforeGcd ++ packedDerivativeGcdBody beforeGcd.length rootEntry ++ afterGcd
    let s := run code input time
    s.pc = initial.length → s.status = .running → s.naturals 60 = n →
    (∀ j ≤ n, s.fields j = f.coeff j) →
    ∃ euclidFuel : ℕ, ∃ w : ℕ,
      let gcdTime := time+saveSfdFuel n+euclidFuel+normalizePackedFuel w
      let e := (gcd f f.derivative).natDegree
      let beforeDivide := run code input gcdTime
      let result := run code input (gcdTime+sfdQuotientFuel n e)
      ExactSfdInputDivision beforeDivide result resume n f ∧
      result.fieldOps ≤ s.fieldOps + 2*n + (n-width f.derivative) + 1 +
        ((2*(n+1)+4)*(2*(n+1))+(n+1)+1)+(n+1) + 2*e*(n+1-e) ∧
      result.fieldSpace ≤ max s.fieldSpace (3*n+6) ∧
      (∀ j, 71 ≤ j → result.naturals j = s.naturals j) ∧
      (∀ j, 3*n+6 ≤ j → result.fields j = s.fields j) := by
  intro beforeGcd afterGcd code s pc live degree coeffs
  let body := packedDerivativeGcdBody beforeGcd.length rootEntry
  have copyFetch : ∀ i<15, code[initial.length+i]? = (saveSfdCode initial.length)[i]? := by
    intro i hi
    exact getSfdSlice code initial (saveSfdCode initial.length) (body ++ afterGcd) i
      (by dsimp [code,beforeGcd,body]; simp only [List.append_assoc]) hi
  let clock := time+saveSfdFuel n
  have copy := saveSfdCode_executes code input time initial.length n f copyFetch pc live degree coeffs
  have copyPC : (run code input clock).pc = beforeGcd.length := by
    exact copy.pc.trans (by
      change initial.length+15=(initial ++ saveSfdCode initial.length).length
      rw [List.length_append]; rfl)
  obtain ⟨fuel,w,flag,normalized,flagEq,flagCorrect,ngcd,ops,room,frame,natFrame⟩ :=
    packedDerivativeGcdBody_withFrame beforeGcd afterGcd input clock rootEntry n f size nonzero
      copyPC copy.live copy.degree copy.original
  let gcdTime := clock+fuel+normalizePackedFuel w
  let h := gcd f f.derivative
  let e := h.natDegree
  let z := run code input gcdTime
  have divisionFetch : ∀ i<27,
      code[(beforeGcd.length+82)+i]? = (sfdQuotientCode (beforeGcd.length+82) resume)[i]? := by
    intro i hi
    have eq : (beforeGcd ++ body).length=beforeGcd.length+82 := by rw [List.length_append]; rfl
    simpa only [eq] using getSfdSlice code (beforeGcd ++ body) (sfdQuotientCode (beforeGcd.length+82) resume)
      continuation i (by dsimp [code,afterGcd,body]; simp only [List.append_assoc]) hi
  have saved (i : ℕ) (hi : i ≤ n) : z.fields (2*n+4+i)=f.coeff i :=
    (frame _ (by omega)).trans (copy.saved i hi)
  have nonzeroF : f≠0 := by
    intro eq
    exact nonzero (by simp [eq])
  have divided := sfdQuotientCode_executes code input gcdTime (beforeGcd.length+82) resume n f
    size nonzeroF divisionFetch normalized.pc normalized.running ngcd normalized.width
    normalized.monic normalized.coefficients saved
  refine ⟨fuel,w,divided,?_,?_,?_,?_⟩
  · change (run code input (gcdTime+sfdQuotientFuel n e)).fieldOps ≤ _
    rw [divided.ops]
    have copyOps : (run code input clock).fieldOps=s.fieldOps := copy.ops
    rw [copyOps] at ops
    exact Nat.add_le_add_right ops _
  · have nextRoom : z.fieldSpace ≤ max s.fieldSpace (3*n+6) :=
      (show z.fieldSpace ≤ _ from room).trans (max_le
        (copy.space.trans (max_le_max_left _ (by omega))) ((by omega : 2*n+4≤3*n+6).trans (le_max_right _ _)))
    exact divided.space.trans (max_le nextRoom (le_max_right _ _))
  · intro j hj
    exact (divided.highNaturals j hj).trans ((natFrame j hj).trans (copy.naturals j hj))
  · intro j hj
    exact (divided.untouched j (Or.inr hj)).trans
      ((frame j (by omega)).trans (copy.untouched j (Or.inr (by omega))))

end ANTLocal.Ch20.SquarefreeKernels
end

@[expose] public section
namespace ANTLocal.Ch20.SquarefreeKernels

open Polynomial ANTLocal.Computation.FieldRAM

/-- Identify both resident outputs with the first peeling step of SFD.
The normalized gcd is already the first updated residue, and the computed
nonconstant quotient is the control polynomial. -/
theorem ExactSfdInputDivision.firstPeel {F : Type*} [Field F] [DecidableEq F]
    {s z : State F} {ret n : ℕ} {f : F[X]}
    (out : ExactSfdInputDivision s z ret n f) (mono : f.Monic)
    (nonzero : f.derivative ≠ 0) :
    let d := gcd f f.derivative
    let g := f /ₘ d
    d.Monic ∧ g.Monic ∧ f / d = g ∧ f / g = d ∧
      0 < g.natDegree ∧ d.natDegree + g.natDegree = f.natDegree := by
  dsimp only
  let d := gcd f f.derivative
  let g := f /ₘ d
  have dDvd : d ∣ f := gcd_dvd_left _ _
  have d0 : d ≠ 0 := by
    intro eq
    rw [eq, zero_dvd_iff] at dDvd
    exact mono.ne_zero dDvd
  have dMonic : d.Monic := (normalize_eq_self_iff_monic d0).mp (normalize_gcd _ _)
  have reconstruct : f = d * g := out.reconstruction
  have gMonic : g.Monic := by
    change g.leadingCoeff = 1
    have lc := congrArg Polynomial.leadingCoeff reconstruct
    simpa only [mono.leadingCoeff, leadingCoeff_mul, dMonic.leadingCoeff, one_mul] using lc.symm
  have fDegree := degree_derivative_lt mono.ne_zero
  rw [degree_eq_natDegree nonzero, degree_eq_natDegree mono.ne_zero, Nat.cast_lt] at fDegree
  have dDegree : d.natDegree < f.natDegree :=
    (natDegree_le_of_dvd (gcd_dvd_right _ _) nonzero).trans_lt fDegree
  have degree : g.natDegree = f.natDegree - d.natDegree := natDegree_divByMonic f dMonic
  change d.Monic ∧ g.Monic ∧ f / d = g ∧ f / g = d ∧
    0 < g.natDegree ∧ d.natDegree + g.natDegree = f.natDegree
  refine ⟨dMonic,gMonic,(divByMonic_eq_div f dMonic).symm,?_,by omega,by omega⟩
  exact (EuclideanDomain.eq_div_of_mul_eq_left gMonic.ne_zero reconstruct.symm).symm

end ANTLocal.Ch20.SquarefreeKernels
end

@[expose] public section
namespace ANTLocal.Ch20.SquarefreeKernels

open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM
open ANTLocal.Ch20.DdfMachine ANTLocal.Ch20.Proposal ANTLocal.Ch20.Proposal.RIP
open ANTLocal.Ch20.FrobeniusMachine.IPTInput

attribute [local irreducible] run

/-- Install the persistent phase registers and prepare the first copy.
The existing quotient must move before its old cells are reused. -/
def persistentSfdInitialControls : List Assignment :=
  [.const 62 0, .const 63 1, .const 105 1,
   .add 120 11 62, .add 116 10 62, .add 118 12 62,
   .add 117 8 63, .sub 119 11 8, .add 121 118 120,
   .add 111 121 120, .add 115 111 120, .add 113 115 120, .add 123 113 63,
   .add 49 10 8, .add 50 118 62, .add 51 119 62]

def persistentSfdResidueControls : List Assignment :=
  [.const 49 0, .add 50 116 62, .add 51 117 62]

def persistentSfdInitCode (entry : ℕ) : Program :=
  controlTape persistentSfdInitialControls ++ copyBankCode (entry + 16) ++
    controlTape persistentSfdResidueControls ++ copyBankCode (entry + 27)

def persistentSfdInitFuel (w d : ℕ) : ℕ :=
  16 + (2 + 6 * (w - d) + 1) + 3 + (2 + 6 * (d + 1) + 1)

/-- Address layout used throughout the reentrant inner loop. -/
structure SfdPersistentRegisters {F : Type*} (s : State F) (w aw bw : ℕ) : Prop where
  zero : s.naturals 62 = 0
  one : s.naturals 63 = 1
  index : s.naturals 105 = 1
  phaseCapacity : s.naturals 120 = w
  residueBase : s.naturals 116 = 2 * w + 2
  residueWidth : s.naturals 117 = aw
  controlBase : s.naturals 118 = 3 * w + 2
  controlWidth : s.naturals 119 = bw
  residueDividend : s.naturals 121 = 4 * w + 2
  controlDividend : s.naturals 111 = 5 * w + 2
  factorBase : s.naturals 115 = 6 * w + 2
  scratch : s.naturals 113 = 7 * w + 2
  workspace : s.naturals 123 = 7 * w + 3

private theorem SfdPersistentRegisters.move {F : Type*} {s z : State F} {w aw bw : ℕ}
    (h : SfdPersistentRegisters s w aw bw)
    (frame : ∀ r, 56 ≤ r → z.naturals r = s.naturals r) :
    SfdPersistentRegisters z w aw bw := by
  exact ⟨(frame 62 (by decide)).trans h.zero,(frame 63 (by decide)).trans h.one,
    (frame 105 (by decide)).trans h.index,(frame 120 (by decide)).trans h.phaseCapacity,
    (frame 116 (by decide)).trans h.residueBase,(frame 117 (by decide)).trans h.residueWidth,
    (frame 118 (by decide)).trans h.controlBase,(frame 119 (by decide)).trans h.controlWidth,
    (frame 121 (by decide)).trans h.residueDividend,(frame 111 (by decide)).trans h.controlDividend,
    (frame 115 (by decide)).trans h.factorBase,(frame 113 (by decide)).trans h.scratch,
    (frame 123 (by decide)).trans h.workspace⟩

private def InitPersistentFrame (i : ℕ) : Prop := (71 ≤ i ∧ i ≤ 110 ∧ i ≠ 105) ∨ 124 ≤ i

set_option maxHeartbeats 1800000 in
-- Evaluate the fixed natural-register setup, keeping the input degree symbolic.
private theorem initialPersistentNats {F : Type*} (s : State F) (w d : ℕ)
    (r8 : s.naturals 8 = d) (r10 : s.naturals 10 = 2 * w + 2)
    (r11 : s.naturals 11 = w) (r12 : s.naturals 12 = 3 * w + 2) :
    let z := afterControls s persistentSfdInitialControls
    SfdPersistentRegisters z w (d + 1) (w - d) ∧
      z.naturals 49 = 2 * w + 2 + d ∧ z.naturals 50 = 3 * w + 2 ∧ z.naturals 51 = w - d ∧
      (∀ i, InitPersistentFrame i → z.naturals i = s.naturals i) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · constructor <;>
      simp [afterControls,persistentSfdInitialControls,Assignment.apply,nextNat,r8,r10,r11,r12] <;>
      omega
  · simp [afterControls,persistentSfdInitialControls,Assignment.apply,nextNat,r8,r10]
  · simp [afterControls,persistentSfdInitialControls,Assignment.apply,nextNat,r12]
  · simp [afterControls,persistentSfdInitialControls,Assignment.apply,nextNat,r8,r11]
  · intro i hi
    unfold InitPersistentFrame at hi
    simp [afterControls,persistentSfdInitialControls,Assignment.apply,nextNat,
      Function.update_of_ne (show i ≠ 62 by omega),Function.update_of_ne (show i ≠ 63 by omega),
      Function.update_of_ne (show i ≠ 105 by omega),Function.update_of_ne (show i ≠ 120 by omega),
      Function.update_of_ne (show i ≠ 116 by omega),Function.update_of_ne (show i ≠ 118 by omega),
      Function.update_of_ne (show i ≠ 117 by omega),Function.update_of_ne (show i ≠ 119 by omega),
      Function.update_of_ne (show i ≠ 121 by omega),Function.update_of_ne (show i ≠ 111 by omega),
      Function.update_of_ne (show i ≠ 115 by omega),Function.update_of_ne (show i ≠ 113 by omega),
      Function.update_of_ne (show i ≠ 123 by omega),Function.update_of_ne (show i ≠ 49 by omega),
      Function.update_of_ne (show i ≠ 50 by omega),Function.update_of_ne (show i ≠ 51 by omega)]

private theorem secondPersistentNats {F : Type*} (s : State F) (w aw bw : ℕ)
    (r : SfdPersistentRegisters s w aw bw) :
    let z := afterControls s persistentSfdResidueControls
    z.naturals 49 = 0 ∧ z.naturals 50 = 2 * w + 2 ∧ z.naturals 51 = aw ∧
      (∀ i, 56 ≤ i → z.naturals i = s.naturals i) := by
  refine ⟨?_,?_,?_,?_⟩
  · simp [afterControls,persistentSfdResidueControls,Assignment.apply,nextNat]
  · simp [afterControls,persistentSfdResidueControls,Assignment.apply,nextNat,r.zero,r.residueBase]
  · simp [afterControls,persistentSfdResidueControls,Assignment.apply,nextNat,r.zero,r.residueWidth]
  · intro i hi
    simp [afterControls,persistentSfdResidueControls,Assignment.apply,nextNat,
      Function.update_of_ne (show i ≠ 49 by omega),Function.update_of_ne (show i ≠ 50 by omega),
      Function.update_of_ne (show i ≠ 51 by omega)]

private theorem persistentBlockGet (code whole before body after : Program) (entry offset i : ℕ)
    (fetch : ∀ j < 35, code[entry + j]? = whole[j]?)
    (len : whole.length = 35) (layout : whole = before ++ body ++ after)
    (start : before.length = offset) (hi : i < body.length) :
    code[entry + offset + i]? = body[i]? := by
  have bound : offset + i < 35 := by
    rw [layout,List.length_append,List.length_append,start] at len
    omega
  rw [Nat.add_assoc,fetch _ bound,layout,List.append_assoc,
    List.getElem?_append_right (by omega : before.length ≤ offset+i),start,
    Nat.add_sub_cancel_left,List.getElem?_append_left hi]

private theorem persistentCopyNats {F : Type*} {s z : State F} (frame : copyNaturalFrame s z)
    (i : ℕ) (hi : 56 ≤ i) : z.naturals i = s.naturals i :=
  frame i (by omega) (by omega) (by omega) (by omega) (by omega)

structure SfdPersistentInput {F : Type*} [Field F] (s z : State F)
    (entry w aw bw : ℕ) (a b : F[X]) : Prop where
  pc : z.pc = entry + 35
  live : z.status = .running
  registers : SfdPersistentRegisters z w aw bw
  residue : ∀ i < aw, z.fields (2*w+2+i) = a.coeff i
  control : ∀ i < bw, z.fields (3*w+2+i) = b.coeff i
  naturals : ∀ i, (71 ≤ i ∧ i ≤ 110 ∧ i ≠ 105) ∨ 124 ≤ i → z.naturals i = s.naturals i
  fields : ∀ i, 4*w+2 ≤ i → z.fields i = s.fields i
  ops : z.fieldOps = s.fieldOps
  space : z.fieldSpace ≤ max s.fieldSpace (4*w+2)

set_option maxHeartbeats 3600000 in
-- Link the two physical copies and preserve the caller's factor-output frame.
/-- Copy the initial residual and control into the banks used by every peel.
The source buffer for g is reused only after g is safely in its persistent bank. -/
theorem persistentSfdInit_executes {F : Type*} [Field F] [Fintype F]
    (code : Program) (input : Input F) (time entry w d : ℕ) (a b : F[X])
    (dBound : d < w)
    (fetch : ∀ i < 35, code[entry+i]? = (persistentSfdInitCode entry)[i]?)
    (pc : (run code input time).pc = entry) (live : (run code input time).status = .running)
    (r8 : (run code input time).naturals 8 = d)
    (r10 : (run code input time).naturals 10 = 2*w+2)
    (r11 : (run code input time).naturals 11 = w)
    (r12 : (run code input time).naturals 12 = 3*w+2)
    (residue : ∀ i < d+1, (run code input time).fields i = a.coeff i)
    (control : ∀ i < w-d, (run code input time).fields (2*w+2+d+i) = b.coeff i) :
    SfdPersistentInput (run code input time) (run code input (time+persistentSfdInitFuel w d))
      entry w (d+1) (w-d) a b := by
  let A := controlTape persistentSfdInitialControls
  let B := copyBankCode (entry+16)
  let C := controlTape persistentSfdResidueControls
  let D := copyBankCode (entry+27)
  let tape := persistentSfdInitCode entry
  have len : tape.length=35 := rfl
  have eq : tape=A++B++C++D := rfl
  have fa : ∀ i < persistentSfdInitialControls.length, code[entry+i]? = A[i]? := by
    intro i hi
    simpa only [Nat.add_zero] using
      persistentBlockGet code tape [] A (B++C++D) entry 0 i fetch len
        (by simpa only [List.nil_append,List.append_assoc] using eq) rfl hi
  have fb : ∀ i < 8, code[entry+16+i]? = B[i]? := by
    intro i hi
    exact persistentBlockGet code tape A B (C++D) entry 16 i fetch len
      (by simpa only [List.append_assoc] using eq) rfl hi
  have fc : ∀ i < persistentSfdResidueControls.length, code[entry+24+i]? = C[i]? := by
    intro i hi
    exact persistentBlockGet code tape (A++B) C D entry 24 i fetch len
      (by simpa only [List.append_assoc] using eq) rfl hi
  have fd : ∀ i < 8, code[entry+27+i]? = D[i]? := by
    intro i hi
    exact persistentBlockGet code tape (A++B++C) D [] entry 27 i fetch len
      (by simpa only [List.append_nil,List.append_assoc] using eq) rfl hi
  let s := run code input time
  let t1 := time+16
  let t2 := t1+2+6*(w-d)+1
  let t3 := t2+3
  let t4 := t3+2+6*(d+1)+1
  let x := run code input t1
  let y := run code input t2
  let u := run code input t3
  let z := run code input t4
  have first : x = afterControls s persistentSfdInitialControls :=
    controls_on_run code input time entry persistentSfdInitialControls fa pc live
  obtain ⟨xpc,xlive,xf,xo,xroom⟩ := afterControls_frame s persistentSfdInitialControls
  obtain ⟨xreg,x49,x50,x51,xkeep⟩ := initialPersistentNats s w d r8 r10 r11 r12
  rw [← first] at xpc xlive xf xo xroom xreg x49 x50 x51 xkeep
  obtain ⟨ypc,ylive,yo,yroom,ynat,ycopy,yframe⟩ :=
    copyBank_correct fb t1 (2*w+2+d) (3*w+2) (w-d) (Or.inl (by omega))
      (xpc.trans (congrArg (·+16) pc)) (xlive.trans live) x49 x50 x51
  have yPc : y.pc=entry+24 := ypc.trans (by omega)
  have yReg := xreg.move (persistentCopyNats ynat)
  have yFields (i : ℕ) (hi : i < 3*w+2 ∨ 3*w+2+(w-d) ≤ i) : y.fields i=s.fields i :=
    (yframe i hi).trans (congrFun xf i)
  have yControl (i : ℕ) (hi : i < w-d) : y.fields (3*w+2+i)=b.coeff i :=
    (ycopy i hi).trans ((congrFun xf _).trans (control i hi))
  have yRoom : y.fieldSpace ≤ max s.fieldSpace (4*w+2) := by
    have xRoom : (run code input t1).fieldSpace = s.fieldSpace := xroom
    rw [xRoom] at yroom
    exact yroom.trans (max_le_max (le_refl _) (max_le (by omega) (by omega)))
  have second : u = afterControls y persistentSfdResidueControls :=
    controls_on_run code input t2 (entry+24) persistentSfdResidueControls fc yPc ylive
  obtain ⟨upc,ulive,uf,uo,uroom⟩ := afterControls_frame y persistentSfdResidueControls
  obtain ⟨u49,u50,u51,unat⟩ := secondPersistentNats y w (d+1) (w-d) yReg
  rw [← second] at upc ulive uf uo uroom u49 u50 u51 unat
  have uPc : u.pc = entry+27 := upc.trans (congrArg (·+3) yPc)
  obtain ⟨zpc,zlive,zo,zroom,znat,zcopy,zframe⟩ :=
    copyBank_correct fd t3 0 (2*w+2) (d+1) (Or.inl (by omega))
      uPc (ulive.trans ylive) u49 u50 u51
  have nats (i : ℕ) (hi : 56 ≤ i) : z.naturals i=y.naturals i :=
    (persistentCopyNats znat i hi).trans (unat i hi)
  have unchanged (i : ℕ) (hi : i < 2*w+2 ∨ 2*w+2+(d+1) ≤ i) : z.fields i=y.fields i :=
    (zframe i hi).trans (congrFun uf i)
  have clock : time+persistentSfdInitFuel w d=t4 := by
    simp only [persistentSfdInitFuel,t4,t3,t2,t1,Nat.add_assoc]
  rw [clock]
  have phaseNats := yReg.move nats
  refine ⟨zpc.trans (by omega),zlive,phaseNats,?_,?_,?_,?_,zo.trans (uo.trans (yo.trans xo)),?_⟩
  · intro i hi
    have copy := zcopy i hi
    rw [Nat.zero_add] at copy
    exact copy.trans ((congrFun uf _).trans ((yFields i (Or.inl (by omega))).trans (residue i hi)))
  · intro i hi
    exact (unchanged _ (Or.inr (by omega))).trans (yControl i hi)
  · intro i hi
    have hp : 56 ≤ i := by
      change InitPersistentFrame i at hi
      unfold InitPersistentFrame at hi
      omega
    exact (nats i hp).trans ((persistentCopyNats ynat i hp).trans (xkeep i hi))
  · intro i hi
    exact (unchanged i (Or.inr (by omega))).trans (yFields i (Or.inr (by omega)))
  · have uRoom : (run code input t3).fieldSpace = y.fieldSpace := uroom
    rw [uRoom] at zroom
    exact zroom.trans (max_le yRoom ((max_le (by omega) (by omega) :
      max (0+(d+1)) (2*w+2+(d+1)) ≤ 4*w+2).trans (le_max_right _ _)))

set_option maxHeartbeats 900000 in
-- Identify the occupied widths of the initial Euclidean result and exact quotient.
/-- The first source inner-loop entry is now ready at the canonical persistent
layout, with the original exact quotient serving as g and the retained gcd
serving as f/g. -/
theorem ExactSfdInputDivision.persistentReady {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (code : Program) (input : Input F) (time entry n : ℕ) (f : F[X]) (s : State F)
    (out : ExactSfdInputDivision s (run code input time) entry n f)
    (mono : f.Monic) (nonzero : f.derivative ≠ 0) (degree : f.natDegree = n)
    (fetch : ∀ i < 35, code[entry+i]? = (persistentSfdInitCode entry)[i]?) :
    let h := gcd f f.derivative
    let g := f /ₘ h
    let w := n + 1
    SfdPersistentInput (run code input time)
      (run code input (time+persistentSfdInitFuel w h.natDegree)) entry
      w (h.natDegree+1) (g.natDegree+1) h g := by
  let h := gcd f f.derivative
  let g := f /ₘ h
  let w := n+1
  obtain ⟨hm,gm,control,update,pos,ds⟩ := out.firstPeel mono nonzero
  have sum : h.natDegree + g.natDegree = n := ds.trans degree
  have widthEq : w-h.natDegree = g.natDegree+1 := by dsimp [w]; omega
  have r10 : (run code input time).naturals 10 = 2*w+2 := out.dividendBase.trans (by dsimp [w]; omega)
  have r12 : (run code input time).naturals 12 = 3*w+2 := out.scratchCell.trans (by dsimp [w]; omega)
  have handoff := persistentSfdInit_executes code input time entry w h.natDegree h g
    (by dsimp [w]; omega) fetch out.pc out.live out.factorDegree r10 out.dividendWidth r12
    (fun i hi => out.factor i (by omega)) (fun i hi => by
      have bank := out.quotient i hi
      rwa [show 2*n+4+((gcd f f.derivative).natDegree+i)=2*w+2+h.natDegree+i by
        simp [w,h]; omega] at bank)
  change SfdPersistentInput (run code input time)
    (run code input (time+persistentSfdInitFuel w h.natDegree)) entry
      w (h.natDegree+1) (g.natDegree+1) h g
  exact widthEq ▸ handoff

end ANTLocal.Ch20.SquarefreeKernels
end

@[expose] public section
namespace ANTLocal.Ch20.SquarefreeKernels

open Polynomial ANTLocal.Computation.FieldRAM ANTLocal.Ch17.DenseBezout
open ANTLocal.Ch20.DistinctDegree

attribute [local irreducible] run

set_option maxHeartbeats 1600000 in
-- Link the populated continuation through the first exact-division clock.
/-- Execute the nonzero-derivative prelude through the first canonical inner
state. The suffix starts at the fixed offset 159 on the caller's tape. -/
theorem sfdInitialPersistent_withFrame {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (initial continuation : Program) (input : Input F) (time rootEntry n : ℕ)
    (f : F[X]) (degree : f.natDegree = n) (mono : f.Monic) (nonzero : f.derivative ≠ 0) :
    let entry := initial.length
    let beforeGcd := initial ++ saveSfdCode entry
    let resume := entry + 124
    let afterGcd := sfdQuotientCode (beforeGcd.length + 82) resume ++
      (persistentSfdInitCode resume ++ continuation)
    let code := beforeGcd ++ packedDerivativeGcdBody beforeGcd.length rootEntry ++ afterGcd
    let start := run code input time
    start.pc = entry → start.status = .running → start.naturals 60 = n →
    (∀ i ≤ n, start.fields i = f.coeff i) →
    ∃ clock : ℕ, time ≤ clock ∧
      let h := gcd f f.derivative
      let g := f /ₘ h
      let w := n + 1
      let cut := run code input clock
      let endState := run code input (clock + persistentSfdInitFuel w h.natDegree)
      SfdPersistentInput cut endState resume w (h.natDegree + 1) (g.natDegree + 1) h g ∧
      endState.pc = entry + 159 ∧
      endState.fieldOps ≤ start.fieldOps + 2 * n + (n - width f.derivative) + 1 +
        ((2 * (n + 1) + 4) * (2 * (n + 1)) + (n + 1) + 1) + (n + 1) +
        2 * h.natDegree * (n + 1 - h.natDegree) ∧
      endState.fieldSpace ≤ max start.fieldSpace (4 * n + 6) ∧
      (∀ i, (71 ≤ i ∧ i ≤ 110 ∧ i ≠ 105) ∨ 124 ≤ i → endState.naturals i = start.naturals i) ∧
      (∀ i, 4 * n + 6 ≤ i → endState.fields i = start.fields i) := by
  intro entry beforeGcd resume afterGcd code start pc live r60 coeffs
  let newPart := persistentSfdInitCode resume
  let body := packedDerivativeGcdBody beforeGcd.length rootEntry
  let quotient := sfdQuotientCode (beforeGcd.length+82) resume
  let before := beforeGcd ++ body ++ quotient
  have preLen : before.length=resume := by
    have a : (saveSfdCode entry).length=15 := rfl
    have b : body.length=82 := rfl
    have c : quotient.length=27 := rfl
    change ( (initial ++ saveSfdCode entry) ++ body ++ quotient ).length = _
    simp only [List.length_append,a,b,c]
    dsimp [entry,resume]
  have listEq : code = before ++ newPart ++ continuation := by
    dsimp [code,afterGcd,body,quotient,before,newPart]
    simp only [List.append_assoc]
  have get : ∀ j < 35, code[resume+j]? = (persistentSfdInitCode resume)[j]? := by
    intro j hj
    rw [listEq,List.append_assoc,List.getElem?_append_right (by omega : before.length≤resume+j),
      preLen,Nat.add_sub_cancel_left,List.getElem?_append_left (show j<newPart.length from hj)]
  obtain ⟨fuel,wRaw,divided,op,room,nats,fields⟩ :=
    sfdInitialQuotient_withFrame initial (newPart ++ continuation) input time rootEntry resume n
      f degree.le nonzero pc live r60 coeffs
  let h := gcd f f.derivative
  let w := n + 1
  let finish := saveSfdFuel n + fuel + normalizePackedFuel wRaw + sfdQuotientFuel n h.natDegree
  let clock := time + saveSfdFuel n + fuel + normalizePackedFuel wRaw + sfdQuotientFuel n h.natDegree
  have timeEq : clock = time + finish := by simp only [clock,finish,Nat.add_assoc]
  have persistent := divided.persistentReady code input clock resume n f _ mono nonzero degree get
  refine ⟨clock,?_,persistent,persistent.pc.trans (by rfl),?_,?_,?_,?_⟩
  · rw [timeEq]
    exact Nat.le_add_right _ _
  · exact persistent.ops.le.trans op
  · exact persistent.space.trans (max_le
      (room.trans (max_le_max_left _ (by omega)))
      ((by omega : 4 * (n + 1) + 2 ≤ 4 * n + 6).trans (le_max_right _ _)))
  · intro i hi
    exact (persistent.naturals i hi).trans (nats i (by omega))
  · intro i hi
    exact (persistent.fields i (by omega)).trans (fields i (by omega))

end ANTLocal.Ch20.SquarefreeKernels
end

@[expose] public section
namespace ANTLocal.Ch20.SquarefreeKernels

open Polynomial ANTLocal.Computation.FieldRAM
open ANTLocal.Ch20.FrobeniusMachine.IPTOuter ANTLocal.Ch20.DistinctDegree

attribute [local irreducible] run

def sfdInitialZeroFuel (n : ℕ) : ℕ :=
  saveSfdFuel n + (8 + 6 * n + 3) + (4 + (5 * n + 1))

structure SfdZeroPrelude {F : Type*} [Field F] (s z : State F)
    (rootEntry n : ℕ) (f : F[X]) : Prop where
  pc : z.pc = rootEntry
  live : z.status = .running
  degree : z.naturals 60 = n
  coefficients : ∀ i ≤ n, z.fields i = f.coeff i
  naturals : ∀ i, 71 ≤ i → z.naturals i = s.naturals i
  fields : ∀ i, 3 * n + 5 ≤ i → z.fields i = s.fields i
  ops : z.fieldOps = s.fieldOps + 3 * n
  space : z.fieldSpace ≤ max s.fieldSpace (3 * n + 5)

private theorem initialZeroSlice (code left block right : Program) (i : ℕ)
    (whole : code = left ++ block ++ right) (hi : i < block.length) :
    code[left.length + i]? = block[i]? := by
  rw [whole,List.append_assoc,List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left,List.getElem?_append_left hi]

set_option maxHeartbeats 1550000 in
-- Connect the saved input and zero-derivative exit through the concrete tape offsets.
/-- The same initial body used by the positive branch reaches the root
continuation when the derivative is zero. The live polynomial remains at
cell zero and the high output registers and coefficient banks are framed. -/
theorem sfdInitialZeroPrelude_executes {F : Type*} [Field F] [Fintype F]
    (initial continuation : Program) (input : Input F) (time rootEntry n : ℕ)
    (f : F[X]) (size : f.natDegree ≤ n) (nonzeroClause : f.derivative = 0) :
    let base := initial.length
    let before := initial ++ saveSfdCode base
    let code := before ++ packedDerivativeGcdBody before.length rootEntry ++ continuation
    let start := run code input time
    start.pc = base → start.status = .running → start.naturals 60 = n →
    (∀ i ≤ n, start.fields i = f.coeff i) →
    SfdZeroPrelude start (run code input (time + sfdInitialZeroFuel n)) rootEntry n f := by
  intro base before code start pc live degree coeffs
  let entry := before.length
  let A := packedDerivativeCode entry (entry + 16)
  let B := derivativeWidthCode (entry + 16) rootEntry (entry + 25)
  let C := compareGcdCode (entry + 25)
  let D := normalizePackedCode (entry + 73)
  have layout : code = before ++ A ++ B ++ C ++ D ++ continuation := by
    dsimp [code,packedDerivativeGcdBody,entry,A,B,C,D]
    simp only [List.append_assoc]
  have copyFetch : ∀ i < 15, code[base + i]? = (saveSfdCode base)[i]? := by
    intro i hi
    exact initialZeroSlice code initial (saveSfdCode base) (A ++ B ++ C ++ D ++ continuation)
      i (by simpa only [before,List.append_assoc] using layout) hi
  have derivativeFetch : ∀ i < 16, code[entry + i]? = A[i]? := by
    intro i hi
    exact initialZeroSlice code before A (B ++ C ++ D ++ continuation) i
      (by simpa only [List.append_assoc] using layout) ((packedDerivativeCode_length _ _).symm ▸ hi)
  have widthFetch : ∀ i < 9, code[entry + 16 + i]? = B[i]? := by
    intro i hi
    have len : (before ++ A).length = entry + 16 := by
      rw [List.length_append,packedDerivativeCode_length]
    simpa only [len] using initialZeroSlice code (before ++ A) B (C ++ D ++ continuation) i
      (by simpa only [List.append_assoc] using layout) hi
  let clock := time + saveSfdFuel n
  have saved := saveSfdCode_executes code input time base n f copyFetch pc live degree coeffs
  have toDerivative : (run code input clock).pc = entry := by
    exact saved.pc.trans (by
      change base + 15 = (initial ++ saveSfdCode base).length
      rw [List.length_append]
      rfl)
  have result := packedDerivative_toRoot_correct code input clock entry (entry + 16)
    rootEntry (entry + 25) n f size nonzeroClause derivativeFetch widthFetch
    toDerivative saved.live saved.degree saved.original
  obtain ⟨outPC,outLive,outDegree,outFields,outFrame,outNats,outOps,outSpace⟩ := result
  have timing : time + sfdInitialZeroFuel n = clock + (8 + 6 * n + 3) + (4 + (5 * n + 1)) := by
    simp only [sfdInitialZeroFuel,clock,Nat.add_assoc]
  rw [timing]
  refine ⟨outPC,outLive,outDegree,outFields,?_,?_,?_,?_⟩
  · intro i hi
    exact (outNats i hi).trans (saved.naturals i hi)
  · intro i hi
    exact (outFrame i (by omega)).trans (saved.untouched i (Or.inr hi))
  · exact outOps.trans (congrArg (· + 3*n) saved.ops)
  · exact outSpace.le.trans (max_le saved.space
      ((by omega : 2*n+4 ≤ 3*n+5).trans (le_max_right _ _)))

end ANTLocal.Ch20.SquarefreeKernels
end

@[expose] public section
namespace ANTLocal.Ch20.SquarefreeKernels

open Polynomial ANTLocal.Computation.FieldRAM ANTLocal.Ch17.DenseBezout
open ANTLocal.Ch17.LongRemainder ANTLocal.Ch20.DistinctDegree
open ANTLocal.Ch20.FrobeniusTestMachine

/-- The monic packed Euclidean result retains the high coefficient cells and
control registers needed for the subsequent squarefree division. -/
structure MonicPackedGcdResult {F : Type*} [Field F] [DecidableEq F] (s z : State F)
    (entry n cost : ℕ) (a b : F[X]) : Prop where
  pc : z.pc = entry + 57
  live : z.status = .running
  width : z.naturals 0 = (gcd a b).natDegree + 1
  widthBound : (gcd a b).natDegree + 1 ≤ n
  monic : (gcd a b).Monic
  coeffs : ∀ j < n, z.fields j = (gcd a b).coeff j
  fieldOps : z.fieldOps ≤ s.fieldOps + cost + n
  fieldSpace : z.fieldSpace ≤ max s.fieldSpace (2 * n + 2)
  fields : ∀ j, 2 * n + 2 ≤ j → z.fields j = s.fields j
  naturals : ∀ j, 55 ≤ j → z.naturals j = s.naturals j

attribute [local irreducible] run

set_option maxHeartbeats 1800000 in
-- Keep the packed polynomials and the running state opaque during normalization.
/-- Scale a raw packed gcd in its original run. The Euclidean operation bound
is transferred directly, with at most one extra operation per occupied slot. -/
theorem monicPackedGcd_finish {F : Type*} [Field F] [DecidableEq F]
    (code : Program) (input : Input F) (time entry n cost : ℕ)
    (s : State F) (a b : F[X]) (nonzero : b ≠ 0)
    (normalFetch : ∀ j < 9,
      code[entry + 48 + j]? = (normalizePackedCode (entry + 48))[j]?)
    (pc : (run code input time).pc = entry + 48)
    (live : (run code input time).status = .running)
    (r0 : (run code input time).naturals 0 = width (packedGcd a b))
    (raw : ∀ j < n, (run code input time).fields j = (packedGcd a b).coeff j)
    (fit : width (packedGcd a b) ≤ n)
    (ops : (run code input time).fieldOps ≤ s.fieldOps + cost)
    (space : (run code input time).fieldSpace ≤ max s.fieldSpace (2 * n + 2))
    (fields : ∀ j, 2 * n + 2 ≤ j → (run code input time).fields j = s.fields j)
    (naturals : ∀ j, 55 ≤ j → (run code input time).naturals j = s.naturals j) :
    MonicPackedGcdResult s (run code input
      (time + normalizePackedFuel (width (packedGcd a b)))) entry n cost a b := by
  let z := run code input time
  let p := packedGcd a b
  let h := gcd a b
  let w := width p
  have algebra := packedFactor_normalizes (a + X) b nonzero
  dsimp only at algebra
  rw [add_sub_cancel_right] at algebra
  have pnonzero : p ≠ 0 := algebra.1
  have normalization : p * C p.leadingCoeff⁻¹ = h := algebra.2.trans (gcd_comm _ _)
  have wEq : w = p.natDegree + 1 := if_neg pnonzero
  have wf : w ≤ n := fit
  have pfit : p.natDegree < n := by omega
  have degree : h.natDegree = p.natDegree :=
    (congrArg Polynomial.natDegree normalization).symm.trans (natDegree_mul_leadingCoeff_self_inv p)
  have pivot : z.fields (w - 1) = p.leadingCoeff := by
    rw [wEq,Nat.add_sub_cancel,raw _ pfit,coeff_natDegree]
  have scaled := normalizePacked_executes code input time (entry + 48) w
    normalFetch pc live r0 (by omega) (pivot ▸ leadingCoeff_ne_zero.mpr pnonzero)
  have hMonic : h.Monic := by
    rw [← normalization]
    exact monic_mul_leadingCoeff_inv pnonzero
  have hw : w = h.natDegree + 1 := wEq.trans (congrArg (· + 1) degree.symm)
  refine ⟨scaled.pc, scaled.running, scaled.width.trans hw, hw.symm.le.trans wf, hMonic, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have coeffEq : h.coeff j = p.coeff j * p.leadingCoeff⁻¹ := by
      rw [← normalization, coeff_mul_C]
    rcases lt_or_ge j w with small | large
    · exact (scaled.scaled j small).trans (by rw [pivot, raw j hj, coeffEq])
    · have pzero : p.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      calc
        _ = z.fields j := scaled.fields j large
        _ = 0 := (raw j hj).trans pzero
        _ = h.coeff j := by rw [coeffEq, pzero, zero_mul]
  · rw [scaled.ops]
    exact Nat.add_le_add ops fit
  · rw [scaled.space]
    exact max_le space (fit.trans ((by omega : n ≤ 2 * n + 2).trans (le_max_right _ _)))
  · intro j hj
    exact (scaled.fields j (fit.trans (by omega))).trans (fields j hj)
  · intro j hj
    exact (scaled.naturals j (by omega) (by omega) (by omega)).trans (naturals j hj)

end ANTLocal.Ch20.SquarefreeKernels
end

@[expose] public section
namespace ANTLocal.Ch20.SquarefreeKernels

open Polynomial ANTLocal.Computation.FieldRAM ANTLocal.Ch17.DenseBezout
open ANTLocal.Ch17.LongRemainder ANTLocal.Ch20.DistinctDegree
open ANTLocal.Ch20.FrobeniusTestMachine

attribute [local irreducible] run

set_option maxHeartbeats 1000000 in
-- Keep the actual tape state and the packed result opaque during composition.
/-- Run the relocated Euclidean comparator directly into monic normalization.
Only the low packed banks and the comparator's control registers are used. -/
theorem linkedMonicPackedGcd_rectangular {F : Type*} [Field F] [DecidableEq F]
    (code : Program) (input : Input F) (time entry n : ℕ) (a b : F[X])
    (nonzero : b ≠ 0) (leftFit : width a ≤ n) (rightFit : width b ≤ n)
    (gcdFetch : ∀ j < 48, code[entry + j]? =
      (denseGcdUnitProgram[j]?).map (comparisonRelocate entry (entry + 48)))
    (normalFetch : ∀ j < 9, code[entry + 48 + j]? = (normalizePackedCode (entry + 48))[j]?)
    (pc : (run code input time).pc = entry) (live : (run code input time).status = .running)
    (r0 : (run code input time).naturals 0 = n)
    (r1 : (run code input time).naturals 1 = width b)
    (left : ∀ j < n, (run code input time).fields j = a.coeff j)
    (right : ∀ j < width b, (run code input time).fields (n + j) = b.coeff j) :
    ∃ fuel : ℕ,
      MonicPackedGcdResult (run code input time) (run code input (time + fuel))
        entry n ((2 * width b + 4) * (width a + width b) + n + 1) a b := by
  obtain ⟨fuel,flag,nextPC,nextStatus,nextFlag,test,ops,space,naturals,fields,
    packedWidth,packed,fit⟩ :=
    linkedGcdUnit_packed_rectangular code input time entry n a b nonzero leftFit rightFit
      gcdFetch pc live r0 r1 left right
  have final := monicPackedGcd_finish code input (time + fuel) entry n _
    (run code input time) a b nonzero normalFetch nextPC nextStatus packedWidth packed
    fit ops space fields (fun j hj => naturals j (by omega))
  refine ⟨fuel + normalizePackedFuel (width (packedGcd a b)), ?_⟩
  simpa only [Nat.add_assoc] using final

end ANTLocal.Ch20.SquarefreeKernels
end

@[expose] public section

namespace ANTLocal.Ch20.SquarefreeKernels

open Polynomial ANTLocal.Computation.FieldRAM

/-- Contract every p-th coefficient in place and take its root by binary
powering. Registers 91–94 hold the output length, p, the inverse Frobenius
exponent and a free two-cell field buffer. The circuit returns at `exit`. -/
def packedRootCode (entry exit : ℕ) : Program :=
  [.natConst 90 0, .natConst 97 0, .natConst 98 1, .natConst 99 2,
   .natAdd 95 94 98, .branchNatLt 90 91 (entry + 6) exit,
   .natMul 100 90 92, .fieldMove 94 100, .fieldConst 95 1, .natAdd 96 93 97,
   .branchNatEq 96 97 (entry + 17) (entry + 11), .natMod 100 96 99,
   .branchNatEq 100 97 (entry + 14) (entry + 13), .fieldMul 95 95 94,
   .fieldMul 94 94 94, .natDiv 96 96 99, .jump (entry + 10),
   .fieldMove 90 95, .natAdd 90 90 98, .jump (entry + 5)]

theorem packedRootCode_length (entry exit : ℕ) : (packedRootCode entry exit).length = 20 := rfl

private noncomputable abbrev rootAdvance {F : Type*} [Field F] (code : Program)
    (s : State F) (k : ℕ) := (step code)^[k] s

private theorem rootAdvance_add {F : Type*} [Field F] (code : Program) (s : State F)
    (m n : ℕ) : rootAdvance code s (m + n) =
      rootAdvance code (rootAdvance code s m) n := by
  rw [Nat.add_comm m n]
  exact Function.iterate_add_apply _ n m s

private structure PackedRootPowerReady {F : Type*} (s : State F)
    (entry b e : ℕ) (x z : F) : Prop where
  pc : s.pc = entry + 10
  live : s.status = .running
  baseAddr : s.naturals 94 = b
  accumulatorAddr : s.naturals 95 = b + 1
  exponent : s.naturals 96 = e
  zero : s.naturals 97 = 0
  two : s.naturals 99 = 2
  base : s.fields b = x
  accumulator : s.fields (b + 1) = z
  space : b + 2 ≤ s.fieldSpace

private def PowerNatFrame {F : Type*} (s t : State F) : Prop :=
  ∀ j, j ≠ 96 → j ≠ 100 → t.naturals j = s.naturals j

private def PowerFieldFrame {F : Type*} (s t : State F) (b : ℕ) : Prop :=
  ∀ j, j ≠ b → j ≠ b + 1 → t.fields j = s.fields j

private structure PackedRootPowerDone {F : Type*} (start t : State F)
    (entry b : ℕ) (a : F) (bound : ℕ) : Prop where
  pc : t.pc = entry + 17
  live : t.status = .running
  baseAddr : t.naturals 94 = b
  accumulatorAddr : t.naturals 95 = b + 1
  output : t.fields (b + 1) = a
  charge : t.fieldOps ≤ start.fieldOps + bound
  space : t.fieldSpace = start.fieldSpace
  natFrame : PowerNatFrame start t
  fieldFrame : PowerFieldFrame start t b

set_option maxHeartbeats 1500000 in
private theorem packed_root_power_round {F : Type*} [Field F]
    (code : Program) (s : State F) (entry exit b e : ℕ) (x z : F)
    (fetch : ∀ j < 20, code[entry + j]? = (packedRootCode entry exit)[j]?)
    (h : PackedRootPowerReady s entry b e x z) (he : e ≠ 0) :
    let ticks := if e % 2 = 0 then 6 else 7
    let t := rootAdvance code s ticks
    PackedRootPowerReady t entry b (e / 2) (x * x) (if e % 2 = 0 then z else z * x) ∧
      t.fieldOps ≤ s.fieldOps + 2 ∧ t.fieldSpace = s.fieldSpace ∧
      PowerNatFrame s t ∧ PowerFieldFrame s t b := by
  classical
  obtain ⟨pc, live, bn, an, en, zz, tw, xb, za, space⟩ := h
  have f10 : code[entry + 10]? = some (.branchNatEq 96 97 (entry + 17) (entry + 11)) :=
    fetch 10 (by decide)
  have f11 : code[entry + 11]? = some (.natMod 100 96 99) := fetch 11 (by decide)
  have f12 : code[entry + 12]? = some (.branchNatEq 100 97 (entry + 14) (entry + 13)) :=
    fetch 12 (by decide)
  have f13 : code[entry + 13]? = some (.fieldMul 95 95 94) := fetch 13 (by decide)
  have f14 : code[entry + 14]? = some (.fieldMul 94 94 94) := fetch 14 (by decide)
  have f15 : code[entry + 15]? = some (.natDiv 96 96 99) := fetch 15 (by decide)
  have f16 : code[entry + 16]? = some (.jump (entry + 10)) := fetch 16 (by decide)
  let v := rootAdvance code s 3
  have v_eq : v =
      { s with
        pc := if e % 2 = 0 then entry + 14 else entry + 13
        naturals := Function.update s.naturals 100 (e % 2) } := by
    simp [v, rootAdvance, Function.iterate_succ_apply, step, nextNat, pc, live, f10, f11, f12,
      he, en, zz, tw, Nat.add_assoc]
  let u := { v with
    pc := entry + 14
    fields := if e % 2 = 0 then s.fields else Function.update s.fields (b + 1) (z * x)
    fieldOps := if e % 2 = 0 then s.fieldOps else s.fieldOps + 1 }
  have u_run : rootAdvance code v (if e % 2 = 0 then 0 else 1) = u := by
    by_cases even : e % 2 = 0
    · simp [u, v_eq, even, rootAdvance]
    · have w1 : b + 1 ≤ s.fieldSpace := by omega
      simp [u, v_eq, even, rootAdvance, step, nextField, touch, f13, live, bn, an, xb, za,
        max_eq_left w1, max_eq_left space, Nat.add_assoc]
  have uu :
      u.pc = entry + 14 ∧ u.status = .running ∧
      u.naturals = Function.update s.naturals 100 (e % 2) ∧
      u.fields = (if e % 2 = 0 then s.fields else Function.update s.fields (b + 1) (z * x)) ∧
      u.fieldOps = (if e % 2 = 0 then s.fieldOps else s.fieldOps + 1) ∧
      u.fieldSpace = s.fieldSpace := by simp [u, v_eq, live]
  obtain ⟨up, ul, un, uf, uo, uw⟩ := uu
  let t := rootAdvance code u 3
  have w1 : b + 1 ≤ s.fieldSpace := by omega
  have bu : u.fields b = x := by
    have ne : b ≠ b + 1 := by omega
    rw [uf]
    split <;> simp [xb, Function.update_of_ne ne]
  have tu :
      t.pc = entry + 10 ∧ t.status = .running ∧
      t.naturals = Function.update (Function.update s.naturals 100 (e % 2)) 96 (e / 2) ∧
      t.fields = Function.update u.fields b (x * x) ∧
      t.fieldOps = u.fieldOps + 1 ∧ t.fieldSpace = s.fieldSpace := by
    simp [t, rootAdvance, Function.iterate_succ_apply, step, nextField, nextNat, touch,
      up, ul, f14, f15, f16, un, uw, bn, bu, en, tw, max_eq_left w1, Nat.add_assoc]
  have advance :
      rootAdvance code s (if e % 2 = 0 then 6 else 7) = t := by
    rw [show (if e % 2 = 0 then 6 else 7) = 3 + (if e % 2 = 0 then 0 else 1) + 3 by
      split <;> decide, rootAdvance_add, rootAdvance_add, u_run]
  dsimp only
  rw [advance]
  obtain ⟨tp, tl, tn, tf, tc, ts⟩ := tu
  refine ⟨⟨tp, tl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega⟩, ?_, ts, ?_, ?_⟩
  · simp [tn, bn]
  · simp [tn, an]
  · simp [tn]
  · simp [tn, zz]
  · simp [tn, tw]
  · simp [tf]
  · have ne : b + 1 ≠ b := by omega
    rw [tf, Function.update_of_ne ne, uf]
    split <;> simp [za]
  · rw [tc, uo]
    split <;> omega
  · intro j j96 j100
    simp [tn, Function.update_of_ne j96, Function.update_of_ne j100]
  · intro j jb ja
    rw [tf, Function.update_of_ne jb, uf]
    split <;> simp [Function.update_of_ne ja]

set_option maxHeartbeats 1000000 in
private theorem packed_root_power_loop {F : Type*} [Field F]
    (code : Program) (entry exit b e : ℕ)
    (fetch : ∀ j < 20, code[entry + j]? = (packedRootCode entry exit)[j]?)
    (s : State F) (x z : F) (h : PackedRootPowerReady s entry b e x z) :
    ∃ k ≤ 7 * e.size + 1,
      PackedRootPowerDone s (rootAdvance code s k) entry b (z * x ^ e) (2 * e.size) := by
  classical
  induction e using Nat.strong_induction_on generalizing s x z with
  | h e ih =>
    by_cases he : e = 0
    · subst e
      have f10 : code[entry + 10]? = some (.branchNatEq 96 97 (entry + 17) (entry + 11)) :=
        fetch 10 (by decide)
      refine ⟨1, by simp, ?_⟩
      obtain ⟨pc, live, bn, an, en, zz, tw, xb, za, space⟩ := h
      constructor <;> simp [rootAdvance, step, pc, live, f10, en, zz, bn, an, za, PowerNatFrame,
        PowerFieldFrame]
    · let k := if e % 2 = 0 then 6 else 7
      let t := rootAdvance code s k
      let z' := if e % 2 = 0 then z else z * x
      obtain ⟨ready, count, space, nf, ff⟩ := packed_root_power_round code s entry exit b e x z fetch h he
      have size : e.size = (e / 2).size + 1 := by
        have hn : Nat.bit e.bodd e.div2 ≠ 0 := by simpa using he
        calc
          e.size = (Nat.bit e.bodd e.div2).size := congrArg Nat.size (Nat.bit_bodd_div2 e).symm
          _ = _ := Nat.size_bit hn
      have result_eq : z' * (x * x) ^ (e / 2) = z * x ^ e := by
        rw [← sq, ← pow_mul]
        by_cases even : e % 2 = 0
        · have hmul : 2 * (e / 2) = e := by omega
          simp [z', even, hmul]
        · have hexp : e = 2 * (e / 2) + 1 := by omega
          rw [show x ^ e = x ^ (2 * (e / 2)) * x by
            conv_lhs => rw [hexp, pow_succ], show z' = z * x by simp [z', even]]
          ring
      obtain ⟨j, hj, finished⟩ := ih (e / 2) (by omega) t (x * x) z' ready
      have kmax : k ≤ 7 := by dsimp [k]; split <;> decide
      refine ⟨k + j, by omega, ?_⟩
      rw [rootAdvance_add, ← result_eq]
      refine ⟨finished.pc, finished.live, finished.baseAddr, finished.accumulatorAddr,
        finished.output, ?_, finished.space.trans space, ?_, ?_⟩
      · have hc := finished.charge
        change t.fieldOps ≤ s.fieldOps + 2 at count
        change (rootAdvance code t j).fieldOps ≤ s.fieldOps + 2 * e.size
        omega
      · intro a h96 h100
        exact (finished.natFrame a h96 h100).trans (nf a h96 h100)
      · intro a hb ha
        exact (finished.fieldFrame a hb ha).trans (ff a hb ha)

private structure PackedRootReady {F : Type*} (s : State F)
    (entry m p exp base i : ℕ) : Prop where
  pc : s.pc = entry + 5
  live : s.status = .running
  index : s.naturals 90 = i
  width : s.naturals 91 = m
  stride : s.naturals 92 = p
  fixedExp : s.naturals 93 = exp
  baseAddr : s.naturals 94 = base
  accumAddr : s.naturals 95 = base + 1
  zero : s.naturals 97 = 0
  one : s.naturals 98 = 1
  two : s.naturals 99 = 2
  space : base + 2 ≤ s.fieldSpace

private def RootNatFrame {F : Type*} (s t : State F) : Prop :=
  ∀ j, j < 90 ∨ (91 ≤ j ∧ j ≤ 94) ∨ 100 < j → t.naturals j = s.naturals j

set_option maxHeartbeats 2100000 in
private theorem packed_root_coefficient {F : Type*} [Field F] (code : Program)
    (s : State F) (entry exit m p exp base i : ℕ) (hi : i < m)
    (bounds : i < base ∧ i * p < base)
    (fetch : ∀ j < 20, code[entry + j]? = (packedRootCode entry exit)[j]?)
    (h : PackedRootReady s entry m p exp base i) :
    ∃ k ≤ 7 * exp.size + 9,
      let t := rootAdvance code s k
      PackedRootReady t entry m p exp base (i + 1) ∧
        t.fields i = s.fields (i * p) ^ exp ∧
        (∀ j, j ≠ i → j ≠ base → j ≠ base + 1 → t.fields j = s.fields j) ∧
        t.fieldOps ≤ s.fieldOps + 2 * exp.size ∧ t.fieldSpace = s.fieldSpace ∧
        RootNatFrame s t := by
  classical
  obtain ⟨pc, live, ri, rm, rp, re, rb, ra, rz, ro, rt, space⟩ := h
  have f5 : code[entry + 5]? = some (.branchNatLt 90 91 (entry + 6) exit) := fetch 5 (by decide)
  have f6 : code[entry + 6]? = some (.natMul 100 90 92) := fetch 6 (by decide)
  have f7 : code[entry + 7]? = some (.fieldMove 94 100) := fetch 7 (by decide)
  have f8 : code[entry + 8]? = some (.fieldConst 95 1) := fetch 8 (by decide)
  have f9 : code[entry + 9]? = some (.natAdd 96 93 97) := fetch 9 (by decide)
  have f17 : code[entry + 17]? = some (.fieldMove 90 95) := fetch 17 (by decide)
  have f18 : code[entry + 18]? = some (.natAdd 90 90 98) := fetch 18 (by decide)
  have f19 : code[entry + 19]? = some (.jump (entry + 5)) := fetch 19 (by decide)
  have b1 : base + 1 ≤ s.fieldSpace := by omega
  have bp : i * p + 1 ≤ s.fieldSpace := by omega
  have bi : i + 1 ≤ s.fieldSpace := by omega
  let u := rootAdvance code s 5
  have u_eq : u =
      {s with
        pc := entry + 10
        naturals := Function.update (Function.update s.naturals 100 (i * p)) 96 exp
        fields := Function.update (Function.update s.fields base (s.fields (i * p))) (base + 1) 1 } := by
    simp [u, rootAdvance, Function.iterate_succ_apply, step, nextNat, nextField, touch,
      pc, live, f5, f6, f7, f8, f9, hi, ri, rm, rp, re, rb, ra, rz,
      Nat.add_assoc, max_eq_left b1, max_eq_left bp, max_eq_left space]
  have un (j : ℕ) (j96 : j ≠ 96) (j100 : j ≠ 100) : u.naturals j = s.naturals j := by
    simp [u_eq, Function.update_of_ne j96, Function.update_of_ne j100]
  have uf : PowerFieldFrame s u base := by
    intro j jb ja
    simp [u_eq, Function.update_of_ne jb, Function.update_of_ne ja]
  have u_ready : PackedRootPowerReady u entry base exp (s.fields (i * p)) 1 := by
    have ne : base ≠ base + 1 := by omega
    constructor <;> simp [u_eq, live, rb, ra, rz, rt, space, Function.update_of_ne ne]
  obtain ⟨k, hks, pow⟩ := packed_root_power_loop code entry exit base exp fetch u
    (s.fields (i * p)) 1 u_ready
  let v := rootAdvance code u k
  have old_n (j : ℕ) (j96 : j ≠ 96) (j100 : j ≠ 100) : v.naturals j = s.naturals j :=
    (pow.natFrame j j96 j100).trans (un j j96 j100)
  have old_f : PowerFieldFrame s v base := by
    intro j jb ja
    exact (pow.fieldFrame j jb ja).trans (uf j jb ja)
  have vo : v.fields (base + 1) = s.fields (i * p) ^ exp := by
    simpa using pow.output
  have vp : v.pc = entry + 17 := pow.pc
  have vl : v.status = .running := pow.live
  have va : v.naturals 95 = base + 1 := pow.accumulatorAddr
  have vs : v.fieldSpace = s.fieldSpace := by
    calc
      v.fieldSpace = u.fieldSpace := pow.space
      _ = s.fieldSpace := by rw [u_eq]
  have vi : v.naturals 90 = i := (old_n 90 (by decide) (by decide)).trans ri
  have v1 : v.naturals 98 = 1 := (old_n 98 (by decide) (by decide)).trans ro
  let t := rootAdvance code v 3
  have t_eq : t = {v with
      pc := entry + 5
      naturals := Function.update v.naturals 90 (i + 1)
      fields := Function.update v.fields i (s.fields (i * p) ^ exp)} := by
    have vw1 : base + 2 ≤ v.fieldSpace := by omega
    have vwi : i + 1 ≤ v.fieldSpace := by omega
    simp [t, rootAdvance, Function.iterate_succ_apply, step, nextNat, nextField, touch,
      vp, vl, f17, f18, f19, vi, v1, va, vo, Nat.add_assoc, max_eq_left vw1, max_eq_left vwi]
  have tn (j : ℕ) (j90 : j ≠ 90) (j96 : j ≠ 96) (j100 : j ≠ 100) :
      t.naturals j = s.naturals j := by
    simp [t_eq, Function.update_of_ne j90, old_n j j96 j100]
  have count : t.fieldOps ≤ s.fieldOps + 2 * exp.size := by
    simpa [t_eq, v, u_eq] using pow.charge
  refine ⟨5 + k + 3, by omega, ?_⟩
  rw [rootAdvance_add, rootAdvance_add]
  change PackedRootReady t entry m p exp base (i + 1) ∧
    t.fields i = s.fields (i * p) ^ exp ∧
    (∀ j, j ≠ i → j ≠ base → j ≠ base + 1 → t.fields j = s.fields j) ∧
    t.fieldOps ≤ s.fieldOps + 2 * exp.size ∧ t.fieldSpace = s.fieldSpace ∧ RootNatFrame s t
  refine ⟨⟨by simp [t_eq], by simp [t_eq, vl], by simp [t_eq], ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, by simpa [t_eq, vs] using space⟩, by simp [t_eq], ?_, count, by simp [t_eq, vs], ?_⟩
  · rw [tn 91 (by decide) (by decide) (by decide), rm]
  · rw [tn 92 (by decide) (by decide) (by decide), rp]
  · rw [tn 93 (by decide) (by decide) (by decide), re]
  · rw [tn 94 (by decide) (by decide) (by decide), rb]
  · rw [tn 95 (by decide) (by decide) (by decide), ra]
  · rw [tn 97 (by decide) (by decide) (by decide), rz]
  · rw [tn 98 (by decide) (by decide) (by decide), ro]
  · rw [tn 99 (by decide) (by decide) (by decide), rt]
  · intro j ji jb ja
    simp [t_eq, Function.update_of_ne ji, old_f j jb ja]
  · intro j hj
    exact tn j (by omega) (by omega) (by omega)

private structure PackedRootDone {F : Type*} [Field F] (s t : State F)
    (exit m p exp base charge : ℕ) (raw : ℕ → F) : Prop where
  pc : t.pc = exit
  live : t.status = .running
  converted : ∀ j < m, t.fields j = raw (j * p) ^ exp
  preserved : ∀ j, m ≤ j → j ≠ base → j ≠ base + 1 → t.fields j = raw j
  chargeBound : t.fieldOps ≤ s.fieldOps + charge
  space : t.fieldSpace = s.fieldSpace
  natFrame : RootNatFrame s t

private theorem packed_root_loop {F : Type*} [Field F] (code : Program)
    (entry exit m p exp base : ℕ) (raw : ℕ → F) (p0 : 0 < p)
    (bounds : ∀ i < m, i * p < base)
    (fetch : ∀ j < 20, code[entry + j]? = (packedRootCode entry exit)[j]?)
    (k : ℕ) (s : State F) (i : ℕ) (sum : i + k = m)
    (h : PackedRootReady s entry m p exp base i)
    (before : ∀ j < i, s.fields j = raw (j * p) ^ exp)
    (after : ∀ j, i ≤ j → j ≠ base → j ≠ base + 1 → s.fields j = raw j) :
    ∃ fuel ≤ k * (7 * exp.size + 9) + 1,
      PackedRootDone s (rootAdvance code s fuel) exit m p exp base (k * (2 * exp.size)) raw := by
  induction k generalizing s i with
  | zero =>
    have eq : i = m := by omega
    subst i
    have f5 : code[entry + 5]? = some (.branchNatLt 90 91 (entry + 6) exit) := fetch 5 (by decide)
    refine ⟨1, by simp, ?_⟩
    have run : rootAdvance code s 1 = {s with pc := exit} := by
      simp [rootAdvance, step, h.live, h.pc, f5, h.index, h.width]
    rw [run]
    exact ⟨rfl, h.live, before, after, by simp, rfl, fun _ _ => rfl⟩
  | succ k ih =>
    have hi : i < m := by omega
    have hmul : i ≤ i * p := by simpa using Nat.mul_le_mul_left i p0
    have hib : i * p < base := bounds i hi
    obtain ⟨ticks, tickBound, tready, tval, tframe, tops, tspace, tn⟩ :=
      packed_root_coefficient code s entry exit m p exp base i hi ⟨by omega, hib⟩ fetch h
    let t := rootAdvance code s ticks
    change PackedRootReady t entry m p exp base (i + 1) at tready
    change t.fields i = s.fields (i * p) ^ exp at tval
    change t.fieldOps ≤ s.fieldOps + 2 * exp.size at tops
    have before_t (j : ℕ) (hj : j < i + 1) : t.fields j = raw (j * p) ^ exp := by
      by_cases eq : j = i
      · subst j
        rw [tval, after (i * p) hmul (by omega) (by omega)]
      · have jlt : j < i := by omega
        exact (tframe j eq (by omega) (by omega)).trans (before j jlt)
    have after_t (j : ℕ) (hj : i + 1 ≤ j) (jb : j ≠ base) (ja : j ≠ base + 1) :
        t.fields j = raw j := (tframe j (by omega) jb ja).trans (after j (by omega) jb ja)
    obtain ⟨last, lastBound, done⟩ := ih t (i + 1) (by omega) tready before_t after_t
    refine ⟨ticks + last, ?_, ?_⟩
    · rw [Nat.succ_mul]
      omega
    · rw [rootAdvance_add]
      refine ⟨done.pc, done.live, done.converted, done.preserved, ?_, done.space.trans tspace, ?_⟩
      · rw [Nat.succ_mul]
        have endCost := done.chargeBound
        change (rootAdvance code t last).fieldOps ≤
          s.fieldOps + (k * (2 * exp.size) + 2 * exp.size)
        omega
      · intro j hj
        exact (done.natFrame j hj).trans (tn j hj)

private theorem rootRun_add {F : Type*} [Field F] (code : Program) (input : Input F)
    (time fuel : ℕ) :
    run code input (time + fuel) = rootAdvance code (run code input time) fuel := by
  induction fuel with
  | zero => rfl
  | succ k ih =>
    rw [show time + (k + 1) = (time + k) + 1 by omega, run, ih]
    exact (Function.iterate_succ_apply' ..).symm

/-- A relocatable characteristic-root sweep. The program reads only the
stride-p source coefficients, writes the rooted dense prefix, and uses only
two preallocated scratch field cells. Both bounds are on the same actual run. -/
theorem packedRootCode_state_correct {F : Type*} [Field F]
    (code : Program) (s : State F) (entry exit m p exp base : ℕ) (p0 : 0 < p)
    (bounds : ∀ i < m, i * p < base)
    (fetch : ∀ j < 20, code[entry + j]? = (packedRootCode entry exit)[j]?) :
    s.pc = entry → s.status = .running → s.naturals 91 = m → s.naturals 92 = p →
    s.naturals 93 = exp → s.naturals 94 = base → base + 2 ≤ s.fieldSpace →
    ∃ fuel ≤ m * (7 * exp.size + 9) + 6,
      let t := (step code)^[fuel] s
      t.pc = exit ∧ t.status = .running ∧
      (∀ j < m, t.fields j = s.fields (j * p) ^ exp) ∧
      (∀ j, m ≤ j → j ≠ base → j ≠ base + 1 → t.fields j = s.fields j) ∧
      t.fieldOps ≤ s.fieldOps + 2 * m * exp.size ∧ t.fieldSpace = s.fieldSpace ∧
      (∀ j, j < 90 ∨ (91 ≤ j ∧ j ≤ 94) ∨ 100 < j → t.naturals j = s.naturals j) := by
  intro pc live rm rp re rb space
  have f0 : code[entry]? = some (.natConst 90 0) := by simpa [packedRootCode] using fetch 0 (by decide)
  have f1 : code[entry + 1]? = some (.natConst 97 0) := fetch 1 (by decide)
  have f2 : code[entry + 2]? = some (.natConst 98 1) := fetch 2 (by decide)
  have f3 : code[entry + 3]? = some (.natConst 99 2) := fetch 3 (by decide)
  have f4 : code[entry + 4]? = some (.natAdd 95 94 98) := fetch 4 (by decide)
  let v := rootAdvance code s 5
  have veq : v =
      {s with
        pc := entry + 5
        naturals := Function.update (Function.update (Function.update (Function.update
          (Function.update s.naturals 90 0) 97 0) 98 1) 99 2) 95 (base + 1)} := by
    simp [v, rootAdvance, Function.iterate_succ_apply, step, nextNat,
      pc, live, f0, f1, f2, f3, f4, rb, Nat.add_assoc]
  have ready : PackedRootReady v entry m p exp base 0 := by
    constructor <;> simp [veq, live, rm, rp, re, rb, space]
  obtain ⟨fuel, fuelBound, h⟩ := packed_root_loop code entry exit m p exp base s.fields p0
    bounds fetch m v 0 (Nat.zero_add _) ready (by omega) (by intro j _ _ _; simp [veq])
  refine ⟨5 + fuel, by omega, ?_⟩
  dsimp only
  have flow : (step code)^[5 + fuel] s = rootAdvance code v fuel := rootAdvance_add code s 5 fuel
  rw [flow]
  let t := rootAdvance code v fuel
  change t.pc = exit ∧ t.status = .running ∧
    (∀ j < m, t.fields j = s.fields (j * p) ^ exp) ∧
    (∀ j, m ≤ j → j ≠ base → j ≠ base + 1 → t.fields j = s.fields j) ∧
    t.fieldOps ≤ s.fieldOps + 2 * m * exp.size ∧ t.fieldSpace = s.fieldSpace ∧
    (∀ j, j < 90 ∨ (91 ≤ j ∧ j ≤ 94) ∨ 100 < j → t.naturals j = s.naturals j)
  refine ⟨h.pc, h.live, h.converted, h.preserved, ?_, h.space.trans (by rw [veq]), ?_⟩
  · calc
      t.fieldOps ≤ v.fieldOps + m * (2 * exp.size) := h.chargeBound
      _ = s.fieldOps + 2 * m * exp.size := by rw [veq]; ring
  · intro j hj
    refine (h.natFrame j hj).trans ?_
    rw [veq]
    change (Function.update (Function.update (Function.update (Function.update
      (Function.update s.naturals 90 0) 97 0) 98 1) 99 2) 95 (base + 1)) j = s.naturals j
    rw [Function.update_of_ne (by omega : j ≠ 95), Function.update_of_ne (by omega : j ≠ 99),
      Function.update_of_ne (by omega : j ≠ 98), Function.update_of_ne (by omega : j ≠ 97),
      Function.update_of_ne (by omega : j ≠ 90)]


/-- A relocatable characteristic-root sweep. The program reads only the
stride-p source coefficients, writes the rooted dense prefix, and uses only
two preallocated scratch field cells. Both bounds are on the same actual run. -/
theorem packedRootCode_correct {F : Type*} [Field F]
    (code : Program) (input : Input F) (time entry exit m p exp base : ℕ) (p0 : 0 < p)
    (bounds : ∀ i < m, i * p < base)
    (fetch : ∀ j < 20, code[entry + j]? = (packedRootCode entry exit)[j]?) :
    let s := run code input time
    s.pc = entry → s.status = .running → s.naturals 91 = m → s.naturals 92 = p →
    s.naturals 93 = exp → s.naturals 94 = base → base + 2 ≤ s.fieldSpace →
    ∃ fuel ≤ m * (7 * exp.size + 9) + 6,
      let t := run code input (time + fuel)
      t.pc = exit ∧ t.status = .running ∧
      (∀ j < m, t.fields j = s.fields (j * p) ^ exp) ∧
      (∀ j, m ≤ j → j ≠ base → j ≠ base + 1 → t.fields j = s.fields j) ∧
      t.fieldOps ≤ s.fieldOps + 2 * m * exp.size ∧ t.fieldSpace = s.fieldSpace ∧
      (∀ j, j < 90 ∨ (91 ≤ j ∧ j ≤ 94) ∨ 100 < j → t.naturals j = s.naturals j) := by
  intro s pc live rm rp re rb space
  obtain ⟨fuel, bound, facts⟩ :=
    packedRootCode_state_correct code s entry exit m p exp base p0 bounds fetch
      pc live rm rp re rb space
  refine ⟨fuel, bound, ?_⟩
  dsimp only
  rw [rootRun_add]
  exact facts

end ANTLocal.Ch20.SquarefreeKernels
end

@[expose] public section
namespace ANTLocal.Ch20.SquarefreeKernels
open Polynomial

/-- The inverse-Frobenius sweep of all coefficients, including the constant
and leading terms, satisfies the source root-time budget for a nonconstant
polynomial whose degree is a multiple of the characteristic. -/
theorem packedRootCost_le_source (n p w : ℕ) (hp : 0 < p) (hn : 0 < n) (hdiv : p ∣ n) :
    2 * (n / p + 1) * (p ^ (w - 1)).size ≤
      4 * (n ^ 2 + (n * (w - 1) * p.size + p - 1) / p) := by
  let L := (w - 1) * p.size
  have input : 1 ≤ n / p := by
    obtain ⟨c, eq⟩ := hdiv
    rw [eq, Nat.mul_div_cancel_left _ hp]
    by_contra! k
    have z : c = 0 := by omega
    simp [z] at eq
    omega
  have m : n / p + 1 ≤ 2 * (n / p) := by omega
  have q : n / p ≤ n ^ 2 := (Nat.div_le_self _ _).trans (by
    simpa [pow_two] using Nat.mul_le_mul_left n (show 1 ≤ n by omega))
  have cost : (n / p) * L ≤ (n * (w - 1) * p.size + p - 1) / p := by
    apply (Nat.le_div_iff_mul_le hp).2
    calc
      (n / p) * L * p = (n / p * p) * L := by ac_rfl
      _ ≤ n * L := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ ≤ n * (w - 1) * p.size + p - 1 := by
        dsimp [L]
        rw [← Nat.mul_assoc]
        omega
  calc
    _ ≤ 2 * (n / p + 1) * (L + 1) :=
      Nat.mul_le_mul_left _ (size_pow_bound p (w - 1))
    _ ≤ 2 * (2 * (n / p)) * (L + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ m)
    _ = 4 * ((n / p) * L + n / p) := by ring
    _ ≤ _ := by omega

end ANTLocal.Ch20.SquarefreeKernels
end

@[expose] public section
namespace ANTLocal.Ch20.SquarefreeKernels
open Polynomial ANTLocal.Computation.FieldRAM

/-- The exact zero-derivative branch at a relocatable entry. On return the
dense prefix contains the monic characteristic root, and the remaining
polynomial coefficients and caller control registers are untouched. -/
theorem packedRootCode_extracts {F : Type*} [Field F] [Fintype F]
    (code : Program) (input : Input F) (time entry exit p w base : ℕ) (f : F[X])
    (hp : Nat.Prime p) (hw : 0 < w) (hq : Fintype.card F = p ^ w)
    (hm : f.Monic) (hn : 0 < f.natDegree) (hz : f.derivative = 0)
    (scratch : f.natDegree < base)
    (fetch : ∀ j < 20, code[entry + j]? = (packedRootCode entry exit)[j]?) :
    let n := f.natDegree
    let m := n / p + 1
    let s := run code input time
    s.pc = entry → s.status = .running → s.naturals 91 = m → s.naturals 92 = p →
    s.naturals 93 = p ^ (w - 1) → s.naturals 94 = base → base + 2 ≤ s.fieldSpace →
    (∀ j ≤ n, s.fields j = f.coeff j) →
    ∃ (g : F[X]) (fuel : ℕ), g.Monic ∧ 0 < g.natDegree ∧ g.natDegree = n / p ∧
      g ^ p = f ∧ fuel ≤ m * (7 * (p ^ (w - 1)).size + 9) + 6 ∧
      let t := run code input (time + fuel)
      t.pc = exit ∧ t.status = .running ∧
      (∀ j < m, t.fields j = g.coeff j) ∧
      (∀ j, m ≤ j → j ≠ base → j ≠ base + 1 → t.fields j = s.fields j) ∧
      t.fieldOps ≤ s.fieldOps + 2 * m * (p ^ (w - 1)).size ∧
      t.fieldOps ≤ s.fieldOps + 4 * (n ^ 2 + (n * (w - 1) * p.size + p - 1) / p) ∧
      t.fieldSpace = s.fieldSpace ∧
      (∀ j, j < 90 ∨ (91 ≤ j ∧ j ≤ 94) ∨ 100 < j → t.naturals j = s.naturals j) := by
  intro n m s pc live mreg preg ereg breg space packed
  letI : Fact p.Prime := ⟨hp⟩
  letI : CharP F p := charP_of_card_eq_prime_pow hq
  let g := extractedRoot p w f
  obtain ⟨power, coeff⟩ := extractedRoot_correct p w hw hq f hz
  have lc : g.leadingCoeff ^ p = 1 := by rw [← leadingCoeff_pow, power, hm.leadingCoeff]
  have exp : p ^ (w - 1) * p = p ^ w := by rw [← pow_succ, show w - 1 + 1 = w by omega]
  have monic : g.Monic := by
    change g.leadingCoeff = 1
    calc
      g.leadingCoeff = (g.leadingCoeff ^ p) ^ (p ^ (w - 1)) := by
        rw [← pow_mul, Nat.mul_comm, exp, ← hq, FiniteField.pow_card]
      _ = 1 := by simp [lc]
  have deg_mul : n = p * g.natDegree := by
    change f.natDegree = p * g.natDegree
    rw [← power, natDegree_pow, Nat.mul_comm]
  have gcd : n / p = g.natDegree := by rw [deg_mul, Nat.mul_div_cancel_left _ hp.pos]
  have pos_g : 0 < g.natDegree := by
    by_contra! no
    have zero : g.natDegree = 0 := by omega
    rw [zero, mul_zero] at deg_mul
    exact hn.ne' deg_mul
  have stride_bound (j : ℕ) (hj : j < m) : j * p ≤ n := by
    have jle : j ≤ n / p := by exact Nat.lt_succ_iff.mp hj
    exact (Nat.mul_le_mul_right p jle).trans (Nat.div_mul_le_self n p)
  obtain ⟨fuel, fuel_le, ret, active, converted, frame, cost, mem, controls⟩ :=
    packedRootCode_correct code input time entry exit m p (p ^ (w - 1)) base hp.pos
      (fun j hj => (stride_bound j hj).trans_lt scratch) fetch pc live mreg preg ereg breg space
  refine ⟨g, fuel, monic, pos_g, gcd.symm, power, fuel_le, ret, active, ?_, frame,
    cost, ?_, mem, controls⟩
  · intro j hj
    rw [converted j hj, packed (j * p) (stride_bound j hj), coeff j]
  · exact cost.trans (Nat.add_le_add_left (packedRootCost_le_source n p w hp.pos hn ⟨_, deg_mul⟩) _)

end ANTLocal.Ch20.SquarefreeKernels
end

@[expose] public section
namespace ANTLocal.Ch20.SquarefreeKernels

/-- The root sweep charge can be paid from the drop in the potential
`degree / p`. The old outer degree may already have dropped by peeling
before the characteristic root is taken. -/
theorem packedRoot_amortized_charge (n d p e : ℕ) (hp : 2 ≤ p)
    (hd : 0 < d) (drop : p * d ≤ n) :
    2 * (d + 1) * e ≤ 8 * (n / p - d / p) * e := by
  have hp0 : 0 < p := by omega
  have quot : d ≤ n / p := (Nat.le_div_iff_mul_le hp0).2 (by simpa [mul_comm] using drop)
  have half : 2 * (d / p) ≤ d := calc
    2 * (d / p) ≤ p * (d / p) := Nat.mul_le_mul_right _ hp
    _ ≤ d := by simpa [mul_comm] using Nat.div_mul_le_self d p
  apply Nat.mul_le_mul_right
  omega

end ANTLocal.Ch20.SquarefreeKernels
end

@[expose] public section
namespace ANTLocal.Ch20.SquarefreeKernels
open Polynomial ANTLocal.Computation.FieldRAM

def packedRootSetup : Program :=
  [.natDiv 90 60 102, .natAdd 91 90 63, .natAdd 92 102 62, .natConst 90 8,
    .natMul 94 101 90, .natAdd 94 94 90, .natAdd 90 94 63, .fieldConst 90 0]

def packedRootReturn (exit : ℕ) : Program :=
  [.natSub 60 91 63, .natMul 104 102 104, .jump exit]

/-- The characteristic-root branch of SFD, including setup of the contracted
width, allocation of scratch, the coefficient sweep, and the degree and
multiplicity-scale updates. The inverse Frobenius exponent is supplied by
the outer SFD startup. -/
def packedRootBranchCode (entry exit : ℕ) : Program :=
  packedRootSetup ++ packedRootCode (entry + 8) (entry + 28) ++ packedRootReturn exit

theorem packedRootBranchCode_length (entry exit : ℕ) :
    (packedRootBranchCode entry exit).length = 31 := rfl

theorem rootBranchFetch (code : Program) (entry exit : ℕ)
    (fetch : ∀ j < 31, code[entry + j]? = (packedRootBranchCode entry exit)[j]?) :
    ∀ j < 20, code[entry + 8 + j]? = (packedRootCode (entry + 8) (entry + 28))[j]? := by
  intro j hj
  rw [Nat.add_assoc, fetch (8 + j) (by omega), packedRootBranchCode, List.append_assoc,
    List.getElem?_append_right (by change 8 ≤ 8 + j; omega),
    show packedRootSetup.length = 8 from rfl, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simpa only [packedRootCode_length] using hj)]

private noncomputable abbrev branchAdvance {F : Type*} [Field F] (code : Program)
    (s : State F) (k : ℕ) := (step code)^[k] s

private theorem branchRun_add {F : Type*} [Field F] (code : Program) (input : Input F)
    (t k : ℕ) : run code input (t + k) = branchAdvance code (run code input t) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show t + (k + 1) = (t + k) + 1 by omega, run, ih]
    exact (Function.iterate_succ_apply' ..).symm

private theorem branchAdvance_four {F : Type*} [Field F] (code : Program) (s : State F) :
    branchAdvance code s 4 = step code (step code (step code (step code s))) := by
  simp [branchAdvance, Function.iterate_succ_apply]

structure PackedRootSetupDone {F : Type*} (s t : State F)
    (entry n p N : ℕ) : Prop where
  pc : t.pc = entry + 8
  live : t.status = .running
  width : t.naturals 91 = n / p + 1
  stride : t.naturals 92 = p
  scratch : t.naturals 94 = 8 * N + 8
  space : t.fieldSpace = max s.fieldSpace (8 * N + 10)
  cost : t.fieldOps = s.fieldOps
  fields : ∀ j, j ≠ 8 * N + 9 → t.fields j = s.fields j
  naturals : ∀ j, j < 90 ∨ j = 93 ∨ 101 ≤ j → t.naturals j = s.naturals j

set_option maxHeartbeats 700000 in
-- Symbolic execution specializes eight fetched instructions.
theorem rootBranchSetup_correct {F : Type*} [Field F]
    (code : Program) (input : Input F) (time entry exit n p N : ℕ)
    (fetch : ∀ j < 31, code[entry + j]? = (packedRootBranchCode entry exit)[j]?) :
    let base := 8 * N + 8
    let s := run code input time
    let u := run code input (time + 8)
    s.pc = entry → s.status = .running → s.naturals 60 = n →
    s.naturals 62 = 0 → s.naturals 63 = 1 → s.naturals 101 = N → s.naturals 102 = p →
    PackedRootSetupDone s u entry n p N := by
  intro base s u pc live rn rz ro rN rp
  let m := n / p + 1

  have f0 : code[entry]? = some (.natDiv 90 60 102) := by
    change code[entry]? = (packedRootBranchCode entry exit)[0]?
    simpa only [Nat.add_zero] using fetch 0 (by decide)
  have f1 : code[entry + 1]? = some (.natAdd 91 90 63) := fetch 1 (by decide)
  have f2 : code[entry + 2]? = some (.natAdd 92 102 62) := fetch 2 (by decide)
  have f3 : code[entry + 3]? = some (.natConst 90 8) := fetch 3 (by decide)
  have f4 : code[entry + 4]? = some (.natMul 94 101 90) := fetch 4 (by decide)
  have f5 : code[entry + 5]? = some (.natAdd 94 94 90) := fetch 5 (by decide)
  have f6 : code[entry + 6]? = some (.natAdd 90 94 63) := fetch 6 (by decide)
  have f7 : code[entry + 7]? = some (.fieldConst 90 0) := fetch 7 (by decide)
  let first := Function.update (Function.update (Function.update
    (Function.update s.naturals 90 (n / p)) 91 m) 92 p) 90 8
  let s1 := nextNat s 90 (n / p)
  let s2 := nextNat s1 91 m
  let s3 := nextNat s2 92 p
  let s4 := nextNat s3 90 8
  have h1 : step code s = s1 := by
    simp [step, s1, pc, live, f0, rn, rp]
  have h2 : step code s1 = s2 := by
    simp [step, s2, s1, nextNat, pc, live, f1, ro, m]
  have h3 : step code s2 = s3 := by
    simp [step, s3, s2, s1, nextNat, pc, live, f2, rp, rz, Nat.add_assoc]
  have h4 : step code s3 = s4 := by
    simp [step, s4, s3, s2, s1, nextNat, pc, live, f3, Nat.add_assoc]
  let v := branchAdvance code s 4
  have midpoint : v = {s with
      pc := entry + 4
      naturals := first} := by
    change step code (step code (step code (step code s))) = _
    rw [h1, h2, h3, h4]
    simp [s4, s3, s2, s1, nextNat, pc, first, Nat.add_assoc]
  let a := Function.update (Function.update first 94 base) 90 (base + 1)
  let v1 := nextNat v 94 (8 * N)
  let v2 := nextNat v1 94 base
  let v3 := nextNat v2 90 (base + 1)
  let v4 := nextField v3 (base + 1) 0 [] 0
  have h5 : step code v = v1 := by
    simp [step, v1, midpoint, live, f4, first, rN, Nat.mul_comm]
  have h6 : step code v1 = v2 := by
    simp [step, v2, v1, midpoint, nextNat, live, f5, first, base, Nat.add_assoc]
  have h7 : step code v2 = v3 := by
    simp [step, v3, v2, v1, midpoint, nextNat, live, f6, first, ro, Nat.add_assoc]
  have h8 : step code v3 = v4 := by
    simp [step, v4, v3, v2, v1, midpoint, nextNat, live, f7, Nat.add_assoc]
  have setup : u =
      {s with
        pc := entry + 8
        naturals := a
        fields := Function.update s.fields (base + 1) 0
        fieldSpace := max s.fieldSpace (base + 2)} := by
    calc
      u = branchAdvance code s 8 := branchRun_add code input time 8
      _ = branchAdvance code v 4 := Function.iterate_add_apply _ 4 4 s
      _ = step code (step code (step code (step code v))) := branchAdvance_four code v
      _ = v4 := by rw [h5, h6, h7, h8]
      _ = _ := by
        simp [v4, v3, v2, v1, midpoint, nextNat, nextField, touch, a,
          Function.update_idem, Nat.add_assoc]
  refine ⟨by rw [setup], by simpa [setup] using live, ?_, ?_, ?_, ?_, by rw [setup], ?_, ?_⟩
  · simp [setup, a, first, m]
  · simp [setup, a, first]
  · simp [setup, a, first, base]
  · rw [setup]
  · intro j hj
    have ne : j ≠ base + 1 := by exact hj
    simp [setup, Function.update_of_ne ne]
  · intro j hj
    simp only [setup, a, first, Function.update_of_ne (by omega : j ≠ 90),
      Function.update_of_ne (by omega : j ≠ 91), Function.update_of_ne (by omega : j ≠ 92),
      Function.update_of_ne (by omega : j ≠ 94)]

theorem rootBranchReturn_correct {F : Type*} [Field F]
    (code : Program) (input : Input F) (time entry exit d p scale : ℕ)
    (fetch : ∀ j < 31, code[entry + j]? = (packedRootBranchCode entry exit)[j]?) :
    let q := run code input time
    let t := run code input (time + 3)
    q.pc = entry + 28 → q.status = .running →
    q.naturals 91 = d + 1 → q.naturals 63 = 1 →
    q.naturals 102 = p → q.naturals 104 = scale →
    t = { q with
      pc := exit
      naturals := Function.update (Function.update q.naturals 60 d) 104 (p * scale) } := by
  intro q t qpc qlive q91 q63 q102 q104
  have f28 : code[entry + 28]? = some (.natSub 60 91 63) := fetch 28 (by decide)
  have f29 : code[entry + 29]? = some (.natMul 104 102 104) := fetch 29 (by decide)
  have f30 : code[entry + 30]? = some (.jump exit) := fetch 30 (by decide)
  have hp29 : entry + 28 + 1 = entry + 29 := by omega
  have hp30 : entry + 29 + 1 = entry + 30 := by omega
  change run code input (time + 3) = _
  rw [branchRun_add]
  change branchAdvance code q 3 = _
  simp [Function.iterate_succ_apply, step, nextNat, qpc, qlive,
    f28, hp29, f29, hp30, f30, q91, q63, q102, q104]


end ANTLocal.Ch20.SquarefreeKernels
end

@[expose] public section
namespace ANTLocal.Ch20.SquarefreeKernels
open Polynomial ANTLocal.Computation.FieldRAM

private theorem rootState_runAdd {F : Type*} [Field F] (code : Program) (input : Input F)
    (t k : ℕ) : run code input (t + k) = (step code)^[k] (run code input t) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show t + (k + 1) = (t + k) + 1 by omega, run, ih]
    exact (Function.iterate_succ_apply' ..).symm

set_option maxHeartbeats 1500000 in
/-- Complete running-state contract for the real-characteristic-root branch
of SFD. The remainder is rooted in place, the degree is divided by p and the
multiplicity scale is multiplied by p before the outer guard resumes. -/
theorem packedRootBranchCode_extracts {F : Type*} [Field F] [Fintype F]
    (code : Program) (input : Input F) (time entry exit p w N scale : ℕ) (f : F[X])
    (hp : p.Prime) (hw : 0 < w) (hq : Fintype.card F = p ^ w)
    (hm : f.Monic) (hn : 0 < f.natDegree) (hz : f.derivative = 0)
    (hN : f.natDegree ≤ N)
    (fetch : ∀ j < 31, code[entry + j]? = (packedRootBranchCode entry exit)[j]?) :
    let n := f.natDegree
    let base := 8 * N + 8
    let s := run code input time
    s.pc = entry → s.status = .running →
    s.naturals 60 = n → s.naturals 62 = 0 → s.naturals 63 = 1 →
    s.naturals 93 = p ^ (w - 1) → s.naturals 101 = N → s.naturals 102 = p →
    s.naturals 104 = scale → (∀ j ≤ n, s.fields j = f.coeff j) →
    ∃ (g : F[X]) (fuel : ℕ), g.Monic ∧ 0 < g.natDegree ∧ g ^ p = f ∧
      g.natDegree = n / p ∧ fuel ≤ (g.natDegree + 1) * (7 * (p ^ (w - 1)).size + 9) + 17 ∧
      let t := run code input (time + fuel)
      t.pc = exit ∧ t.status = .running ∧ t.naturals 60 = g.natDegree ∧
      t.naturals 104 = p * scale ∧
      (∀ j ≤ g.natDegree, t.fields j = g.coeff j) ∧
      (∀ j, g.natDegree < j → j ≠ base → j ≠ base + 1 → t.fields j = s.fields j) ∧
      t.fieldOps ≤ s.fieldOps + 2 * (g.natDegree + 1) * (p ^ (w - 1)).size ∧
      t.fieldSpace = max s.fieldSpace (base + 2) ∧
      (∀ j, j ≠ 60 → j ≠ 104 → (j < 90 ∨ j = 93 ∨ 101 ≤ j) → t.naturals j = s.naturals j) := by
  intro n base s pc live rn rz ro re rN rp rs fields
  let m := n / p + 1
  have setup := rootBranchSetup_correct code input time entry exit n p N fetch pc live rn
    rz ro rN rp
  generalize hU : run code input (time + 8) = u at setup
  have below : n < base := by dsimp [base]; omega
  have room : base + 2 ≤ u.fieldSpace := by
    calc
      base + 2 ≤ max s.fieldSpace (base + 2) := le_max_right _ _
      _ = u.fieldSpace := setup.space.symm
  have u93 : u.naturals 93 = p ^ (w - 1) := (setup.naturals 93 (by decide)).trans re
  have ucoeff (j : ℕ) (hj : j ≤ n) : u.fields j = f.coeff j := by
    have bound : j < base + 1 := (lt_of_le_of_lt hj below).trans (Nat.lt_succ_self _)
    exact (setup.fields j (Nat.ne_of_lt bound)).trans (fields j hj)
  letI : Fact p.Prime := ⟨hp⟩
  letI : CharP F p := charP_of_card_eq_prime_pow hq
  let g := extractedRoot p w f
  obtain ⟨grow, coeff⟩ := extractedRoot_correct p w hw hq f hz
  have solveDegree : n = p * g.natDegree := by
    show f.natDegree = p * g.natDegree
    rw [← grow, natDegree_pow]
  have gd : g.natDegree = n / p := by
    rw [solveDegree, Nat.mul_div_cancel_left _ hp.pos]
  have gp : 0 < g.natDegree := by
    by_contra! h
    rw [show g.natDegree = 0 by omega, mul_zero] at solveDegree
    exact hn.ne' solveDegree
  have gLead : g.leadingCoeff ^ p = 1 := by rw [← leadingCoeff_pow, grow, hm.leadingCoeff]
  have ep : p * p ^ (w - 1) = p ^ w := by
    rw [Nat.mul_comm, ← pow_succ, Nat.sub_add_cancel hw]
  have gm : g.Monic := by
    show g.leadingCoeff = 1
    calc
      g.leadingCoeff = (g.leadingCoeff ^ p) ^ (p ^ (w - 1)) := by
        rw [← pow_mul, ep, ← hq, FiniteField.pow_card]
      _ = 1 := by rw [gLead, one_pow]
  have upper (j : ℕ) (hj : j < m) : j * p ≤ n :=
    (Nat.mul_le_mul_right p (Nat.lt_succ_iff.mp hj)).trans (Nat.div_mul_le_self n p)
  have bound (j : ℕ) (hj : j < m) : j * p < base := (upper j hj).trans_lt below
  have rootBlock := rootBranchFetch code entry exit fetch
  have core := packedRootCode_state_correct (F := F) code u (entry + 8)
    (entry + 28) m p (p ^ (w - 1)) base hp.pos bound rootBlock
  have ready := core setup.pc setup.live setup.width setup.stride u93 setup.scratch room
  obtain ⟨k, kb, after⟩ := ready
  let q := run code input (time + 8 + k)
  have sameQ : q = (step code)^[k] u := by
    change run code input (time + 8 + k) = _
    rw [rootState_runAdd code input (time + 8) k, hU]
  dsimp only at after
  rw [← sameQ] at after
  obtain ⟨qpc, qlive, vals, keep, charge, qspace, control⟩ := after
  have gfields (j : ℕ) (hj : j < m) :
      (run code input (time + 8 + k)).fields j = g.coeff j := by
    calc
      _ = (u.fields (j * p)) ^ (p ^ (w - 1)) := vals j hj
      _ = (f.coeff (j * p)) ^ (p ^ (w - 1)) := congrArg (fun x : F => x ^ (p ^ (w - 1)))
        (ucoeff (j * p) (upper j hj))
      _ = _ := (coeff j).symm
  have q91 : q.naturals 91 = m := (control 91 (by decide)).trans setup.width
  have q63 : q.naturals 63 = 1 := (control 63 (by decide)).trans ((setup.naturals 63 (by decide)).trans ro)
  have q102 : q.naturals 102 = p := (control 102 (by decide)).trans ((setup.naturals 102 (by decide)).trans rp)
  have q104 : q.naturals 104 = scale := (control 104 (by decide)).trans ((setup.naturals 104 (by decide)).trans rs)
  let t := run code input (time + (8 + k + 3))
  have last : t =
      {q with
        pc := exit
        naturals := Function.update (Function.update q.naturals 60 (n / p)) 104 (p * scale)} := by
    have same : time + (8 + k + 3) = time + 8 + k + 3 := by omega
    change run code input (time + (8 + k + 3)) = _
    rw [same]
    exact rootBranchReturn_correct code input (time + 8 + k) entry exit (n / p)
      p scale fetch qpc qlive q91 q63 q102 q104
  have lastPc : t.pc = exit := congrArg State.pc last
  have lastLive : t.status = q.status := by
    have projected := congrArg State.status last
    exact projected
  have lastFields : t.fields = q.fields := by
    have projected := congrArg State.fields last
    exact projected
  have lastOps : t.fieldOps = q.fieldOps := by
    have projected := congrArg State.fieldOps last
    exact projected
  have lastSpace : t.fieldSpace = q.fieldSpace := by
    have projected := congrArg State.fieldSpace last
    exact projected
  have lastNat : t.naturals =
      Function.update (Function.update q.naturals 60 (n / p)) 104 (p * scale) :=
    congrArg State.naturals last
  have lastDegree : t.naturals 60 = g.natDegree := by
    simp [lastNat, gd]
  have lastScale : t.naturals 104 = p * scale := by simp [lastNat]
  have fbound : 8 + k + 3 ≤ (g.natDegree + 1) * (7 * (p ^ (w - 1)).size + 9) + 17 := by
    rw [gd]
    change k ≤ (n / p + 1) * (7 * (p ^ (w - 1)).size + 9) + 6 at kb
    omega
  refine ⟨g, 8 + k + 3, gm, gp, grow, gd, fbound, lastPc, lastLive.trans qlive,
    lastDegree, lastScale, ?_, ?_, ?_, lastSpace.trans (qspace.trans setup.space), ?_⟩
  · intro j hj
    have hj' : j < m := by dsimp [m]; omega
    exact (congrFun lastFields j).trans (gfields j hj')
  · intro j hj jbase jscratch
    have hj' : m ≤ j := by dsimp [m]; omega
    exact (congrFun lastFields j).trans ((keep j hj' jbase jscratch).trans (setup.fields j jscratch))
  · calc
      t.fieldOps = q.fieldOps := lastOps
      _ ≤ u.fieldOps + 2 * m * (p ^ (w - 1)).size := charge
      _ = s.fieldOps + 2 * (g.natDegree + 1) * (p ^ (w - 1)).size := by
        rw [setup.cost, gd]
  · intro j j60 j104 frame
    have kept : t.naturals j = q.naturals j := by
      rw [lastNat, Function.update_of_ne j104, Function.update_of_ne j60]
    exact kept.trans ((control j (by omega)).trans (setup.naturals j frame))

end ANTLocal.Ch20.SquarefreeKernels
end

@[expose] public section
namespace ANTLocal.Ch20.SquarefreeKernels
open ANTLocal.Computation.FieldRAM

/-- Restore the two control constants that derivative generation uses as scratch. -/
def rootControlRestoreCode : Program := [.natConst 62 0, .natConst 63 1]

/-- Restoring the constants for the coefficient-root branch preserves all
field data, preserves other control registers, and charges no field operations. -/
theorem rootControlRestore_correct {F : Type*} [Field F]
    (code : Program) (input : Input F) (time entry : ℕ)
    (fetch : ∀ j < 2, code[entry + j]? = rootControlRestoreCode[j]?) :
    let s := run code input time
    s.pc = entry → s.status = .running →
    let t := run code input (time + 2)
    t.pc = entry + 2 ∧ t.status = .running ∧
      t.naturals 62 = 0 ∧ t.naturals 63 = 1 ∧
      t.fields = s.fields ∧ t.fieldOps = s.fieldOps ∧ t.fieldSpace = s.fieldSpace ∧
      (∀ j, j ≠ 62 → j ≠ 63 → t.naturals j = s.naturals j) := by
  intro s pc live
  have f0 : code[entry]? = some (.natConst 62 0) := by
    simpa [rootControlRestoreCode] using fetch 0 (by decide)
  have f1 : code[entry + 1]? = some (.natConst 63 1) := fetch 1 (by decide)
  have eq : run code input (time + 2) = step code (step code s) := by
    rw [show time + 2 = (time + 1) + 1 by omega, run, run]
  dsimp only
  rw [eq]
  simp [step, nextNat, pc, live, f0, f1, Nat.add_assoc]
  intro j h62 h63
  rw [Function.update_of_ne h63, Function.update_of_ne h62]

end ANTLocal.Ch20.SquarefreeKernels
end

@[expose] public section
namespace ANTLocal.Ch20.SquarefreeKernels
open Polynomial

/-- Agreement of the coefficientwise implemented root with formula (20.2)
used by the source SFD loop. This includes equality outside the dense prefix. -/
theorem extractedRoot_eq_finitePthRoot {F : Type*} [Field F] [Fintype F]
    (p w : ℕ) [Fact p.Prime] [CharP F p] (hw : 0 < w)
    (hq : Fintype.card F = p ^ w) (f : F[X]) (hz : f.derivative = 0) :
    extractedRoot p w f = finitePthRoot p w f := by
  classical
  let g := extractedRoot p w f
  have pp : 0 < p := (Fact.out : Nat.Prime p).pos
  obtain ⟨power, hcoeff⟩ := extractedRoot_correct p w hw hq f hz
  have degree : g.natDegree = f.natDegree / p := by
    rw [← power, natDegree_pow, Nat.mul_div_cancel_left _ pp]
  apply Polynomial.ext
  intro i
  change g.coeff i = (finitePthRoot p w f).coeff i
  rw [finitePthRoot, Polynomial.finsetSum_coeff]
  by_cases inside : i < f.natDegree / p + 1
  · rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr inside)]
    · rw [hcoeff]
      simp [Polynomial.coeff_monomial, Nat.mul_comm]
    · intro j _ jne
      simp [Polynomial.coeff_monomial, jne, Ne.symm jne]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < i)]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    have jlt := Finset.mem_range.mp hj
    have jne : j ≠ i := by omega
    simp [Polynomial.coeff_monomial, jne, Ne.symm jne]

end ANTLocal.Ch20.SquarefreeKernels
end

@[expose] public section
namespace ANTLocal.Ch20.SFD
open Polynomial

/-- On a nonconstant zero-derivative remainder, the source outer step skips
the inner loop entirely, takes the source root, and updates only the scale
and remainder. -/
theorem outerStep_zeroDerivative {F : Type*} [Field F] [DecidableEq F]
    (p w : ℕ) (s : State F) (hm : s.remainder.Monic)
    (hn : 0 < s.remainder.natDegree) (hz : s.remainder.derivative = 0) :
    outerStep p w s =
      ⟨finitePthRoot p w s.remainder, p * s.multiplicityScale, s.entries⟩ := by
  have gt : s.remainder ≠ 1 := by
    intro same
    rw [same, natDegree_one] at hn
    omega
  have gcd : monicGCD s.remainder s.remainder.derivative = s.remainder := by
    simp [monicGCD, hz, EuclideanDomain.gcd_zero_right, hm.leadingCoeff]
  simp [outerStep, innerRun, gcd, EuclideanDomain.div_self hm.ne_zero, gt]

end ANTLocal.Ch20.SFD
end

@[expose] public section
namespace ANTLocal.Ch20.SquarefreeKernels
open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM
  ANTLocal.Ch20.DdfMachine ANTLocal.Ch20.Proposal ANTLocal.Ch20.Proposal.RIP

attribute [local irreducible] ANTLocal.Computation.FieldRAM.run

/-- Input headers retain the original degree, characteristic, and extension
degree. The natural-only precomputation does not charge field operations. -/
def sfdStartControls : List Assignment :=
  [.const 62 0, .const 63 1, .sub 60 2 63, .add 101 60 62,
   .add 102 0 62, .add 103 1 62, .const 104 1, .const 105 1,
   .const 74 0, .const 75 0, .const 93 1, .sub 110 103 63]

def sfdExponentCode (entry resume : ℕ) : Program :=
  [.branchNatEq 110 62 resume (entry+1), .natMul 93 93 102,
   .natSub 110 110 63, .jump entry]

def sfdStartCode (resume : ℕ) : Program :=
  controlTape sfdStartControls ++ sfdExponentCode 12 resume

private theorem run_after {F : Type*} [Ring F] (code : Program) (input : Input F)
    (time fuel : ℕ) :
    run code input (time+fuel) = (step code)^[fuel] (run code input time) := by
  induction fuel with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ,run,ih,Function.iterate_succ_apply']

private structure ExponentReady {F : Type*} (s : State F)
    (entry p counter power : ℕ) : Prop where
  pc : s.pc=entry
  live : s.status=.running
  zero : s.naturals 62=0
  one : s.naturals 63=1
  characteristic : s.naturals 102=p
  fuel : s.naturals 110=counter
  exponent : s.naturals 93=power

set_option maxHeartbeats 1100000 in
private theorem exponent_iterate {F : Type*} [Ring F] (code : Program)
    {entry resume p : ℕ}
    (get : ∀ j<4, code[entry+j]?=(sfdExponentCode entry resume)[j]?)
    (counter power : ℕ) (s : State F) (ready : ExponentReady s entry p counter power) :
    let z := (step code)^[4*counter+1] s
    z.pc=resume ∧ z.status=.running ∧ z.naturals 93=power*p^counter ∧
      (∀ j, j≠93 → j≠110 → z.naturals j=s.naturals j) ∧
      z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace := by
  have f0 : code[entry]?=some (.branchNatEq 110 62 resume (entry+1)) := by
    simpa [sfdExponentCode] using get 0 (by decide)
  have f1 : code[entry+1]?=some (.natMul 93 93 102) := get 1 (by decide)
  have f2 : code[entry+2]?=some (.natSub 110 110 63) := get 2 (by decide)
  have f3 : code[entry+3]?=some (.jump entry) := get 3 (by decide)
  induction counter generalizing power s with
  | zero =>
    simp only [Nat.mul_zero,Nat.zero_add,Function.iterate_one]
    rw [show step code s = {s with pc:=resume} by
      simp [step,ready.pc,ready.live,f0,ready.zero,ready.fuel]]
    simp [ready.live,ready.exponent]
  | succ n ih =>
    let a := {s with pc:=entry+1}
    let b := nextNat a 93 (power*p)
    let c := nextNat b 110 n
    let d := {c with pc:=entry}
    have sa : step code s=a := by
      simp [step,ready.pc,ready.live,f0,ready.fuel,ready.zero,a]
    have ab : step code a=b := by
      simp [step,a,ready.live,f1,b,ready.exponent,ready.characteristic]
    have bc : step code b=c := by
      simp [step,a,b,c,nextNat,ready.live,f2,ready.fuel,ready.one]
    have cd : step code c=d := by
      have cc : c.pc=entry+3 := rfl
      simp only [step,cc,show c.status=.running from ready.live,ne_eq,not_true_eq_false,if_false,f3,d]
    have lap : (step code)^[4] s=d := by
      simp only [Function.iterate_succ_apply',Function.iterate_zero, id_eq,sa,ab,bc,cd]
    have frame (j : ℕ) (h93 : j≠93) (h110 : j≠110) : d.naturals j=s.naturals j := by
      simp [d,c,b,a,nextNat,Function.update_of_ne h93,Function.update_of_ne h110]
    have dready : ExponentReady d entry p n (power*p) := by
      refine ⟨rfl,ready.live,?_,?_,?_,?_,?_⟩
      · exact (frame _ (by decide) (by decide)).trans ready.zero
      · exact (frame _ (by decide) (by decide)).trans ready.one
      · exact (frame _ (by decide) (by decide)).trans ready.characteristic
      · simp [d,c,nextNat]
      · simp [d,c,b,nextNat]
    obtain ⟨qp,ql,qe,qn,qf,qo,qs⟩ := ih (power*p) d dready
    dsimp only
    rw [show 4*(n+1)+1=(4*n+1)+4 by omega,Function.iterate_add_apply,lap]
    refine ⟨qp,ql,?_,fun j a b ↦ (qn j a b).trans (frame j a b),qf,qo,qs⟩
    rw [qe,pow_succ']
    exact mul_assoc _ _ _

/-- Machine state at the first outer-loop guard. -/
structure SfdInitial {F : Type*} [Field F] (s : State F)
    (resume p w : ℕ) (f : F[X]) : Prop where
  pc : s.pc=resume
  live : s.status=.running
  degree : s.naturals 60=f.natDegree
  zero : s.naturals 62=0
  one : s.naturals 63=1
  originalDegree : s.naturals 101=f.natDegree
  characteristic : s.naturals 102=p
  extension : s.naturals 103=w
  scale : s.naturals 104=1
  index : s.naturals 105=1
  exponent : s.naturals 93=p^(w-1)
  factors : StoredFactors s (f.natDegree+16) []
  coefficients : ∀ i≤f.natDegree, s.fields i=f.coeff i
  cost : s.fieldOps=0
  space : s.fieldSpace=f.natDegree+1

set_option maxHeartbeats 1400000 in
theorem sfdStartCode_executes {F : Type*} [Field F] [Fintype F] (code : Program) (resume p w : ℕ)
    (f : F[X]) (get : ∀ i<16, code[i]?=(sfdStartCode resume)[i]?) :
    let input := polynomialInput [p,w] [f]
    SfdInitial (run code input (12+(4*(w-1)+1))) resume p w f := by
  let input := polynomialInput [p,w] [f]
  let s := initial input
  let z := run code input 12
  have left : ∀ i<sfdStartControls.length, code[0+i]?=(controlTape sfdStartControls)[i]? := by
    intro i hi
    have k : i<16 := by change i<12 at hi; omega
    simpa only [Nat.zero_add,sfdStartCode,List.getElem?_append_left
      (show i<(controlTape sfdStartControls).length from hi)] using get i k
  have right : ∀ i<4, code[12+i]?=(sfdExponentCode 12 resume)[i]? := by
    intro i hi
    simpa only [sfdStartCode,List.getElem?_append_right (show (controlTape sfdStartControls).length ≤ 12+i
      from by change 12 ≤ 12+i; omega),show (controlTape sfdStartControls).length=12 from rfl,
      Nat.add_sub_cancel_left] using get (12+i) (by omega)
  have setup : z=afterControls s sfdStartControls := by
    have actual := controls_on_run code input 0 0 sfdStartControls left (by rw [run]; rfl) (by rw [run]; rfl)
    change run code input 12 = afterControls (run code input 0) sfdStartControls at actual
    rw [run] at actual
    exact actual
  have inputRegs : input.naturals=[p,w,f.natDegree+1] := by simp [input,polynomialInput]
  have inp0 : s.naturals 0 = p := by simp [s,initial,inputRegs]
  have inp1 : s.naturals 1 = w := by simp [s,initial,inputRegs]
  have inp2 : s.naturals 2 = f.natDegree+1 := by simp [s,initial,inputRegs]
  have clean : z.fields=s.fields ∧ z.fieldOps=0 ∧ z.fieldSpace=f.natDegree+1 := by
    obtain ⟨_,_,fdata,ops,room⟩ := afterControls_frame s sfdStartControls
    rw [setup]
    exact ⟨fdata,ops.trans rfl,room.trans (by simp [s,initial,input,polynomialInput,polynomialCoefficients])⟩
  have zready : ExponentReady z 12 p (w-1) 1 := by
    rw [setup]
    refine ⟨rfl,rfl,?_,?_,?_,?_,?_⟩ <;>
      simp [afterControls,sfdStartControls,Assignment.apply,nextNat,inp0,inp1]
  obtain ⟨zp,zlive,zpow,nats,data,ops,space⟩ := exponent_iterate code right (w-1) 1 z zready
  change SfdInitial (run code input (12+(4*(w-1)+1))) resume p w f
  rw [run_after code input 12 (4*(w-1)+1)]
  let u := (step code)^[4*(w-1)+1] z
  have header (r : ℕ) (other : r≠93) (counter : r≠110) :
      u.naturals r=(afterControls s sfdStartControls).naturals r := (nats r other counter).trans (congrArg (fun st ↦ st.naturals r) setup)
  have proof60 : u.naturals 60=f.natDegree := by
    rw [header 60 (by decide) (by decide)]
    simp [afterControls,sfdStartControls,Assignment.apply,nextNat,inp2]
  refine ⟨zp,zlive,proof60,?_,?_,?_,?_,?_,?_,?_,by simpa using zpow,?_,?_,
    ops.trans clean.2.1,space.trans clean.2.2⟩
  · rw [header 62 (by decide) (by decide)]
    rfl
  · rw [header 63 (by decide) (by decide)]
    rfl
  · rw [header 101 (by decide) (by decide)]
    simp [afterControls,sfdStartControls,Assignment.apply,nextNat,inp2]
  · rw [header 102 (by decide) (by decide)]
    simp [afterControls,sfdStartControls,Assignment.apply,nextNat,inp0]
  · rw [header 103 (by decide) (by decide)]
    simp [afterControls,sfdStartControls,Assignment.apply,nextNat,inp1]
  · rw [header 104 (by decide) (by decide)]
    rfl
  · rw [header 105 (by decide) (by decide)]
    rfl
  · apply StoredFactors.empty
    · rw [header 74 (by decide) (by decide)]; rfl
    · rw [header 75 (by decide) (by decide)]; rfl
  · intro i hi
    change u.fields i = _
    rw [data,clean.1]
    change input.fields[i]?.getD 0 = f.coeff i
    have ff : input.fields=List.ofFn (fun j : Fin (f.natDegree+1) ↦ f.coeff j.val) := by
      simp only [input, polynomialInput, List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,
        List.append_nil,polynomialCoefficients]
    rw [ff,List.getElem?_ofFn]
    simp [show i<f.natDegree+1 by omega]

end ANTLocal.Ch20.SquarefreeKernels
end

@[expose] public section
namespace ANTLocal.Ch20.SquarefreeKernels

open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM
  ANTLocal.Ch20.DdfMachine ANTLocal.Ch20.FrobeniusMachine.IPTInput

variable {F : Type*} [Field F]

private theorem buffer_counts (L : List (F[X] × ℕ))
    (passes : ∀ z ∈ L, z.1.Monic ∧ z.1 ≠ 1 ∧ 0 < z.2) :
    let product := (L.map (fun (z : F[X] × ℕ) ↦ z.1^z.2)).prod
    product.Monic ∧ L.length ≤ product.natDegree ∧
    (factorFields L).length ≤ 2*product.natDegree ∧ (factorNaturals L).length = 2*L.length := by
  induction L with
  | nil => simp [factorFields,factorNaturals]
  | cons a L ih =>
    obtain ⟨mono, nonunit, pos⟩ := passes a (by simp)
    obtain ⟨tailMonic, tailSize, tailFields, tailNats⟩ := ih fun z hz ↦ passes z (by simp [hz])
    have active : 0 < a.1.natDegree := by
      apply Nat.pos_of_ne_zero
      exact fun h ↦ nonunit (eq_one_of_monic_natDegree_zero mono h)
    have charge : a.1.natDegree ≤ a.2 * a.1.natDegree := by
      simpa using Nat.mul_le_mul_right a.1.natDegree (show 1 ≤ a.2 by omega)
    have degree : (a.1 ^ a.2 * (L.map (fun (z : F[X] × ℕ) ↦ z.1^z.2)).prod).natDegree =
        a.2 * a.1.natDegree + ((L.map (fun (z : F[X] × ℕ) ↦ z.1^z.2)).prod).natDegree := by
      rw [natDegree_mul (pow_ne_zero _ mono.ne_zero) tailMonic.ne_zero, natDegree_pow]
    dsimp only
    rw [List.map_cons,List.prod_cons]
    refine ⟨(mono.pow _).mul tailMonic,?_,?_,?_⟩
    · rw [List.length_cons,degree]
      omega
    · have sizes : (factorFields (a::L)).length = a.1.natDegree+1+(factorFields L).length := by
        simp [factorFields,polynomialCoefficients] <;> omega
      rw [sizes,degree]
      omega
    · have sizes : (factorNaturals (a::L)).length=2+(factorNaturals L).length := by
        simp [factorNaturals] <;> omega
      rw [sizes,tailNats,List.length_cons]
      omega

/-- Multiplicities at least one imply linear bounds on the dense factor and
metadata streams, even though their powered product is the full polynomial. -/
theorem squarefreeOutput_bounds (f : F[X]) (L : List (F[X] × ℕ))
    (good : ANTLocal.Ch20.squarefreeDecomposition f L) :
    L.length ≤ f.natDegree ∧ (factorFields L).length ≤ 2*f.natDegree ∧
      (factorNaturals L).length ≤ 2*f.natDegree := by
  obtain ⟨_,len,fields,nats⟩ := buffer_counts L
    (fun z hz ↦ let h := good.1 z hz; ⟨h.1,h.2.1,h.2.2.2⟩)
  rw [good.2.2] at len fields
  exact ⟨len,fields,nats ▸ Nat.mul_le_mul_left 2 len⟩

/-- The last block uses dense factor serialization and the actual halt instruction. -/
def finishSfdCode (entry : ℕ) : Program :=
  outputFieldCode entry (entry+21) ++ serializationTape (entry+21)

set_option maxHeartbeats 1200000 in
theorem finishSfdCode_executes (code : Program) (input : Input F) (time entry : ℕ)
    (f : F[X]) (N : ℕ) (L : List (F[X] × ℕ)) (cap : f.natDegree ≤ N)
    (valid : ANTLocal.Ch20.squarefreeDecomposition f L)
    (stored : StoredFactors (run code input time) N L)
    (get : ∀ j<53, code[entry+j]? = (finishSfdCode entry)[j]?)
    (pc : (run code input time).pc=entry) (live : (run code input time).status=.running)
    (r60 : (run code input time).naturals 60=N)
    (r62 : (run code input time).naturals 62=0) :
    ∃ fuel, let z := run code input (time+fuel)
      z.status=.done ∧ ANTLocal.Ch20.factorizationOutput (readOutput z) L ∧
      z.fieldOps=(run code input time).fieldOps ∧
      z.fieldSpace ≤ max (run code input time).fieldSpace (13*N+10) := by
  obtain ⟨_,fields,naturals⟩ := squarefreeOutput_bounds f L valid
  have high : (factorFields L).length ≤ factorFieldBase N := by
    unfold factorFieldBase; omega
  have nhigh : (factorNaturals L).length+2 ≤ factorNatBase N := by
    unfold factorNatBase; omega
  have codeHead : ∀ j<6, code[entry+j]? = outputFieldHead[j]? := by
    intro j hj
    simpa only [finishSfdCode,outputFieldCode,List.append_assoc,List.getElem?_append_left (show j<outputFieldHead.length from hj)] using
      get j (by omega)
  have codeCopy : ∀ j<8, code[entry+6+j]? = (copyBankCode (entry+6))[j]? := by
    intro j hj
    simpa only [finishSfdCode,outputFieldCode,List.append_assoc,List.getElem?_append_right
      (show outputFieldHead.length ≤ 6+j from by change 6 ≤ 6+j; omega),
      show outputFieldHead.length=6 from rfl,Nat.add_sub_cancel_left,
      List.getElem?_append_left (show j<(copyBankCode (entry+6)).length from hj), Nat.add_assoc] using
      get (6+j) (by omega)
  have codeHeaders : ∀ j<7, code[entry+14+j]? = (outputFieldHeaders (entry+21))[j]? := by
    intro j hj
    have check : (finishSfdCode entry)[14+j]? = (outputFieldHeaders (entry+21))[j]? := by
      simp only [finishSfdCode,outputFieldCode,List.append_assoc]
      rw [List.getElem?_append_right (by show 6 ≤ 14+j; omega),
        show outputFieldHead.length=6 from rfl,show 14+j-6=8+j by omega,
        List.getElem?_append_right (by show 8 ≤ 8+j; omega),
        show (copyBankCode (entry+6)).length=8 from rfl,Nat.add_sub_cancel_left,
        List.getElem?_append_left (show j<(outputFieldHeaders (entry+21)).length from hj)]
    rw [Nat.add_assoc, get (14+j) (by omega), check]
  have codeNatural : ∀ j<32, code[entry+21+j]? = (serializationTape (entry+21))[j]? := by
    intro j hj
    have check : (finishSfdCode entry)[21+j]? = (serializationTape (entry+21))[j]? := by
      unfold finishSfdCode
      rw [List.getElem?_append_right (by rw [outputFieldCode_length]; omega),
        outputFieldCode_length,Nat.add_sub_cancel_left]
    rw [Nat.add_assoc, get (21+j) (by omega), check]
  obtain ⟨done,out,ops,space⟩ :=
    StoredFactors.serialize_correct code input time entry (entry+21) N L stored high nhigh
      codeHead codeCopy codeHeaders codeNatural pc live r60 r62
  let fuel := 16+6*(factorFields L).length+serializationFuel (factorNaturals L).length
  have bound : factorFieldBase N+(factorFields L).length ≤ 13*N+10 := by
    unfold factorFieldBase; omega
  refine ⟨fuel,?_⟩
  have clock : time+fuel=time+16+6*(factorFields L).length+serializationFuel (factorNaturals L).length := by
    simp only [fuel,Nat.add_assoc]
  dsimp only
  rw [clock]
  exact ⟨done,out,ops,space.trans (max_le_max_left _ bound)⟩

end ANTLocal.Ch20.SquarefreeKernels
end

@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM
  ANTLocal.Ch20.DdfMachine ANTLocal.Ch20.Proposal ANTLocal.Ch20.Proposal.RIP
namespace ANTLocal.Ch20.SquarefreeKernels

/-- The invariant at the first instruction of each actual outer iteration. -/
structure OuterCheckpoint {F : Type*} [Field F] (s : FieldRAM.State F)
    (entry N p w : ℕ) (t : ANTLocal.Ch20.SFD.State F) : Prop where
  pc : s.pc=entry
  live : s.status=.running
  degree : s.naturals 60=t.remainder.natDegree
  zero : s.naturals 62=0
  one : s.naturals 63=1
  original : s.naturals 101=N
  characteristic : s.naturals 102=p
  extension : s.naturals 103=w
  scale : s.naturals 104=t.multiplicityScale
  exponent : s.naturals 93=p^(w-1)
  factors : StoredFactors s (N+16) t.entries
  polynomial : ∀ i≤t.remainder.natDegree, s.fields i=t.remainder.coeff i
  space : s.fieldSpace≤factorFieldBase (N+16)+(factorFields t.entries).length

def finishHeader : List Assignment := [.const 67 16,.add 60 101 67]

def finishSfdTail (entry : ℕ) : Program :=
  controlTape finishHeader ++ finishSfdCode (entry+2)

/-- Layout shared by the checked startup, repeated cycle, and the output tail. -/
def sfdTape (body : Program) : Program :=
  let stop := 17+body.length
  sfdStartCode 16 ++ [.branchNatEq 60 62 stop 17] ++ body ++ finishSfdTail stop

attribute [local irreducible] ANTLocal.Computation.FieldRAM.run

set_option maxHeartbeats 1200000 in
theorem sfdTape_initial {F : Type*} [Field F] [Fintype F]
    (body : Program) (p w : ℕ) (f : F[X]) :
    let input := polynomialInput [p,w] [f]
    let time := 12+(4*(w-1)+1)
    let t : ANTLocal.Ch20.SFD.State F := ⟨f,1,[]⟩
    OuterCheckpoint (run (sfdTape body) input time) 16 f.natDegree p w t ∧
      (run (sfdTape body) input time).fieldOps=0 := by
  have get : ∀ i<16, (sfdTape body)[i]?=(sfdStartCode 16)[i]? := by
    intro i hi
    simp only [sfdTape,List.append_assoc,
      List.getElem?_append_left (show i<(sfdStartCode 16).length from hi)]
  have reached := sfdStartCode_executes (sfdTape body) 16 p w f get
  exact ⟨⟨reached.pc,reached.live,reached.degree,reached.zero,reached.one,reached.originalDegree,
    reached.characteristic,reached.extension,reached.scale,reached.exponent,reached.factors,
    reached.coefficients,by rw [reached.space]; unfold factorFieldBase; omega⟩,reached.cost⟩

private theorem guardFetch (body : Program) :
    (sfdTape body)[16]? = some (.branchNatEq 60 62 (17+body.length) 17) := rfl

/-- The actual degree-zero test selects the serializer for a unit remainder. -/
theorem sfdGuard_executes {F : Type*} [Field F] [DecidableEq F] (body : Program) (input : Input F)
    (time N p w : ℕ) (t : ANTLocal.Ch20.SFD.State F) (mono : t.remainder.Monic)
    (ready : OuterCheckpoint (run (sfdTape body) input time) 16 N p w t) :
    run (sfdTape body) input (time+1) =
      { run (sfdTape body) input time with
        pc:= if t.remainder=1 then 17+body.length else 17 } := by
  classical
  have criterion : t.remainder.natDegree=0 ↔ t.remainder=1 :=
    ⟨eq_one_of_monic_natDegree_zero mono,fun h ↦ by simp [h]⟩
  rw [run]
  simp [step,ready.pc,ready.live,guardFetch,ready.degree,ready.zero,criterion]

set_option maxHeartbeats 1500000 in
theorem sfdTape_finish {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (body : Program) (input : Input F) (time p w : ℕ) (f : F[X])
    (t : ANTLocal.Ch20.SFD.State F) (done : t.remainder=1)
    (valid : ANTLocal.Ch20.squarefreeDecomposition f t.entries)
    (ready : OuterCheckpoint (run (sfdTape body) input time) 16 f.natDegree p w t) :
    ∃ fuel,
      let z := run (sfdTape body) input (time+fuel)
      z.status=.done ∧ ANTLocal.Ch20.factorizationOutput (readOutput z) t.entries ∧
      z.fieldOps=(run (sfdTape body) input time).fieldOps ∧
      z.fieldSpace≤13*(f.natDegree+16)+10 := by
  classical
  let N := f.natDegree
  let cap := N+16
  let stop := 17+body.length
  let P := sfdTape body
  let s := run P input time
  let u := run P input (time+1)
  let v := run P input ((time+1)+2)
  have deco : t.remainder.Monic := by rw [done];exact monic_one
  have exit : u={s with pc:=stop} := by
    simpa only [if_pos done] using sfdGuard_executes body input time N p w t deco ready
  let left := sfdStartCode 16 ++ [.branchNatEq 60 62 stop 17] ++ body
  have offset : left.length=stop := by simp [left,stop,show (sfdStartCode 16).length=16 from rfl]; omega
  have full : P=left++controlTape finishHeader++finishSfdCode (stop+2) := by
    simp only [P,sfdTape,left,stop,finishSfdTail,List.append_assoc]
  have controls : ∀ i<finishHeader.length, P[stop+i]?=(controlTape finishHeader)[i]? := by
    intro i hi
    have fit : i<(controlTape finishHeader).length := hi
    have found := ddf_fetch P left (controlTape finishHeader) (finishSfdCode (stop+2))
      0 (fun j _ ↦ by rw [Nat.zero_add,←full]) i fit
    simpa only [Nat.zero_add,offset] using found
  have serialize : ∀ i<53, P[stop+2+i]?=(finishSfdCode (stop+2))[i]? := by
    intro i hi
    have length : (finishSfdCode (stop+2)).length=53 :=
      by unfold finishSfdCode; rw [List.length_append,outputFieldCode_length]; rfl
    have fit : i<(finishSfdCode (stop+2)).length := length.symm ▸ hi
    have found := ddf_fetch P (left++controlTape finishHeader) (finishSfdCode (stop+2))
      [] 0 (fun j _ ↦ by rw [Nat.zero_add,List.append_nil,←full]) i fit
    simpa only [Nat.zero_add,List.length_append,offset,show (controlTape finishHeader).length=2 from rfl] using found
  have vp : v=afterControls u finishHeader :=
    controls_on_run P input (time+1) stop finishHeader controls (by change u.pc=_; rw [exit])
      (by change u.status=_; rw [exit]; exact ready.live)
  have nat (r : ℕ) (a : r≠60) (b : r≠67) : v.naturals r=s.naturals r := by
    rw [vp,exit]
    simp [afterControls,finishHeader,Assignment.apply,nextNat,Function.update_of_ne a,Function.update_of_ne b]
  have fframe : v.fields=s.fields := by rw [vp,exit]; rfl
  have charge : v.fieldOps=s.fieldOps := by rw [vp,exit]; rfl
  have space : v.fieldSpace=s.fieldSpace := by rw [vp,exit]; rfl
  have stored : StoredFactors v cap t.entries := ready.factors.transport
    (nat 74 (by decide) (by decide)) (nat 75 (by decide) (by decide))
    (fun i _ ↦ congrFun fframe i) (fun i h ↦ by
      have lower : 132≤factorNatBase cap := by unfold factorNatBase cap; omega
      change factorNatBase cap ≤ i at h
      exact nat i (by omega) (by omega))
  have place : v.pc=stop+2 := by rw [vp,exit]; rfl
  have living : v.status=.running := by rw [vp,exit]; exact ready.live
  have capReg : v.naturals 60=cap := by
    rw [vp,exit]
    have orig : s.naturals 101 = N := ready.original
    simp [afterControls,finishHeader,Assignment.apply,nextNat,orig,cap]
  have zero := (nat 62 (by decide) (by decide)).trans ready.zero
  obtain ⟨ticks,halt,out,ops,room⟩ :=
    finishSfdCode_executes P input ((time+1)+2) (stop+2) f cap t.entries (by dsimp [cap,N]; omega)
      valid stored serialize place living capReg zero
  refine ⟨1+2+ticks,?_⟩
  dsimp only
  rw [show time+(1+2+ticks)=(time+1)+2+ticks by omega]
  obtain ⟨_,good,_⟩ := squarefreeOutput_bounds f t.entries valid
  have bound : factorFieldBase cap+(factorFields t.entries).length≤13*cap+10 := by
    unfold factorFieldBase
    dsimp [cap,N] at *
    omega
  exact ⟨halt,out,ops.trans charge,room.trans (max_le (space.trans_le (ready.space.trans bound)) le_rfl)⟩

end ANTLocal.Ch20.SquarefreeKernels
end

@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM ANTLocal.Ch20.DdfMachine
namespace ANTLocal.Ch20.SquarefreeKernels

/-- Shared characteristic-root continuation, leaving the outer-loop guard
ready after either zero derivative or the end of an inner peeling loop. -/
def sfdRootCode (entry ret : ℕ) : Program :=
  rootControlRestoreCode ++ packedRootBranchCode (entry + 2) ret

theorem sfdRootCode_length (entry ret : ℕ) : (sfdRootCode entry ret).length = 33 := rfl

attribute [local irreducible] ANTLocal.Computation.FieldRAM.run

set_option maxHeartbeats 850000 in
-- Compose the already verified restore and characteristic-root blocks.
theorem sfdRootCode_resumes {F : Type*} [Field F] [Fintype F]
    (code : Program) (input : Input F) (time entry ret N p w : ℕ) (t : SFD.State F)
    (hp : p.Prime) (hw : 0 < w) (hq : Fintype.card F = p ^ w)
    (hm : t.remainder.Monic) (hn : 0 < t.remainder.natDegree) (hz : t.remainder.derivative = 0)
    (hN : t.remainder.natDegree ≤ N)
    (fetch : ∀ j < 33, code[entry + j]? = (sfdRootCode entry ret)[j]?) :
    let s := run code input time
    s.pc = entry → s.status = .running → s.naturals 60 = t.remainder.natDegree →
    s.naturals 93 = p ^ (w - 1) → s.naturals 101 = N → s.naturals 102 = p →
    s.naturals 103 = w → s.naturals 104 = t.multiplicityScale →
    (∀ j ≤ t.remainder.natDegree, s.fields j = t.remainder.coeff j) →
    s.fieldSpace ≤ factorFieldBase (N + 16) + (factorFields t.entries).length →
    StoredFactors s (N + 16) t.entries →
    let g := finitePthRoot p w t.remainder
    let next : SFD.State F := ⟨g, p * t.multiplicityScale, t.entries⟩
    g.Monic ∧ 0 < g.natDegree ∧ p * g.natDegree = t.remainder.natDegree ∧
      ∃ fuel, let z := run code input (time + fuel)
        OuterCheckpoint z ret N p w next ∧
          z.fieldOps ≤ s.fieldOps + 2 * (g.natDegree + 1) * (p ^ (w - 1)).size := by
  intro s sp ss sd se sN spp sw st poly space stored g next
  let f := t.remainder
  have preFetch (j : ℕ) (hj : j < 2) :
      code[entry + j]? = rootControlRestoreCode[j]? := by
    rw [fetch j (by omega), sfdRootCode,
      List.getElem?_append_left (show j < rootControlRestoreCode.length from hj)]
  have mainFetch (j : ℕ) (hj : j < 31) :
      code[entry + 2 + j]? = (packedRootBranchCode (entry + 2) ret)[j]? := by
    rw [Nat.add_assoc, fetch (2 + j) (by omega), sfdRootCode,
      List.getElem?_append_right (show rootControlRestoreCode.length ≤ 2 + j from Nat.le_add_right ..),
      show rootControlRestoreCode.length = 2 from rfl, Nat.add_sub_cancel_left]
  let u := run code input (time + 2)
  obtain ⟨up, us, u62, u63, uf, uop, uws, un⟩ :=
    rootControlRestore_correct code input time entry preFetch sp ss
  have u60 : u.naturals 60 = f.natDegree := (un 60 (by decide) (by decide)).trans sd
  have u93 : u.naturals 93 = p ^ (w - 1) := (un 93 (by decide) (by decide)).trans se
  have uN : u.naturals 101 = N := (un 101 (by decide) (by decide)).trans sN
  have upp : u.naturals 102 = p := (un 102 (by decide) (by decide)).trans spp
  have uz : u.naturals 104 = t.multiplicityScale := (un 104 (by decide) (by decide)).trans st
  have coeff (j : ℕ) (hj : j ≤ f.natDegree) : u.fields j = f.coeff j :=
    (congrFun uf j).trans (poly j hj)
  obtain ⟨r, k, rm, rz, hpwr, rd, _, qp, qs, qd, qscale, qcoeff, qfields, qops, qspace, qn⟩ :=
    packedRootBranchCode_extracts code input (time + 2) (entry + 2) ret p w N
      t.multiplicityScale f hp hw hq hm hn hz hN mainFetch up us u60 u62 u63 u93 uN upp uz coeff
  letI : Fact p.Prime := ⟨hp⟩
  letI : CharP F p := charP_of_card_eq_prime_pow hq
  have pg : g ^ p = f := by
    change (finitePthRoot p w f) ^ p = f
    rw [← extractedRoot_eq_finitePthRoot p w hw hq f hz]
    exact (extractedRoot_correct p w hw hq f hz).1
  have re : r = g := frobenius_inj F[X] p (hpwr.trans pg.symm)
  have gn : p * g.natDegree = f.natDegree := by rw [← pg, natDegree_pow]
  let q := run code input (time + 2 + k)
  have keepR (j : ℕ) (h60 : j ≠ 60) (h62 : j ≠ 62) (h63 : j ≠ 63)
      (h104 : j ≠ 104) (frame : j < 90 ∨ j = 93 ∨ 101 ≤ j) :
      q.naturals j = s.naturals j := (qn j h60 h104 frame).trans (un j h62 h63)
  have vzero : q.naturals 62 = 0 := (qn 62 (by decide) (by decide) (by decide)).trans u62
  have vone : q.naturals 63 = 1 := (qn 63 (by decide) (by decide) (by decide)).trans u63
  have keepFields (j : ℕ) (hj : factorFieldBase (N + 16) ≤ j) :
      q.fields j = s.fields j := by
    have jd : r.natDegree < j := by
      have bound := (Nat.div_le_self f.natDegree p).trans hN
      unfold factorFieldBase at hj
      omega
    have b : 8 * N + 9 < j := by unfold factorFieldBase at hj; omega
    exact (qfields j jd (by omega) (by omega)).trans (congrFun uf j)
  have keepNats (j : ℕ) (hj : factorNatBase (N + 16) ≤ j) :
      q.naturals j = s.naturals j :=
    keepR j (by unfold factorNatBase at hj; omega) (by unfold factorNatBase at hj; omega)
      (by unfold factorNatBase at hj; omega) (by unfold factorNatBase at hj; omega)
      (by unfold factorNatBase at hj; omega)
  have qstored : StoredFactors q (N + 16) t.entries :=
    stored.transport (keepR 74 (by decide) (by decide) (by decide) (by decide) (by decide))
      (keepR 75 (by decide) (by decide) (by decide) (by decide) (by decide)) keepFields keepNats
  have qroom : q.fieldSpace ≤ factorFieldBase (N + 16) + (factorFields t.entries).length := by
    rw [qspace, uws]
    exact max_le space (by unfold factorFieldBase; omega)
  have qready : OuterCheckpoint q ret N p w next := by
    refine ⟨qp, qs, ?_, vzero, vone, ?_, ?_, ?_, qscale, ?_, qstored, ?_, qroom⟩
    · exact qd.trans (congrArg Polynomial.natDegree re)
    · exact (keepR 101 (by decide) (by decide) (by decide) (by decide) (by decide)).trans sN
    · exact (keepR 102 (by decide) (by decide) (by decide) (by decide) (by decide)).trans spp
    · exact (keepR 103 (by decide) (by decide) (by decide) (by decide) (by decide)).trans sw
    · exact (keepR 93 (by decide) (by decide) (by decide) (by decide) (by decide)).trans se
    · intro j hj
      change j ≤ g.natDegree at hj
      rw [← re] at hj
      exact (qcoeff j hj).trans (congrArg (fun a : F[X] => a.coeff j) re)
  refine ⟨re ▸ rm, re ▸ rz, gn, 2 + k, ?_⟩
  dsimp only
  rw [← Nat.add_assoc]
  refine ⟨qready, ?_⟩
  rw [← re, ← uop]
  exact qops

end ANTLocal.Ch20.SquarefreeKernels
end

@[expose] public section
namespace ANTLocal.Ch20.SquarefreeKernels

/-- Account for the rectangular gcd including normalization and two actual
monic divisions in one active inner pass. All dense widths include their
leading coefficient. -/
theorem sfdInnerCycle_charge (N e a k U V : ℕ) (active : 0<e)
    (ge : e≤N) (an : a≤N+1) (ke : k≤e)
    (uw : U≤N+1) (vw : V≤N+1) :
    (2*(e+1)+4)*(a+(e+1))+(N+1)+1+(N+1)+
      2*k*(U-k)+2*k*(V-k) ≤ 64*N*e := by
  have npos : 0<N := active.trans_le ge
  have hhead : 2*(e+1)+4 ≤ 8*e := by omega
  have hwidth : a+(e+1) ≤ 4*N := by omega
  have hg := Nat.mul_le_mul hhead hwidth
  have hdiv (W : ℕ) (bound : W≤N+1) : 2*k*(W-k) ≤ 4*N*e := by
    have span : W-k≤2*N := by omega
    calc
      2*k*(W-k) ≤ 2*e*(2*N) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 ke) span
      _ = _ := by ring
  have small : 2*N+3 ≤ 5*N*e := by
    exact (show 2*N+3≤5*N by omega).trans (by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (5*N) (by omega : 1≤e))
  have combine := Nat.add_le_add (Nat.add_le_add hg small)
    (Nat.add_le_add (hdiv U uw) (hdiv V vw))
  nlinarith

/-- Shared potential: ordinary phases pay from the linear-in-current-degree
term, while extraction pays from the shrinking floor degree / p. -/
def sfdPotential (N p scale n : ℕ) : ℕ :=
  256*N*n + 16*(n/p)*scale

theorem sfdPotential_pays (N p scale n m ordinary root : ℕ) (p2 : 2≤p)
    (shrink : p*m≤n)
    (usual : ordinary≤128*N*n) (roots : root≤16*(n/p-m/p)*scale) :
    ordinary+root+sfdPotential N p scale m ≤ sfdPotential N p scale n := by
  have half : 2*m≤n := (Nat.mul_le_mul_right m p2).trans shrink
  have far : m≤n := by omega
  have floor : m/p≤n/p := Nat.div_le_div_right far
  have diff : (n/p-m/p)+m/p=n/p := Nat.sub_add_cancel floor
  have combine : 16*(n/p-m/p)*scale + 16*(m/p)*scale = 16*(n/p)*scale := by
    calc
      16*(n/p-m/p)*scale + 16*(m/p)*scale =
          16*((n/p-m/p)+m/p)*scale := by ring
      _ = _ := by rw [diff]
  have geom := Nat.mul_le_mul_left (128*N) half
  unfold sfdPotential
  nlinarith

theorem sfdPotential_initial (N p w : ℕ) (hp : 0<p) :
    sfdPotential N p ((w-1)*Nat.size p) N ≤
      256*(N^2+(N*(w-1)*Nat.size p+p-1)/p) := by
  let scale := (w-1)*Nat.size p
  have floor : N/p*scale ≤ (N*scale+p-1)/p := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    calc
      N/p*scale*p = (N/p*p)*scale := by ring
      _ ≤ N*scale := Nat.mul_le_mul_right scale (Nat.div_mul_le_self N p)
      _ ≤ N*scale+p-1 := by omega
  have scaled := Nat.mul_le_mul_left 16 floor
  change 256*N*N+16*(N/p)*scale ≤ 256*(N^2+(N*(w-1)*Nat.size p+p-1)/p)
  rw [show N*(w-1)*Nat.size p=N*scale by dsimp [scale]; ring]
  rw [Nat.mul_add]
  apply Nat.add_le_add
  · ring_nf
    exact le_rfl
  · rw [show 16*(N/p)*scale = 16*(N/p*scale) by ring]
    exact scaled.trans (Nat.mul_le_mul_right _ (by decide))

end ANTLocal.Ch20.SquarefreeKernels
end

@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM
namespace ANTLocal.Ch20.SquarefreeKernels
open ANTLocal.Ch20.SFD

universe u

attribute [local irreducible] ANTLocal.Computation.FieldRAM.run

/-- A phase certificate must prove a concrete transition on the already running
tape. Combining the certificate with the checked entry and halt gives the original
field-operation and workspace contract. -/
structure SfdPhaseCertificate (body : Program) : Prop where
  phase : ∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (p w : ℕ) [CharP F p] (hp : p.Prime) (hw : 0<w)
    (hq : Fintype.card F=p^w) (original : F[X]) (time : ℕ) (t : SFD.State F),
    OuterCorrect original t → t.remainder.natDegree ≤ original.natDegree →
    t.remainder ≠ 1 →
    let code := sfdTape body
    let input := polynomialInput [p,w] [original]
    let size := original.natDegree
    let potential := sfdPotential size p ((w-1)*Nat.size p)
    OuterCheckpoint (run code input time) 16 size p w t →
    ∃ ticks, let u := outerStep p w t
      OuterCheckpoint (run code input (time+ticks)) 16 size p w u ∧
      (run code input (time+ticks)).fieldOps+potential u.remainder.natDegree ≤
        (run code input time).fieldOps+potential t.remainder.natDegree

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 2048 in
-- Keep the source-run outcome and the physical trace separate until readout.
theorem squarefree_decomposition_of_phase_certificate (body : Program)
    (proof : SfdPhaseCertificate.{u} body) :
    ∃ (code : FieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type u) [Field F] [Fintype F],
      ∀ (p w : ℕ) (f : F[X]), Nat.Prime p → 0 < w →
        Fintype.card F=p^w → f.Monic → 0 < f.natDegree →
        ∃ (out : FieldRAM.Output F) (factors : List (F[X] × ℕ)),
          ANTLocal.Ch20.factorizationOutput out factors ∧
          ANTLocal.Ch20.squarefreeDecomposition f factors ∧
          FieldRAM.ComputesWithWorkspace code (polynomialInput [p,w] [f]) out
            (C*(f.natDegree^2+(f.natDegree*(w-1)*Nat.size p+p-1)/p))
            (C*(f.natDegree+1)^2) := by
  classical
  refine ⟨sfdTape body,256,by decide,?_⟩
  intro F field fintype p w f hp hw hq hf pos
  letI : Fact p.Prime := ⟨hp⟩
  letI : CharP F p := charP_of_card_eq_prime_pow hq
  let code := sfdTape body
  let input := polynomialInput [p,w] [f]
  let start := 12+(4*(w-1)+1)
  let N := f.natDegree
  let potential := sfdPotential N p ((w-1)*Nat.size p)
  have began := sfdTape_initial body p w f
  obtain ⟨k,atEnd,cost,done,valid⟩ :=
    replaySourceRun code input p w hp hw hq f hf
      (fun machine source ↦ OuterCheckpoint machine 16 N p w source) potential
      start began.1 (fun time t hm degree nonunit ready ↦
        proof.phase F p w hp hw hq f time t hm degree nonunit ready)
  let u := sourceRun p w f
  obtain ⟨s,stopped,readout,finalOps,space⟩ :=
    sfdTape_finish body input (start+k) p w f u done valid atEnd
  let endTime := start+k+s
  let z := run code input endTime
  refine ⟨readOutput z,u.entries,readout,valid,endTime,z.fieldOps,z.fieldSpace,
    ⟨stopped,rfl,rfl,rfl⟩,?_,?_⟩
  · have bound : (run code input (start+k)).fieldOps ≤ potential N := by
      have fee : (run code input start).fieldOps=0 := began.2
      simpa only [fee,Nat.zero_add] using cost
    dsimp only [z,endTime]
    rw [finalOps]
    exact bound.trans (sfdPotential_initial N p w hp.pos)
  · have linear : 13*(N+16)+10 ≤ 256*(N+1)^2 := by nlinarith
    exact space.trans (linear.trans (Nat.le_add_left _ _))

end ANTLocal.Ch20.SquarefreeKernels
end

@[expose] public section
namespace ANTLocal.Ch20.SquarefreeKernels
open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM
  ANTLocal.Ch20.DdfMachine ANTLocal.Ch20.Proposal ANTLocal.Ch20.Proposal.RIP

attribute [local irreducible] ANTLocal.Computation.FieldRAM.run

/-- When the peeling update has placed its factor in the low bank, append
a nonunit factor with the current scaled index. Keep the original size of
the metadata bank independent of the remainder degree. -/
def sfdEmitControls : List Assignment :=
  [.add 112 60 62, .const 67 16, .add 60 101 67, .mul 77 105 104]

def sfdEmitCode (entry resume : ℕ) : Program :=
  [.branchNatEq 76 63 (entry+34) (entry+1)] ++
  controlTape sfdEmitControls ++ appendFactorCode (entry+5) (entry+32) ++
  [.natAdd 60 112 62, .jump (entry+34), .natAdd 105 105 63, .jump resume]

private theorem monic_width_one {F : Type*} [Field F] (f : F[X]) (h : f.Monic) :
    f.natDegree+1=1 ↔ f=1 := by
  constructor
  · intro d
    apply eq_one_of_monic_natDegree_zero h
    omega
  · intro one
    simp [one]

private theorem nat_chunk {F : Type*} [Ring F] (code : Program) (input : Input F)
    (time : ℕ) :
    run code input (time+1) = step code (run code input time) := by rw [run]

set_option maxHeartbeats 1600000 in
theorem sfdEmitCode_executes {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (code : Program) (input : Input F) (time entry resume N n j scale : ℕ)
    (L : List (F[X] × ℕ)) (m : F[X]) (mono : m.Monic) (size : m.natDegree≤N)
    (get : ∀ i<36, code[entry+i]?=(sfdEmitCode entry resume)[i]?)
    (pc : (run code input time).pc=entry) (live : (run code input time).status=.running)
    (r60 : (run code input time).naturals 60=n)
    (r62 : (run code input time).naturals 62=0)
    (r63 : (run code input time).naturals 63=1)
    (r76 : (run code input time).naturals 76=m.natDegree+1)
    (r101 : (run code input time).naturals 101=N)
    (r104 : (run code input time).naturals 104=scale)
    (r105 : (run code input time).naturals 105=j)
    (data : ∀ i<m.natDegree+1, (run code input time).fields i=m.coeff i)
    (stored : StoredFactors (run code input time) (N+16) L) :
    let result := if m=1 then L else L++[(m,j*scale)]
    ∃ fuel, let s := run code input time
      let z := run code input (time+fuel)
      z.pc=resume ∧ z.status=.running ∧ z.naturals 105=j+1 ∧
      (∀ i, i<49 ∨ i=60 ∨ i=62 ∨ i=63 ∨ i=93 ∨ (101 ≤ i ∧ i ≤ 131 ∧ i ≠ 105 ∧ i ≠ 112) →
        z.naturals i=s.naturals i) ∧
      StoredFactors z (N+16) result ∧ z.fieldOps=s.fieldOps ∧
      z.fieldSpace ≤ max s.fieldSpace (factorFieldBase (N+16)+(factorFields result).length) ∧
      (∀ i<factorFieldBase (N+16), z.fields i=s.fields i) := by
  classical
  let s := run code input time
  let w := m.natDegree+1
  let C := N+16
  let a := run code input (time+1)
  have lenControl : (controlTape sfdEmitControls).length=4 := rfl
  have lenAppend : (appendFactorCode (entry+5) (entry+32)).length=27 :=
    appendFactorCode_length _ _
  let I : Program := [.branchNatEq 76 63 (entry+34) (entry+1)]
  let ctrl := controlTape sfdEmitControls
  let appender := appendFactorCode (entry+5) (entry+32)
  let last : Program := [.natAdd 60 112 62, .jump (entry+34), .natAdd 105 105 63, .jump resume]
  have join : sfdEmitCode entry resume = I++ctrl++appender++last := rfl
  have first : code[entry]?=some (.branchNatEq 76 63 (entry+34) (entry+1)) := by
    have get0 := get 0 (by decide)
    rw [Nat.add_zero,join] at get0
    exact get0
  have controls : ∀ i<sfdEmitControls.length, code[entry+1+i]?=(controlTape sfdEmitControls)[i]? := by
    intro i hi
    have fit : i < ctrl.length := hi
    refine ddf_fetch code I ctrl (appender++last) entry ?_ i fit
    intro j hj
    have bound : j<36 := by simpa [I,ctrl,appender,last,lenControl,lenAppend] using hj
    simpa only [join,List.append_assoc] using get j bound
  have app : ∀ i<27, code[entry+5+i]?=(appendFactorCode (entry+5) (entry+32))[i]? := by
    intro i hi
    have fit : i<appender.length := lenAppend.symm ▸ hi
    have result := ddf_fetch code (I++ctrl) appender last entry (fun j hj ↦
      by simpa only [join] using get j (by
        simpa [I,ctrl,appender,last,lenControl,lenAppend] using hj)) i fit
    have offset : (I++ctrl).length=5 := rfl
    simpa only [offset] using result
  have atTail (i : ℕ) (hi : i<4) : code[entry+32+i]? = last[i]? := by
    have result := ddf_fetch code (I++ctrl++appender) last [] entry (fun j hj ↦
      by simpa only [List.append_nil,join] using get j (by
        simpa [I,ctrl,appender,last,lenControl,lenAppend] using hj)) i hi
    have offset : (I++ctrl++appender).length=32 := rfl
    simpa only [offset] using result
  have jump0 : code[entry+32]?=some (.natAdd 60 112 62) := by
    have get0 := atTail 0 (by decide)
    rw [Nat.add_zero] at get0
    exact get0
  have jump1 : code[entry+33]?=some (.jump (entry+34)) := atTail 1 (by decide)
  have jump2 : code[entry+34]?=some (.natAdd 105 105 63) := atTail 2 (by decide)
  have jump3 : code[entry+35]?=some (.jump resume) := atTail 3 (by decide)
  have tail (t : ℕ) (pc34 : (run code input t).pc=entry+34)
      (lr : (run code input t).status=.running)
      (cur : (run code input t).naturals 105=j) (one : (run code input t).naturals 63=1) :
      run code input (t+2) =
        {nextNat (run code input t) 105 (j+1) with pc:=resume} := by
    simp only [show t+2=(t+1)+1 by omega,nat_chunk code input]
    have start : step code (run code input t)=nextNat (run code input t) 105 (j+1) := by
      simp [step,lr,pc34,jump2,cur,one]
    rw [start]
    have nxt : (nextNat (run code input t) 105 (j+1)).pc=entry+35 := by
      simp [nextNat,pc34]
    have up : (nextNat (run code input t) 105 (j+1)).status=.running := lr
    simp only [step,nxt,jump3,up,ne_eq,not_true_eq_false,if_false]
  by_cases hm : m=1
  · have decision : a = {s with pc:=entry+34} := by
      rw [show a=step code s from nat_chunk code input time]
      simp [step,s,pc,live,first,r76,r63,hm]
    have hp : a.pc=entry+34 := by rw [decision]
    have hl : a.status=.running := by rw [decision]; exact live
    have q105 : a.naturals 105=j := by rw [decision]; exact r105
    have q63 : a.naturals 63=1 := by rw [decision]; exact r63
    have final := tail (time+1) hp hl q105 q63
    dsimp only
    rw [if_pos hm]
    refine ⟨3,?_⟩
    rw [show time+3=(time+1)+2 by omega,final]
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
    rw [show run code input (time+1)={s with pc:=entry+34} from decision]
    refine ⟨rfl,live,by simp [nextNat],?_,?_,rfl,le_max_left _ _,fun _ _ ↦ rfl⟩
    · intro i hi
      exact Function.update_of_ne (by omega) _ _
    · exact stored.transport (by rfl) (by rfl) (fun _ _ ↦ rfl) (fun i hi ↦ by
        have bound : 132≤factorNatBase C := by unfold factorNatBase C; omega
        change factorNatBase C ≤ i at hi
        exact Function.update_of_ne (by omega) _ _)
  · have wne : w≠1 := mt (monic_width_one m mono).mp hm
    have decision : a={s with pc:=entry+1} := by
      rw [show a=step code s from nat_chunk code input time]
      have ne : m.natDegree≠0 := fun h ↦ wne (by simp [w,h])
      simp [step,s,pc,live,first,r76,r63,ne]
    let b := run code input (time+5)
    have setup : b=afterControls a sfdEmitControls := by
      have bp : a.pc=entry+1 := by rw [decision]
      have bl : a.status=.running := by rw [decision]; exact live
      simpa only [show time+1+sfdEmitControls.length=time+5 by rfl] using
        controls_on_run code input (time+1) (entry+1) sfdEmitControls controls bp bl
    have same (i : ℕ) (h60 : i≠60) (h67 : i≠67) (h77 : i≠77) (h112 : i≠112) :
        b.naturals i=s.naturals i := by
      rw [setup,decision]
      simp [afterControls,sfdEmitControls,Assignment.apply,nextNat,
        Function.update_of_ne h60,Function.update_of_ne h67,
        Function.update_of_ne h77,Function.update_of_ne h112]
    have bp : b.pc=entry+5 := by rw [setup,decision]; rfl
    have bl : b.status=.running := by rw [setup,decision]; exact live
    have b60 : b.naturals 60=C := by
      rw [setup,decision]
      simp [afterControls,sfdEmitControls,Assignment.apply,nextNat,s,r101,C]
    have b112 : b.naturals 112=n := by
      rw [setup,decision]
      simp [afterControls,sfdEmitControls,Assignment.apply,nextNat,s,r60,r62]
    have b77 : b.naturals 77=j*scale := by
      rw [setup,decision]
      simp [afterControls,sfdEmitControls,Assignment.apply,nextNat,s,r105,r104]
    have bf : b.fields=s.fields := by rw [setup,decision]; rfl
    have bo : b.fieldOps=s.fieldOps := by rw [setup,decision]; rfl
    have bsp : b.fieldSpace=s.fieldSpace := by rw [setup,decision]; rfl
    have kept : StoredFactors b C L := stored.transport
      (same 74 (by decide) (by decide) (by decide) (by decide))
      (same 75 (by decide) (by decide) (by decide) (by decide))
      (fun i _ ↦ congrFun bf i) (fun i hi ↦ by
        have high : 132≤factorNatBase C := by unfold factorNatBase C; omega
        change factorNatBase C ≤ i at hi
        exact same i (by omega) (by omega) (by omega) (by omega))
    let T := time+5+22+6*w
    let c := run code input T
    have D : AppendFactorResult b c (entry+32) C (factorFields L).length (factorNaturals L).length w (j*scale) := by
      exact appendFactor_correct code input (time+5) (entry+5) (entry+32)
        C (factorFields L).length (factorNaturals L).length w (j*scale) (by dsimp [C,w]; omega)
        app bp bl b60
        ((same 62 (by decide) (by decide) (by decide) (by decide)).trans r62)
        ((same 63 (by decide) (by decide) (by decide) (by decide)).trans r63)
        kept.fieldCount kept.naturalCount
        ((same 76 (by decide) (by decide) (by decide) (by decide)).trans r76) b77
    have capN : 132≤factorNatBase C := by unfold factorNatBase C; omega
    have c112 : c.naturals 112=n :=
      (D.naturalFrame _ (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)).trans b112
    have c62 : c.naturals 62=0 :=
      (D.outerRegisters 62 (by decide) (by decide)).trans
        ((same 62 (by decide) (by decide) (by decide) (by decide)).trans r62)
    have c63 : c.naturals 63=1 :=
      (D.outerRegisters 63 (by decide) (by decide)).trans
        ((same 63 (by decide) (by decide) (by decide) (by decide)).trans r63)
    have c105 : c.naturals 105=j :=
      (D.naturalFrame _ (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)).trans
        ((same 105 (by decide) (by decide) (by decide) (by decide)).trans r105)
    let d := run code input (T+2)
    have dEq : d={nextNat c 60 n with pc:=entry+34} := by
      simp only [d,show T+2=(T+1)+1 by omega,nat_chunk code input]
      have before : step code c=nextNat c 60 n := by
        simp [step,D.pc,D.live,jump0,c112,c62]
      rw [before]
      have addr : (nextNat c 60 n).pc=entry+33 := by simp [nextNat,D.pc]
      have ll : (nextNat c 60 n).status=.running := D.live
      simp only [step,ll,addr,jump1,ne_eq,not_true_eq_false,if_false]
    have d105 : d.naturals 105=j := by rw [dEq]; simpa [nextNat] using c105
    have d63 : d.naturals 63=1 := by rw [dEq]; simpa [nextNat] using c63
    have finish := tail (T+2) (by change d.pc=_; rw [dEq]) (by change d.status=_; rw [dEq]; exact D.live)
      d105 d63
    have preserved : StoredFactors c C (L++[(m,j*scale)]) :=
      D.stores kept (fun i hi ↦ by rw [bf]; exact data i hi)
    have count : (factorFields (L++[(m,j*scale)])).length=(factorFields L).length+w := by
      simp [factorFields,List.map_append,List.flatten_append,polynomialCoefficients,w] <;> omega
    dsimp only
    rw [if_neg hm]
    refine ⟨5+22+6*w+2+2,?_⟩
    rw [show time+(5+22+6*w+2+2)=(T+2)+2 by unfold T; omega,finish]
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
    rw [show run code input (T+2)={nextNat c 60 n with pc:=entry+34} from dEq]
    refine ⟨rfl,D.live,by simp [nextNat],?_,?_,D.charge.trans bo,?_,?_⟩
    · intro i hi
      have i105 : i≠105 := by omega
      by_cases ie : i=60
      · subst i
        simpa [nextNat] using r60.symm
      · simp only [nextNat,Function.update_of_ne i105,Function.update_of_ne ie]
        have first := D.naturalFrame i (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        exact first.trans (same i ie (by omega) (by omega) (by omega))
    · apply preserved.transport
      · rfl
      · rfl
      · intro i hi
        rfl
      · intro i hi
        simp only [nextNat,Function.update_of_ne (show i≠105 by omega),
          Function.update_of_ne (show i≠60 by omega)]
    · rw [count]
      change c.fieldSpace ≤ max s.fieldSpace (factorFieldBase C+((factorFields L).length+w))
      rw [←bsp,←Nat.add_assoc]
      exact D.space
    · intro i hi
      change i < factorFieldBase C at hi
      exact (D.fieldFrame i (Or.inl (hi.trans_le (Nat.le_add_right _ _)))).trans (congrFun bf i)

end ANTLocal.Ch20.SquarefreeKernels
end

@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM
  ANTLocal.Ch20.Proposal.RIP ANTLocal.Ch20.DdfMachine

namespace ANTLocal.Ch20.SquarefreeKernels

def sfdBufferControls (destination source size : ℕ) : List Assignment :=
  [.add 67 destination 62,.add 68 source 62,.add 69 size 62]

/-- Prepare a concrete frame-preserving copy/clear loop from protected control
registers. All charges of the current program are carried on its own clock. -/
def sfdBufferCode (entry destination source size : ℕ) (copy : Bool) : Program :=
  controlTape (sfdBufferControls destination source size) ++ bufferTape (entry+3) copy

theorem sfdBufferCode_length (entry destination source size : ℕ) (copy : Bool) :
    (sfdBufferCode entry destination source size copy).length=9 := by cases copy <;> rfl

structure SfdBufferResult {F : Type*} [Field F] (s z : FieldRAM.State F)
    (entry dst src w : ℕ) (copy : Bool) : Prop where
  pc : z.pc=entry+9
  live : z.status=.running
  ops : z.fieldOps=s.fieldOps
  space : z.fieldSpace≤max s.fieldSpace (if copy then max (dst+w) (src+w) else dst+w)
  nats : ∀ i, i≠67 → i≠68 → i≠69 → z.naturals i=s.naturals i
  data : ∀ i < w, z.fields (dst+i)=if copy then s.fields (src+i) else 0
  frame : ∀ i, i < dst ∨ dst+w ≤ i → z.fields i=s.fields i

set_option maxHeartbeats 1200000 in
theorem sfdBufferCode_executes {F : Type*} [Field F] [Fintype F]
    (code : Program) (input : Input F) (time entry d s k dst src w : ℕ) (copy : Bool)
    (hs67 : s≠67) (hk67 : k≠67) (hk68 : k≠68)
    (get : ∀ i<9, code[entry+i]?=(sfdBufferCode entry d s k copy)[i]?)
    (pc : (run code input time).pc=entry) (live : (run code input time).status=.running)
    (zero : (run code input time).naturals 62=0)
    (one : (run code input time).naturals 63=1)
    (rD : (run code input time).naturals d=dst)
    (rS : (run code input time).naturals s=src)
    (rW : (run code input time).naturals k=w)
    (apart : copy=true → dst+w≤src ∨ src+w≤dst) :
    SfdBufferResult (run code input time) (run code input (time+3+(6*w+1))) entry dst src w copy := by
  let a := run code input time
  let b := run code input (time+3)
  let xs := sfdBufferControls d s k
  have getControls : ∀ i<xs.length, code[entry+i]?=(controlTape xs)[i]? := by
    intro i hi
    rw [get i (by change i<3 at hi; omega),sfdBufferCode,
      List.getElem?_append_left (show i<(controlTape xs).length from hi)]
  have getLoop : ∀ i<6, code[entry+3+i]?=(bufferTape (entry+3) copy)[i]? := by
    intro i hi
    rw [Nat.add_assoc,get (3+i) (by omega),sfdBufferCode,
      List.getElem?_append_right (show (controlTape xs).length≤3+i from by change 3≤3+i;omega),
      show (controlTape xs).length=3 from rfl,Nat.add_sub_cancel_left]
  have setup : b=afterControls a xs := controls_on_run code input time entry xs getControls pc live
  have nats (i : ℕ) (i67 : i≠67) (i68 : i≠68) (i69 : i≠69) :
      b.naturals i=a.naturals i := by
    rw [setup]
    simp [xs,sfdBufferControls,afterControls,Assignment.apply,nextNat,
      Function.update_of_ne i67,Function.update_of_ne i68,Function.update_of_ne i69]
  have ready : BufferEntry b (entry+3) dst src w := by
    refine ⟨?_,?_,?_,?_,?_,(nats 62 (by decide) (by decide) (by decide)).trans zero,
      (nats 63 (by decide) (by decide) (by decide)).trans one⟩
    · have ap : a.pc=entry := pc
      rw [setup]
      simp [xs,sfdBufferControls,afterControls,Assignment.apply,nextNat,ap,Nat.add_assoc]
    · rw [setup];exact live
    · have nd : a.naturals d=dst := rD
      have z : a.naturals 62=0 := zero
      rw [setup]
      simp [xs,sfdBufferControls,afterControls,Assignment.apply,nextNat,nd,z]
    · have ns : a.naturals s=src := rS
      have z : a.naturals 62=0 := zero
      rw [setup]
      simp [xs,sfdBufferControls,afterControls,Assignment.apply,nextNat,
        Function.update_of_ne hs67,ns,z]
    · have nk : a.naturals k=w := rW
      have z : a.naturals 62=0 := zero
      rw [setup]
      simp [xs,sfdBufferControls,afterControls,Assignment.apply,nextNat,
        Function.update_of_ne hk67,Function.update_of_ne hk68,nk,z]
  have step := buffer_on_run code input (time+3) (entry+3) dst src w copy getLoop ready apart
  have bs : b.fieldSpace=a.fieldSpace := by rw [setup];rfl
  have bo : b.fieldOps=a.fieldOps := by rw [setup];rfl
  have bf : b.fields=a.fields := by rw [setup];rfl
  refine ⟨by simpa only [Nat.add_assoc,Nat.reduceAdd] using step.pc,step.live,
    step.charge.trans bo,bs ▸ step.room,?_,?_,?_⟩
  · intro i x y z
    exact (step.registers i x y z).trans (nats i x y z)
  · intro i hi
    calc
      (run code input (time+3+(6*w+1))).fields (dst+i) =
        (if copy then b.fields (src+i) else 0) := step.output i hi
      _ = _ := by rw [bf]
  · intro i hi
    exact (step.frame i hi).trans (congrFun bf i)

end ANTLocal.Ch20.SquarefreeKernels
end

@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM
  ANTLocal.Ch20.Proposal.RIP ANTLocal.Ch20.DdfMachine

namespace ANTLocal.Ch20.SquarefreeKernels

attribute [local irreducible] ANTLocal.Computation.FieldRAM.run

def sfdEmitPort (entry resume : ℕ) : Program :=
  sfdBufferCode entry 62 115 114 true ++ [.natAdd 76 114 62] ++ sfdEmitCode (entry+10) resume

set_option maxHeartbeats 2800000 in
theorem sfdEmitPort_executes {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (P : Program) (input : Input F) (time entry resume N n j scale A : ℕ)
    (m : F[X]) (L : List (F[X] × ℕ)) (mono : m.Monic) (size : m.natDegree ≤ N)
    (get : ∀ i<46, P[entry+i]?=(sfdEmitPort entry resume)[i]?)
    (pc : (run P input time).pc=entry) (live : (run P input time).status=.running)
    (r60 : (run P input time).naturals 60=n)
    (r62 : (run P input time).naturals 62=0) (r63 : (run P input time).naturals 63=1)
    (r101 : (run P input time).naturals 101=N)
    (r104 : (run P input time).naturals 104=scale)
    (r105 : (run P input time).naturals 105=j)
    (r114 : (run P input time).naturals 114=m.natDegree+1)
    (r115 : (run P input time).naturals 115=A)
    (fitA : m.natDegree+1 ≤ A) (fits : A+(m.natDegree+1) ≤ factorFieldBase (N+16))
    (data : ∀ i<m.natDegree+1, (run P input time).fields (A+i)=m.coeff i)
    (stored : StoredFactors (run P input time) (N+16) L) :
    let out := if m=1 then L else L++[(m,j*scale)]
    ∃ fuel, let s := run P input time
      let z := run P input (time+fuel)
      z.pc=resume ∧ z.status=.running ∧ z.naturals 105=j+1 ∧
      (∀ i, i=60 ∨ i=62 ∨ i=63 ∨ i=93 ∨ (101 ≤ i ∧ i ≤ 131 ∧ i ≠ 105 ∧ i ≠ 112) →
        z.naturals i=s.naturals i) ∧
      StoredFactors z (N+16) out ∧ z.fieldOps=s.fieldOps ∧
      z.fieldSpace ≤ max s.fieldSpace (factorFieldBase (N+16)+(factorFields out).length) ∧
      (∀ i, m.natDegree+1 ≤ i → i<factorFieldBase (N+16) → z.fields i=s.fields i) := by
  classical
  let width := m.natDegree+1
  let C := N+16
  let s := run P input time
  let t := time+3+(6*width+1)
  let x := run P input t
  let y := run P input (t+1)
  let b := sfdBufferCode entry 62 115 114 true
  let k : Program := [.natAdd 76 114 62]
  let e := sfdEmitCode (entry+10) resume
  have lenB : b.length=9 := rfl
  have lenK : k.length=1 := rfl
  have lenE : e.length=36 := rfl
  have flat : sfdEmitPort entry resume=b++k++e := rfl
  have getB : ∀ i<9, P[entry+i]?=b[i]? := by
    intro i hi
    rw [get i (by omega),flat,List.append_assoc,List.getElem?_append_left (lenB.symm ▸ hi)]
  have getK : P[entry+9]?=some (.natAdd 76 114 62) := by
    have g := ddf_fetch P b k e entry (fun j hj ↦ by
      rw [get j (by simpa [lenB,lenK,lenE] using hj),flat]) 0 (by decide)
    have head : k[0]?=some (.natAdd 76 114 62) := rfl
    simpa only [lenB,Nat.add_zero,head] using g
  have getE : ∀ i<36, P[entry+10+i]?=e[i]? := by
    intro i hi
    have g := ddf_fetch P (b++k) e [] entry (fun j hj ↦ by
      rw [List.append_nil] at hj ⊢
      rw [get j (by simpa [lenB,lenK,lenE] using hj),flat]) i (lenE.symm ▸ hi)
    simpa only [List.length_append,lenB,lenK,Nat.reduceAdd] using g
  have copied : SfdBufferResult s x entry 0 A width true :=
    sfdBufferCode_executes P input time entry 62 115 114 0 A width true (by decide) (by decide)
      (by decide) getB pc live r62 r63 r62 r115 r114 (fun _ ↦ Or.inl (by rw [Nat.zero_add]; exact fitA))
  have readyZero : x.naturals 62=0 := (copied.nats _ (by decide) (by decide) (by decide)).trans r62
  have readyWidth : x.naturals 114=width := (copied.nats _ (by decide) (by decide) (by decide)).trans r114
  have setup : y=nextNat x 76 width := by
    change run P input (t+1)=nextNat x 76 width
    rw [run]
    change step P x=nextNat x 76 width
    simp [step,copied.live,copied.pc,getK,readyWidth,readyZero]
  have nextPC : y.pc=entry+10 := by rw [setup];simp [nextNat,copied.pc]
  have running : y.status=.running := by rw [setup];exact copied.live
  have tagWidth : y.naturals 76=width := by rw [setup];simp [nextNat]
  have regs (i : ℕ) (h67 : i ≠ 67) (h68 : i ≠ 68) (h69 : i ≠ 69) (h76 : i ≠ 76) :
      y.naturals i=s.naturals i := by
    rw [setup]
    exact (Function.update_of_ne h76 _ _).trans (copied.nats i h67 h68 h69)
  have keep (i : ℕ) (hi : width ≤ i) : y.fields i=s.fields i := by
    rw [setup]
    exact copied.frame i (Or.inr (by simpa using hi))
  have dataM (i : ℕ) (hi : i<width) : y.fields i=m.coeff i := by
    rw [setup]
    change x.fields i=m.coeff i
    have eq := copied.data i hi
    have c : x.fields i = s.fields (A+i) := by simpa only [Nat.zero_add,if_true] using eq
    exact c.trans (data i hi)
  have still : StoredFactors y C L :=
    stored.transport (regs _ (by decide) (by decide) (by decide) (by decide))
      (regs _ (by decide) (by decide) (by decide) (by decide))
      (fun i hi ↦ keep i (by change factorFieldBase C ≤ i at hi; unfold factorFieldBase C at hi; omega))
      (fun i hi ↦ by
        change factorNatBase C ≤ i at hi
        unfold factorNatBase C at hi
        exact regs i (by omega) (by omega) (by omega) (by omega))
  obtain ⟨ticks,u,running',jnext,nat,fields,charge,space,mem⟩ :=
    sfdEmitCode_executes P input (t+1) (entry+10) resume N n j scale L m mono size getE nextPC running
      ((regs _ (by decide) (by decide) (by decide) (by decide)).trans r60)
      ((regs _ (by decide) (by decide) (by decide) (by decide)).trans r62)
      ((regs _ (by decide) (by decide) (by decide) (by decide)).trans r63)
      tagWidth ((regs _ (by decide) (by decide) (by decide) (by decide)).trans r101)
      ((regs _ (by decide) (by decide) (by decide) (by decide)).trans r104)
      ((regs _ (by decide) (by decide) (by decide) (by decide)).trans r105) dataM still
  let elapsed := 3+(6*width+1)+1+ticks
  have timeEq : time+elapsed=(t+1)+ticks := by unfold elapsed t;omega
  refine ⟨elapsed,?_⟩
  dsimp only
  rw [timeEq]
  refine ⟨u,running',jnext,?_,fields,charge.trans (show y.fieldOps=s.fieldOps by rw [setup];exact copied.ops),
    ?_,fun i hi hf ↦ (mem i hf).trans (keep i hi)⟩
  · intro i hi
    have allows : i<49 ∨ i=60 ∨ i=62 ∨ i=63 ∨ i=93 ∨ (101 ≤ i ∧ i ≤ 131 ∧ i ≠ 105 ∧ i ≠ 112) := by omega
    exact (nat i allows).trans (regs i (by omega) (by omega) (by omega) (by omega))
  · apply space.trans
    apply max_le
    · have bound : y.fieldSpace ≤ max s.fieldSpace (A+width) := by
        rw [setup]
        change x.fieldSpace ≤ _
        simpa only [if_true,Nat.zero_add,max_eq_right (by omega : width ≤ A+width)] using copied.space
      exact bound.trans (max_le_max_left _ (fits.trans (Nat.le_add_right _ _)))
    · exact le_max_right _ _

end ANTLocal.Ch20.SquarefreeKernels
end

@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM
  ANTLocal.Ch20.Proposal.RIP ANTLocal.Ch20.DdfMachine

namespace ANTLocal.Ch20.SquarefreeKernels

attribute [local irreducible] ANTLocal.Computation.FieldRAM.run

def sfdRepackControls : List Assignment :=
  [.add 0 120 62,.add 1 119 62,.sub 60 117 63]

/-- Install the preserved quotient and monic GCD as the next pair. A degree
zero GCD selects the exterior loop, with the consumed quotient left in place. -/
def sfdRepackCode (entry again exit : ℕ) : Program :=
  sfdBufferCode entry 62 62 120 false ++
    sfdBufferCode (entry+9) 62 116 117 true ++
    sfdBufferCode (entry+18) 120 118 119 true ++
    controlTape sfdRepackControls ++ [.branchNatEq 1 63 exit again]

structure SfdRepacked {F : Type*} [Field F] (s z : FieldRAM.State F)
    (again exit cap left right : ℕ) (a b : F[X]) : Prop where
  live : z.status=.running
  pc : z.pc=(if b.natDegree=0 then exit else again)
  capRegister : z.naturals 0=cap
  rightWidth : z.naturals 1=b.natDegree+1
  residueDegree : z.naturals 60=a.natDegree
  first : ∀ i < cap, z.fields i=a.coeff i
  second : ∀ i ≤ b.natDegree, z.fields (cap+i)=b.coeff i
  nats : ∀ i, 2 ≤ i → i ≠ 60 → i ≠ 67 → i ≠ 68 → i ≠ 69 → z.naturals i=s.naturals i
  high : ∀ i, 2*cap ≤ i → z.fields i=s.fields i
  ops : z.fieldOps=s.fieldOps
  space : z.fieldSpace ≤ max s.fieldSpace (max (left+(a.natDegree+1)) (right+(b.natDegree+1)))

set_option maxHeartbeats 3500000 in
theorem sfdRepackCode_executes {F : Type*} [Field F] [Fintype F]
    (P : Program) (input : Input F) (time entry again exit cap A B : ℕ) (a b : F[X])
    (r0 : (run P input time).pc=entry) (run0 : (run P input time).status=.running)
    (z0 : (run P input time).naturals 62=0) (o : (run P input time).naturals 63=1)
    (rA : (run P input time).naturals 116=A) (wA : (run P input time).naturals 117=a.natDegree+1)
    (rB : (run P input time).naturals 118=B) (wB : (run P input time).naturals 119=b.natDegree+1)
    (C : (run P input time).naturals 120=cap)
    (fitA : a.natDegree+1 ≤ cap) (fitB : b.natDegree+1 ≤ cap)
    (farA : 2*cap ≤ A) (farB : 2*cap ≤ B)
    (first : ∀ i ≤ a.natDegree, (run P input time).fields (A+i)=a.coeff i)
    (second : ∀ i ≤ b.natDegree, (run P input time).fields (B+i)=b.coeff i)
    (get : ∀ i<31, P[entry+i]?=(sfdRepackCode entry again exit)[i]?) :
    let t := time+3+(6*cap+1)+3+(6*(a.natDegree+1)+1)+3+(6*(b.natDegree+1)+1)+3+1
    SfdRepacked (run P input time) (run P input t) again exit cap A B a b := by
  let x := sfdBufferCode entry 62 62 120 false
  let y := sfdBufferCode (entry+9) 62 116 117 true
  let z := sfdBufferCode (entry+18) 120 118 119 true
  let c := controlTape sfdRepackControls
  let j : Program := [.branchNatEq 1 63 exit again]
  have lenX : x.length=9 := rfl
  have lenY : y.length=9 := rfl
  have lenZ : z.length=9 := rfl
  have lenC : c.length=3 := rfl
  have lenJ : j.length=1 := rfl
  have join : sfdRepackCode entry again exit=x++y++z++c++j := rfl
  have getX : ∀ i<9, P[entry+i]?=x[i]? := by
    intro i hi
    rw [get i (by omega),join,List.append_assoc,List.append_assoc,List.append_assoc,
      List.getElem?_append_left (lenX.symm ▸ hi)]
  have getY : ∀ i<9, P[entry+9+i]?=y[i]? := by
    intro i hi
    have result := ddf_fetch P x y (z++c++j) entry (fun k hk ↦ by
      rw [get k (by simpa [lenX,lenY,lenZ,lenC,lenJ] using hk),join]
      simp only [List.append_assoc]) i (lenY.symm ▸ hi)
    simpa only [lenX] using result
  have getZ : ∀ i<9, P[entry+18+i]?=z[i]? := by
    intro i hi
    have result := ddf_fetch P (x++y) z (c++j) entry (fun k hk ↦ by
      rw [get k (by simpa [lenX,lenY,lenZ,lenC,lenJ] using hk),join]
      simp only [List.append_assoc]) i (lenZ.symm ▸ hi)
    simpa only [List.length_append,lenX,lenY,Nat.reduceAdd] using result
  have getC : ∀ i<sfdRepackControls.length, P[entry+27+i]?=c[i]? := by
    intro i hi
    have result := ddf_fetch P (x++y++z) c j entry (fun k hk ↦ by
      rw [get k (by simpa [lenX,lenY,lenZ,lenC,lenJ] using hk),join]) i (show i<c.length from hi)
    simpa only [List.length_append,lenX,lenY,lenZ,Nat.reduceAdd] using result
  have getJ : P[entry+30]?=some (.branchNatEq 1 63 exit again) := by
    have result := ddf_fetch P (x++y++z++c) j [] entry (fun k hk ↦ by
      rw [List.append_nil] at hk ⊢
      rw [get k (by simpa [lenX,lenY,lenZ,lenC,lenJ] using hk),join]) 0 (by rw [lenJ]; decide)
    have eq : j[0]?=some (.branchNatEq 1 63 exit again) := rfl
    simpa only [List.length_append,lenX,lenY,lenZ,lenC,Nat.reduceAdd,Nat.add_zero,eq] using result
  let t1 := time+3+(6*cap+1)
  let t2 := t1+3+(6*(a.natDegree+1)+1)
  let t3 := t2+3+(6*(b.natDegree+1)+1)
  let t4 := t3+3
  let S := run P input time
  let R1 := run P input t1
  let R2 := run P input t2
  let R3 := run P input t3
  let R4 := run P input t4
  have h1 : SfdBufferResult S R1 entry 0 0 cap false :=
    sfdBufferCode_executes P input time entry 62 62 120 0 0 cap false
      (by decide) (by decide) (by decide) getX r0 run0 z0 o z0 z0 C (fun h ↦ Bool.noConfusion h)
  have n1 (i : ℕ) (h : i ≠ 67) (k : i ≠ 68) (l : i ≠ 69) : R1.naturals i=S.naturals i :=
    h1.nats i h k l
  have h2 : SfdBufferResult R1 R2 (entry+9) 0 A (a.natDegree+1) true :=
    sfdBufferCode_executes P input t1 (entry+9) 62 116 117 0 A (a.natDegree+1) true
      (by decide) (by decide) (by decide) getY h1.pc h1.live
      ((n1 62 (by decide) (by decide) (by decide)).trans z0)
      ((n1 63 (by decide) (by decide) (by decide)).trans o)
      ((n1 62 (by decide) (by decide) (by decide)).trans z0)
      ((n1 116 (by decide) (by decide) (by decide)).trans rA)
      ((n1 117 (by decide) (by decide) (by decide)).trans wA)
      (fun _ ↦ Or.inl (by omega))
  have n2 (i : ℕ) (h : i ≠ 67) (k : i ≠ 68) (l : i ≠ 69) : R2.naturals i=S.naturals i :=
    (h2.nats i h k l).trans (n1 i h k l)
  have p2 : R2.pc=entry+18 := by simpa only [Nat.add_assoc,Nat.reduceAdd] using h2.pc
  have h3 : SfdBufferResult R2 R3 (entry+18) cap B (b.natDegree+1) true :=
    sfdBufferCode_executes P input t2 (entry+18) 120 118 119 cap B (b.natDegree+1) true
      (by decide) (by decide) (by decide) getZ p2 h2.live
      ((n2 62 (by decide) (by decide) (by decide)).trans z0)
      ((n2 63 (by decide) (by decide) (by decide)).trans o)
      ((n2 120 (by decide) (by decide) (by decide)).trans C)
      ((n2 118 (by decide) (by decide) (by decide)).trans rB)
      ((n2 119 (by decide) (by decide) (by decide)).trans wB)
      (fun _ ↦ Or.inl (by omega))
  have n3 (i : ℕ) (h : i ≠ 67) (k : i ≠ 68) (l : i ≠ 69) : R3.naturals i=S.naturals i :=
    (h3.nats i h k l).trans (n2 i h k l)
  have p3 : R3.pc=entry+27 := by simpa only [Nat.add_assoc,Nat.reduceAdd] using h3.pc
  have c4 : R4=afterControls R3 sfdRepackControls :=
    controls_on_run P input t3 (entry+27) sfdRepackControls getC p3 h3.live
  have n4 (i : ℕ) (h : i ≠ 67) (k : i ≠ 68) (l : i ≠ 69) (a : i ≠ 0) (b : i ≠ 1) (d : i ≠ 60) :
      R4.naturals i=S.naturals i := by
    rw [c4]
    simpa [sfdRepackControls,afterControls,Assignment.apply,nextNat,
      Function.update_of_ne a,Function.update_of_ne b,Function.update_of_ne d] using n3 i h k l
  have leftCap : R3.naturals 120=cap := (n3 120 (by decide) (by decide) (by decide)).trans C
  have ng : R3.naturals 119=b.natDegree+1 := (n3 119 (by decide) (by decide) (by decide)).trans wB
  have nf : R3.naturals 117=a.natDegree+1 := (n3 117 (by decide) (by decide) (by decide)).trans wA
  have zero : R3.naturals 62=0 := (n3 62 (by decide) (by decide) (by decide)).trans z0
  have one : R3.naturals 63=1 := (n3 63 (by decide) (by decide) (by decide)).trans o
  have pp : R4.pc=entry+30 := by
    rw [c4]
    simp [afterControls,sfdRepackControls,Assignment.apply,nextNat,p3,Nat.add_assoc]
  have ll : R4.status=.running := by rw [c4];exact h3.live
  have c0 : R4.naturals 0=cap := by
    rw [c4]
    simp [afterControls,sfdRepackControls,Assignment.apply,nextNat,leftCap,zero]
  have c1 : R4.naturals 1=b.natDegree+1 := by
    rw [c4]
    simp [afterControls,sfdRepackControls,Assignment.apply,nextNat,ng,zero]
  have c60 : R4.naturals 60=a.natDegree := by
    rw [c4]
    simp [afterControls,sfdRepackControls,Assignment.apply,nextNat,nf,one]
  have c63 : R4.naturals 63=1 := (n4 63 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans o
  have row : run P input (t4+1) = {R4 with pc:=if b.natDegree=0 then exit else again} := by
    rw [run]
    change step P R4 = _
    simp [step,pp,ll,getJ,c1,c63]
  have fields : R4.fields=R3.fields := by rw [c4];rfl
  have charge : R4.fieldOps=R3.fieldOps := by rw [c4];rfl
  have span : R4.fieldSpace=R3.fieldSpace := by rw [c4];rfl
  change SfdRepacked S (run P input (t4+1)) again exit cap A B a b
  rw [row]
  refine ⟨ll,rfl,c0,c1,c60,?_,?_,?_,?_,
    charge.trans (h3.ops.trans (h2.ops.trans h1.ops)),?_⟩
  · intro i hi
    change R4.fields i=a.coeff i
    rw [fields,h3.frame _ (Or.inl hi)]
    by_cases incl : i<a.natDegree+1
    · have loaded := h2.data i incl
      simp only [Nat.zero_add,if_true] at loaded
      rw [loaded,h1.frame _ (Or.inr (by omega))]
      exact first i (by omega)
    · rw [h2.frame _ (Or.inr (by omega))]
      have cleared := h1.data i hi
      simp only [Nat.zero_add,if_false,Bool.false_eq_true] at cleared
      rw [cleared,coeff_eq_zero_of_natDegree_lt (by omega)]
  · intro i hi
    change R4.fields (cap+i)=b.coeff i
    rw [fields,h3.data _ (by omega)]
    simp only [if_true]
    rw [h2.frame _ (Or.inr (by omega)),h1.frame _ (Or.inr (by omega))]
    exact second i hi
  · intro i lo nz a b c
    exact n4 i a b c (by omega) (by omega) nz
  · intro i hi
    change R4.fields i=S.fields i
    rw [fields,h3.frame _ (Or.inr (by omega)),h2.frame _ (Or.inr (by omega)),
      h1.frame _ (Or.inr (by omega))]
  · rw [span]
    have capR : cap ≤ max (A+(a.natDegree+1)) (B+(b.natDegree+1)) := by
      omega
    have lim1 : R1.fieldSpace ≤ max S.fieldSpace (max (A+(a.natDegree+1)) (B+(b.natDegree+1))) :=
      (by simpa only [Bool.false_eq_true,if_false,Nat.zero_add] using h1.space :
        R1.fieldSpace ≤ max S.fieldSpace cap).trans (max_le_max_left _ capR)
    have lim2 : R2.fieldSpace ≤ max S.fieldSpace (max (A+(a.natDegree+1)) (B+(b.natDegree+1))) := by
      apply h2.space.trans
      apply max_le lim1
      simp only [if_true]
      apply max_le
      · exact (by omega : 0+(a.natDegree+1) ≤ A+(a.natDegree+1)).trans (le_max_left .. |>.trans (le_max_right ..))
      · exact le_max_left .. |>.trans (le_max_right ..)
    apply h3.space.trans
    apply max_le lim2
    simp only [if_true]
    apply max_le
    · exact (by omega : cap+(b.natDegree+1) ≤ B+(b.natDegree+1)).trans (le_max_right .. |>.trans (le_max_right ..))
    · exact le_max_right .. |>.trans (le_max_right ..)

end ANTLocal.Ch20.SquarefreeKernels
end

@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM
  ANTLocal.Ch20.Proposal.RIP ANTLocal.Ch20.DdfMachine
namespace ANTLocal.Ch20.SquarefreeKernels

attribute [local irreducible] ANTLocal.Computation.FieldRAM.run

def preparePeelWidths : List Assignment := [.add 112 119 62, .add 122 117 62]

def copyPeelOperandsCode (entry : ℕ) : Program :=
  sfdBufferCode entry 121 116 117 true ++
    sfdBufferCode (entry+9) 111 118 119 true ++ controlTape preparePeelWidths

structure SfdPeelAddresses {F : Type*} (s : FieldRAM.State F) (cap : ℕ) : Prop where
  tBank : s.naturals 116=2*cap+2
  gBank : s.naturals 118=3*cap+2
  divT : s.naturals 121=4*cap+2
  divG : s.naturals 111=5*cap+2
  factor : s.naturals 115=6*cap+2
  scratchG : s.naturals 113=7*cap+2
  scratchT : s.naturals 123=7*cap+3
  capacity : s.naturals 120=cap

structure SfdPeelCopied {F : Type*} [Field F] (s z : FieldRAM.State F)
    (entry cap : ℕ) (a b : F[X]) : Prop where
  pc : z.pc=entry+20
  live : z.status=.running
  tWidth : z.naturals 122=a.natDegree+1
  gWidth : z.naturals 112=b.natDegree+1
  control : ∀ i, i ≠ 67 → i ≠ 68 → i ≠ 69 → i ≠ 112 → i ≠ 122 → z.naturals i=s.naturals i
  aDiv : ∀ i ≤ a.natDegree, z.fields (4*cap+2+i)=a.coeff i
  bDiv : ∀ i ≤ b.natDegree, z.fields (5*cap+2+i)=b.coeff i
  fields : ∀ i, i < 4*cap+2 ∨ 6*cap+2 ≤ i → z.fields i=s.fields i
  ops : z.fieldOps=s.fieldOps
  room : z.fieldSpace ≤ max s.fieldSpace (6*cap+2)

set_option maxHeartbeats 3200000 in
-- Compose the two copies and the width assignments at a single clock.
theorem copyPeelOperands_executes {F : Type*} [Field F] [Fintype F]
    (P : Program) (input : Input F) (time entry cap : ℕ) (a b : F[X])
    (get : ∀ i < 20, P[entry+i]?=(copyPeelOperandsCode entry)[i]?)
    (pc : (run P input time).pc=entry) (live : (run P input time).status=.running)
    (addr : SfdPeelAddresses (run P input time) cap)
    (r62 : (run P input time).naturals 62=0) (r63 : (run P input time).naturals 63=1)
    (r117 : (run P input time).naturals 117=a.natDegree+1)
    (r119 : (run P input time).naturals 119=b.natDegree+1)
    (fitA : a.natDegree+1 ≤ cap) (fitB : b.natDegree+1 ≤ cap)
    (dataA : ∀ i ≤ a.natDegree, (run P input time).fields (2*cap+2+i)=a.coeff i)
    (dataB : ∀ i ≤ b.natDegree, (run P input time).fields (3*cap+2+i)=b.coeff i) :
    let ticks := 3+(6*(a.natDegree+1)+1)+3+(6*(b.natDegree+1)+1)+2
    SfdPeelCopied (run P input time) (run P input (time+ticks)) entry cap a b := by
  let x := sfdBufferCode entry 121 116 117 true
  let y := sfdBufferCode (entry+9) 111 118 119 true
  let c := controlTape preparePeelWidths
  have lx : x.length=9 := rfl
  have ly : y.length=9 := rfl
  have lc : c.length=2 := rfl
  have whole : copyPeelOperandsCode entry=x++y++c := rfl
  have fetch : ∀ i<(x++y++c).length, P[entry+i]?=(x++y++c)[i]? := by
    intro i hi
    have lim : (x++y++c).length=20 := by simp [lx,ly,lc]
    rw [←whole]
    exact get i (lim ▸ hi)
  have getX : ∀ i < 9, P[entry+i]?=x[i]? := by
    intro i hi
    rw [get i (by omega),whole,List.append_assoc,List.getElem?_append_left (lx.symm ▸ hi)]
  have getY : ∀ i < 9, P[entry+9+i]?=y[i]? := by
    intro i hi
    simpa only [lx] using ddf_fetch P x y c entry fetch i (ly.symm ▸ hi)
  have getC : ∀ i < preparePeelWidths.length, P[entry+18+i]?=c[i]? := by
    intro i hi
    have hit := ddf_fetch P (x++y) c [] entry
      (by simpa only [List.append_nil] using fetch) i (show i<c.length from hi)
    simpa only [List.length_append,lx,ly,Nat.reduceAdd] using hit
  let t := time+3+(6*(a.natDegree+1)+1)
  let u := t+3+(6*(b.natDegree+1)+1)
  let s := run P input time
  let p := run P input t
  let q := run P input u
  let z := run P input (u+2)
  have first : SfdBufferResult s p entry (4*cap+2) (2*cap+2) (a.natDegree+1) true :=
    sfdBufferCode_executes P input time entry 121 116 117 (4*cap+2) (2*cap+2) (a.natDegree+1) true
      (by decide) (by decide) (by decide) getX pc live r62 r63 addr.divT addr.tBank r117
      (fun _ ↦ Or.inr (by omega))
  have next : SfdBufferResult p q (entry+9) (5*cap+2) (3*cap+2) (b.natDegree+1) true :=
    sfdBufferCode_executes P input t (entry+9) 111 118 119 (5*cap+2) (3*cap+2) (b.natDegree+1) true
      (by decide) (by decide) (by decide) getY first.pc first.live
      ((first.nats _ (by decide) (by decide) (by decide)).trans r62)
      ((first.nats _ (by decide) (by decide) (by decide)).trans r63)
      ((first.nats _ (by decide) (by decide) (by decide)).trans addr.divG)
      ((first.nats _ (by decide) (by decide) (by decide)).trans addr.gBank)
      ((first.nats _ (by decide) (by decide) (by decide)).trans r119)
      (fun _ ↦ Or.inr (by omega))
  have both (i : ℕ) (x : i ≠ 67) (y : i ≠ 68) (z : i ≠ 69) :
      q.naturals i=s.naturals i := (next.nats i x y z).trans (first.nats i x y z)
  have qp : q.pc=entry+18 := by simpa only [Nat.add_assoc,Nat.reduceAdd] using next.pc
  have setup : z=afterControls q preparePeelWidths :=
    controls_on_run P input u (entry+18) preparePeelWidths getC qp next.live
  have nz : q.naturals 62=0 := (both _ (by decide) (by decide) (by decide)).trans r62
  have na : q.naturals 117=a.natDegree+1 := (both _ (by decide) (by decide) (by decide)).trans r117
  have nb : q.naturals 119=b.natDegree+1 := (both _ (by decide) (by decide) (by decide)).trans r119
  have ep : z.pc=entry+20 := by
    rw [setup]
    simp [afterControls,preparePeelWidths,Assignment.apply,nextNat,qp,Nat.add_assoc]
  have fields : z.fields=q.fields := by rw [setup]; rfl
  have clk : time+(3+(6*(a.natDegree+1)+1)+3+(6*(b.natDegree+1)+1)+2)=u+2 := by
    simp [u,t,Nat.add_assoc] <;> omega
  dsimp only
  rw [clk]
  change SfdPeelCopied s z entry cap a b
  refine ⟨ep,by rw [setup]; exact next.live,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [setup]; simp [afterControls,preparePeelWidths,Assignment.apply,nextNat,nz,na]
  · rw [setup]; simp [afterControls,preparePeelWidths,Assignment.apply,nextNat,nz,nb]
  · intro i x y k a b
    rw [setup]
    simp [afterControls,preparePeelWidths,Assignment.apply,nextNat,
      Function.update_of_ne a,Function.update_of_ne b,both i x y k]
  · intro i hi
    rw [fields,next.frame _ (Or.inl (by omega)),first.data _ (by omega)]
    simpa only [if_true] using dataA i hi
  · intro i hi
    rw [fields,next.data _ (by omega)]
    simp only [if_true]
    rw [first.frame _ (Or.inl (by omega))]
    exact dataB i hi
  · intro i hi
    rw [fields,next.frame _ (by omega),first.frame _ (by omega)]
  · rw [show z.fieldOps=q.fieldOps by rw [setup]; rfl,next.ops,first.ops]
  · rw [show z.fieldSpace=q.fieldSpace by rw [setup]; rfl]
    have pRoom : p.fieldSpace ≤ max s.fieldSpace (6*cap+2) := by
      apply first.space.trans
      apply max_le_max_left
      simp only [if_true,max_le_iff]
      omega
    apply next.space.trans
    apply max_le pRoom
    simp only [if_true,max_le_iff]
    exact ⟨(by omega : 5*cap+2+(b.natDegree+1)≤6*cap+2).trans (le_max_right _ _),
      (by omega : 3*cap+2+(b.natDegree+1)≤6*cap+2).trans (le_max_right _ _)⟩

end ANTLocal.Ch20.SquarefreeKernels
end

@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM
  ANTLocal.Ch20.DdfMachine
namespace ANTLocal.Ch20.SquarefreeKernels

attribute [local irreducible] ANTLocal.Computation.FieldRAM.run

def sfdPeelTailCode (entry inner done : ℕ) : Program :=
  sfdEmitPort entry (entry+46) ++ sfdRepackCode (entry+46) inner done

structure SfdPeelTailResult {F : Type*} [Field F] (s z : FieldRAM.State F)
    (inner done N j cap A B : ℕ) (a b : F[X]) (entries : List (F[X] × ℕ)) : Prop where
  packed : SfdRepacked s z inner done cap A B a b
  index : z.naturals 105=j+1
  stored : StoredFactors z (N+16) entries
  highRegs : ∀ i, i=62 ∨ i=63 ∨ i=93 ∨ (101 ≤ i ∧ i ≤ 131 ∧ i ≠ 105 ∧ i ≠ 112) →
    z.naturals i=s.naturals i
  banks : ∀ i, 2*cap ≤ i → i<factorFieldBase (N+16) → z.fields i=s.fields i
  room : z.fieldSpace ≤ max s.fieldSpace (factorFieldBase (N+16)+(factorFields entries).length)

-- Input m, saved h, and u/h are already present in their respective high banks.
-- Executing this tail publishes (m,j*s) when applicable and restores the low pair.
set_option maxHeartbeats 4800000 in
theorem sfdPeelTailCode_executes {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (P : Program) (input : Input F) (time entry again done N n j scale cap A B M : ℕ)
    (a b m : F[X]) (entries : List (F[X] × ℕ)) (mono : m.Monic) (size : m.natDegree ≤ N)
    (get : ∀ i<77, P[entry+i]?=(sfdPeelTailCode entry again done)[i]?)
    (pc : (run P input time).pc=entry) (live : (run P input time).status=.running)
    (r60 : (run P input time).naturals 60=n)
    (z0 : (run P input time).naturals 62=0) (one : (run P input time).naturals 63=1)
    (r101 : (run P input time).naturals 101=N)
    (r104 : (run P input time).naturals 104=scale)
    (r105 : (run P input time).naturals 105=j)
    (r114 : (run P input time).naturals 114=m.natDegree+1)
    (r115 : (run P input time).naturals 115=M)
    (r116 : (run P input time).naturals 116=A)
    (r117 : (run P input time).naturals 117=a.natDegree+1)
    (r118 : (run P input time).naturals 118=B)
    (r119 : (run P input time).naturals 119=b.natDegree+1)
    (r120 : (run P input time).naturals 120=cap)
    (wA : a.natDegree+1 ≤ cap) (wB : b.natDegree+1 ≤ cap) (wM : m.natDegree+1 ≤ cap)
    (farA : 2*cap ≤ A) (farB : 2*cap ≤ B) (farM : cap ≤ M)
    (fitsA : A+(a.natDegree+1) ≤ factorFieldBase (N+16))
    (fitsB : B+(b.natDegree+1) ≤ factorFieldBase (N+16))
    (fitsM : M+(m.natDegree+1) ≤ factorFieldBase (N+16))
    (fA : ∀ i ≤ a.natDegree, (run P input time).fields (A+i)=a.coeff i)
    (fB : ∀ i ≤ b.natDegree, (run P input time).fields (B+i)=b.coeff i)
    (fM : ∀ i<m.natDegree+1, (run P input time).fields (M+i)=m.coeff i)
    (output : StoredFactors (run P input time) (N+16) entries) :
    ∃ fuel, let out := if m=1 then entries else entries++[(m,j*scale)]
      let s := run P input time
      let z := run P input (time+fuel)
      z.pc=(if b.natDegree=0 then done else again) ∧ z.status=.running ∧
      z.naturals 0=cap ∧ z.naturals 1=b.natDegree+1 ∧ z.naturals 60=a.natDegree ∧
      z.naturals 105=j+1 ∧ StoredFactors z (N+16) out ∧ z.fieldOps=s.fieldOps ∧
      (∀ i<cap, z.fields i=a.coeff i) ∧ (∀ i ≤ b.natDegree, z.fields (cap+i)=b.coeff i) ∧
      (∀ i, 2*cap ≤ i → i<factorFieldBase (N+16) → z.fields i=s.fields i) ∧
      (∀ i, i=62 ∨ i=63 ∨ i=93 ∨ (101 ≤ i ∧ i ≤ 131 ∧ i ≠ 105 ∧ i ≠ 112) →
        z.naturals i=s.naturals i) ∧
      z.fieldSpace ≤ max s.fieldSpace (factorFieldBase (N+16)+(factorFields out).length) := by
  classical
  let e := sfdEmitPort entry (entry+46)
  let r := sfdRepackCode (entry+46) again done
  have lenE : e.length=46 := rfl
  have getE : ∀ i<46, P[entry+i]?=e[i]? := by
    intro i hi
    rw [get i (by omega),sfdPeelTailCode,List.getElem?_append_left (lenE.symm ▸ hi)]
  have getR : ∀ i<31, P[entry+46+i]?=r[i]? := by
    intro i hi
    rw [Nat.add_assoc,get (46+i) (by omega),sfdPeelTailCode,
      List.getElem?_append_right (lenE ▸ Nat.le_add_right 46 i),lenE,Nat.add_sub_cancel_left]
  obtain ⟨t,xPC,xLive,xIndex,xRegs,xStored,xCost,xRoom,xMem⟩ :=
    sfdEmitPort_executes P input time entry (entry+46) N n j scale M m entries mono size
      getE pc live r60 z0 one r101 r104 r105 r114 r115 (by omega) fitsM fM output
  let T := time+t
  let q := 3+(6*cap+1)+3+(6*(a.natDegree+1)+1)+3+(6*(b.natDegree+1)+1)+3+1
  let s := run P input time
  let x := run P input T
  let z := run P input (T+q)
  have verified : SfdRepacked x z again done cap A B a b := by
    have actual := sfdRepackCode_executes P input T (entry+46) again done cap A B a b xPC xLive
      ((xRegs 62 (by decide)).trans z0)
      ((xRegs 63 (by decide)).trans one)
      ((xRegs 116 (by decide)).trans r116) ((xRegs 117 (by decide)).trans r117)
      ((xRegs 118 (by decide)).trans r118) ((xRegs 119 (by decide)).trans r119)
      ((xRegs 120 (by decide)).trans r120) wA wB farA farB
      (fun i hi ↦ (xMem (A+i) (by omega) (by omega)).trans (fA i hi))
      (fun i hi ↦ (xMem (B+i) (by omega) (by omega)).trans (fB i hi)) getR
    have e : T+q=T+3+(6*cap+1)+3+(6*(a.natDegree+1)+1)+3+(6*(b.natDegree+1)+1)+3+1 := by
      simp [q,Nat.add_assoc]
    unfold z
    rw [e]
    exact actual
  refine ⟨t+q,?_⟩
  dsimp only
  rw [← Nat.add_assoc]
  refine ⟨verified.pc,verified.live,verified.capRegister,verified.rightWidth,verified.residueDegree,
    (verified.nats 105 (by decide) (by decide) (by decide) (by decide) (by decide)).trans xIndex,
    ?_,verified.ops.trans xCost,verified.first,verified.second,?_,?_,?_⟩
  · apply xStored.transport
    · exact verified.nats 74 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact verified.nats 75 (by decide) (by decide) (by decide) (by decide) (by decide)
    · intro k hk
      exact verified.high k (by omega)
    · intro k hk
      have root : 132 ≤ factorNatBase (N+16) := by unfold factorNatBase;omega
      exact verified.nats k (by omega) (by omega) (by omega) (by omega) (by omega)
  · intro i hi il
    exact (verified.high i hi).trans (xMem i (by omega) il)
  · intro i h
    exact (verified.nats i (by omega) (by omega) (by omega) (by omega) (by omega)).trans (xRegs i (Or.inr h))
  · apply verified.space.trans
    refine max_le xRoom ?_
    exact (max_le fitsA fitsB).trans ((Nat.le_add_right _ _).trans (le_max_right _ _))

end ANTLocal.Ch20.SquarefreeKernels
end

@[expose] public section
namespace ANTLocal.Ch20.SquarefreeKernels

open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM
open ANTLocal.Ch20.DdfMachine ANTLocal.Ch20.Proposal ANTLocal.Ch20.Proposal.RIP
open ANTLocal.Ch20.DistinctDegree.Quotient
open ANTLocal.Ch20.FrobeniusMachine.IPTInput

attribute [local irreducible] ANTLocal.Computation.FieldRAM.run

/-- Put the quotient suffix of the dividend bank into a disjoint destination.
`targetReg` is a preserved natural register containing the destination address. -/
def quotientTransferControls (targetReg : ℕ) : List Assignment :=
  [.add 49 10 8, .const 55 0, .add 50 targetReg 55, .sub 51 11 8]

def quotientTransferCode (entry targetReg : ℕ) : Program :=
  controlTape (quotientTransferControls targetReg) ++ copyBankCode (entry + 4)

def quotientTransferFuel (width degree : ℕ) : ℕ := 4 + 2 + 6 * (width - degree) + 1

structure QuotientTransfer {F : Type*} (s z : State F) (exit src dst len : ℕ) : Prop where
  pc : z.pc = exit
  live : z.status = .running
  ops : z.fieldOps = s.fieldOps
  space : z.fieldSpace ≤ max s.fieldSpace (max (src + len) (dst + len))
  copied : ∀ i < len, z.fields (dst + i) = s.fields (src + i)
  fields : ∀ i, i < dst ∨ dst + len ≤ i → z.fields i = s.fields i
  naturals : ∀ i, i < 49 ∨ 55 < i → z.naturals i = s.naturals i

set_option maxHeartbeats 900000 in
-- Check the four setup-register writes and the original frame.
/-- Execute the quotient transfer without additional field arithmetic. -/
theorem quotientTransfer_executes {F : Type*} [Field F] [Fintype F]
    (code : Program) (input : Input F) (time entry targetReg u w e dst : ℕ)
    (target : 56 ≤ targetReg) (apart : u + e + (w - e) ≤ dst ∨ dst + (w - e) ≤ u + e)
    (fetch : ∀ j < 12, code[entry + j]? = (quotientTransferCode entry targetReg)[j]?)
    (pc : (run code input time).pc = entry) (live : (run code input time).status = .running)
    (dividend : (run code input time).naturals 10 = u)
    (width : (run code input time).naturals 11 = w)
    (degree : (run code input time).naturals 8 = e)
    (destination : (run code input time).naturals targetReg = dst) :
    QuotientTransfer (run code input time) (run code input (time + quotientTransferFuel w e))
      (entry + 12) (u + e) dst (w - e) := by
  let s := run code input time
  let t := run code input (time + 4)
  let controls := quotientTransferControls targetReg
  have fetchedControls : ∀ j < controls.length,
      code[entry + j]? = (controlTape controls)[j]? := by
    intro j hj
    rw [fetch j (by change j < 4 at hj; omega), quotientTransferCode,
      List.getElem?_append_left (show j < (controlTape controls).length from hj)]
  have fetchedCopy : ∀ j < 8, code[entry + 4 + j]? = (copyBankCode (entry + 4))[j]? := by
    intro j hj
    rw [Nat.add_assoc, fetch _ (by omega), quotientTransferCode,
      List.getElem?_append_right (show (controlTape controls).length ≤ 4 + j from by
        change 4 ≤ 4 + j
        omega), show (controlTape controls).length = 4 from rfl, Nat.add_sub_cancel_left]
  have timeline : t = afterControls s controls :=
    controls_on_run code input time entry controls fetchedControls pc live
  obtain ⟨p, l, fields, ops, space⟩ := afterControls_frame s controls
  have regs : t.naturals 49 = u + e ∧ t.naturals 50 = dst ∧ t.naturals 51 = w - e := by
    rw [timeline]
    simp [controls, quotientTransferControls, afterControls, Assignment.apply, nextNat, s,
      dividend, width, degree, destination, Function.update_of_ne (show targetReg ≠ 49 by omega),
      Function.update_of_ne (show targetReg ≠ 55 by omega)]
  have tp : t.pc = entry + 4 := by rw [timeline, p, show s.pc = entry from pc]; rfl
  have tl : t.status = .running := by rw [timeline, l, show s.status = .running from live]
  have tFields : t.fields = s.fields := by rw [timeline, fields]
  have tOps : t.fieldOps = s.fieldOps := by rw [timeline, ops]
  have tSpace : t.fieldSpace = s.fieldSpace := by rw [timeline, space]
  obtain ⟨atEnd, liveEnd, delta, room, nFrame, copied, fFrame⟩ :=
    copyBank_correct (code := code) (input := input) fetchedCopy (time + 4) (u + e) dst
      (w - e) apart tp tl regs.1 regs.2.1 regs.2.2
  have clock : time + quotientTransferFuel w e = time + 4 + 2 + 6 * (w - e) + 1 := by
    simp only [quotientTransferFuel, Nat.add_assoc]
  rw [clock]
  refine ⟨by simpa only [Nat.add_assoc] using atEnd, liveEnd, delta.trans tOps,
    ?_, ?_, ?_, ?_⟩
  · change _ ≤ max t.fieldSpace (max (u + e + (w - e)) (dst + (w - e))) at room
    simpa only [tSpace] using room
  · intro i hi
    exact (copied i hi).trans (congrFun tFields (u + e + i))
  · intro i hi
    exact (fFrame i hi).trans (congrFun tFields i)
  · intro i hi
    refine (nFrame i (by omega) (by omega) (by omega) (by omega) (by omega)).trans ?_
    change t.naturals i = s.naturals i
    rw [timeline]
    simp [controls, quotientTransferControls, afterControls, Assignment.apply, nextNat,
      Function.update_of_ne (show i ≠ 49 by omega), Function.update_of_ne (show i ≠ 50 by omega),
      Function.update_of_ne (show i ≠ 51 by omega), Function.update_of_ne (show i ≠ 55 by omega)]

/-- Dynamic monic division and a subsequent copy of its quotient to a caller's bank. -/
def exactMonicQuotientToCode (entry targetReg : ℕ) : Program :=
  quotientCode entry (entry + 18) ++ quotientTransferCode (entry + 18) targetReg

structure ExactMonicQuotientTo {F : Type*} [Field F] (s z : State F)
    (exit e u w scratch dst cap : ℕ) (f h : F[X]) : Prop where
  pc : z.pc = exit
  live : z.status = .running
  ops : z.fieldOps = s.fieldOps + 2 * e * (w - e)
  space : z.fieldSpace ≤ max cap (dst + (w - e))
  quotient : ∀ i < w - e, z.fields (dst + i) = (f / h).coeff i
  remainder : ∀ i < e, z.fields (u + i) = 0
  reconstruction : f = h * (f / h)
  fields : ∀ i, i ≠ scratch → (i < u ∨ u + w ≤ i) →
    (i < dst ∨ dst + (w - e) ≤ i) → z.fields i = s.fields i
  naturals : ∀ i, (8 ≤ i ∧ i < 49) ∨ 55 < i → z.naturals i = s.naturals i

set_option maxHeartbeats 1400000 in
-- Transport the framing from both linked instructions through their run times.
/-- On one tape, divide a dense input exactly by a monic polynomial and copy
its quotient to an arbitrary bank disjoint from the dividend. The only other
mutable field cell outside these two banks is the one division scratch cell. -/
theorem exactMonicQuotientTo_executes {F : Type*} [Field F] [Fintype F]
    (code : Program) (input : Input F) (time entry targetReg e b u w scratch dst cap : ℕ)
    (f h : F[X]) (monic : h.Monic) (degree : h.natDegree = e)
    (fits : f.degree < (w : ℕ)) (width : e ≤ w) (divides : h ∣ f)
    (target : 56 ≤ targetReg) (apart : u + w ≤ dst ∨ dst + (w - e) ≤ u)
    (fetch : ∀ j < 30, code[entry + j]? = (exactMonicQuotientToCode entry targetReg)[j]?)
    (pc : (run code input time).pc = entry) (live : (run code input time).status = .running)
    (regs : Registers (run code input time) e b u w scratch)
    (limits : Limits e b u w scratch cap) (space : (run code input time).fieldSpace ≤ cap)
    (destination : (run code input time).naturals targetReg = dst)
    (dividendMem : ∀ i < w, (run code input time).fields (u + i) = f.coeff i)
    (divisorMem : ∀ i < e, (run code input time).fields (b + i) = h.coeff i) :
    ExactMonicQuotientTo (run code input time)
      (run code input (time + quotientFuel e w + quotientTransferFuel w e))
      (entry + 30) e u w scratch dst cap f h := by
  have fetchDivision : ∀ i < 18, code[entry + i]? = (quotientCode entry (entry + 18))[i]? := by
    intro i hi
    rw [fetch _ (by omega), exactMonicQuotientToCode,
      List.getElem?_append_left (show i < (quotientCode entry (entry + 18)).length from hi)]
  have fetchTransfer : ∀ i < 12, code[entry + 18 + i]? =
      (quotientTransferCode (entry + 18) targetReg)[i]? := by
    intro i hi
    rw [Nat.add_assoc, fetch _ (by omega), exactMonicQuotientToCode,
      List.getElem?_append_right (show (quotientCode entry (entry + 18)).length ≤ 18 + i from by
        change 18 ≤ 18 + i
        omega), show (quotientCode entry (entry + 18)).length = 18 from rfl, Nat.add_sub_cancel_left]
  have divided := division_correct f h monic degree fits width fetchDivision regs limits pc live
    space dividendMem divisorMem
  have copyApart : u + e + (w - e) ≤ dst ∨ dst + (w - e) ≤ u + e := by
    rcases apart with left | right
    · exact .inl (by omega)
    · exact .inr (by omega)
  have copied := quotientTransfer_executes code input (time + quotientFuel e w)
    (entry + 18) targetReg u w e dst target copyApart fetchTransfer divided.pc divided.live
    ((divided.naturals 10 (by decide)).trans regs.dividend)
    ((divided.naturals 11 (by decide)).trans regs.width)
    ((divided.naturals 8 (by decide)).trans regs.degree)
    ((divided.naturals targetReg (by omega)).trans destination)
  refine ⟨by simpa only [Nat.add_assoc] using copied.pc, copied.live,
    copied.ops.trans divided.fieldOps, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have srcWidth : u + e + (w - e) = u + w := by omega
    have mem := copied.space
    rw [srcWidth] at mem
    exact mem.trans (max_le (divided.fieldSpace.trans (le_max_left _ _))
      (max_le (limits.range.trans (le_max_left _ _)) (le_max_right _ _)))
  · intro i hi
    have eq := copied.copied i hi
    rw [show u + e + i = u + (e + i) by omega, divided.quotient i hi,
      divByMonic_eq_div f monic] at eq
    exact eq
  · intro i hi
    have outside : u + i < dst ∨ dst + (w - e) ≤ u + i := by
      rcases apart with left | right
      · exact .inl (by omega)
      · exact .inr (by omega)
    exact (copied.fields _ outside).trans (divided.exact_remainder monic divides i hi)
  · have eq := modByMonic_add_div f h
    rw [(modByMonic_eq_zero_iff_dvd monic).mpr divides, zero_add,
      divByMonic_eq_div f monic] at eq
    exact eq.symm
  · intro i notScratch outsideInput outsideOutput
    exact (copied.fields i outsideOutput).trans (divided.fields i notScratch outsideInput)
  · intro i keep
    exact (copied.naturals i (by omega)).trans (divided.naturals i (by omega))

end ANTLocal.Ch20.SquarefreeKernels
end

@[expose] public section
namespace ANTLocal.Ch20.SquarefreeKernels

open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM
open ANTLocal.Ch20.DdfMachine ANTLocal.Ch20.Proposal ANTLocal.Ch20.Proposal.RIP
open ANTLocal.Ch20.DistinctDegree.Quotient

attribute [local irreducible] ANTLocal.Computation.FieldRAM.run

/-- Set up a division by the monic GCD in the low bank. Register 0 holds
its canonical width. The dividend, its width and scratch are supplied in
caller registers beyond the division and copy work area. -/
def lowDivisorQuotientControls (dividendReg widthReg scratchReg : ℕ) : List Assignment :=
  [.const 7 1, .sub 8 0 7, .const 9 0, .add 10 dividendReg 9,
    .add 11 widthReg 9, .add 12 scratchReg 9]

def lowDivisorQuotientCode (entry dividendReg widthReg scratchReg targetReg : ℕ) : Program :=
  controlTape (lowDivisorQuotientControls dividendReg widthReg scratchReg) ++
    exactMonicQuotientToCode (entry + 6) targetReg

set_option maxHeartbeats 1500000 in
-- Compute the setup-register assignments before transporting the linked run.
/-- Execute the exact division and quotient copy immediately after an arbitrary
monic-GCD block that returned a normalized low-bank divisor. -/
theorem lowDivisorQuotient_executes {F : Type*} [Field F] [Fintype F]
    (code : Program) (input : Input F) (time entry dReg wReg sReg dstReg e u w scratch dst cap : ℕ)
    (f h : F[X]) (monic : h.Monic) (degree : h.natDegree = e)
    (fit : f.degree < (w : ℕ)) (width : e ≤ w) (divides : h ∣ f)
    (dHigh : 56 ≤ dReg) (wHigh : 56 ≤ wReg) (sHigh : 56 ≤ sReg) (dstHigh : 56 ≤ dstReg)
    (apart : u + w ≤ dst ∨ dst + (w - e) ≤ u)
    (fetch : ∀ j < 36, code[entry + j]? = (lowDivisorQuotientCode entry dReg wReg sReg dstReg)[j]?)
    (pc : (run code input time).pc = entry) (live : (run code input time).status = .running)
    (widthReg : (run code input time).naturals 0 = e + 1)
    (dArg : (run code input time).naturals dReg = u)
    (wArg : (run code input time).naturals wReg = w)
    (sArg : (run code input time).naturals sReg = scratch)
    (dstArg : (run code input time).naturals dstReg = dst)
    (limits : Limits e 0 u w scratch cap) (space : (run code input time).fieldSpace ≤ cap)
    (dividend : ∀ i < w, (run code input time).fields (u + i) = f.coeff i)
    (divisor : ∀ i < e, (run code input time).fields i = h.coeff i) :
    let start := run code input time
    let prepared := run code input (time + 6)
    let result := run code input (time + 6 + quotientFuel e w + quotientTransferFuel w e)
    (prepared.fields = start.fields ∧ prepared.fieldOps = start.fieldOps ∧
      prepared.fieldSpace = start.fieldSpace ∧
      (∀ i ≥ 13, prepared.naturals i = start.naturals i)) ∧
    ExactMonicQuotientTo prepared result (entry + 36) e u w scratch dst cap f h := by
  let s := run code input time
  let t := run code input (time + 6)
  let assignments := lowDivisorQuotientControls dReg wReg sReg
  have getSetup : ∀ i < assignments.length, code[entry + i]? = (controlTape assignments)[i]? := by
    intro i hi
    rw [fetch i (by change i < 6 at hi; omega), lowDivisorQuotientCode,
      List.getElem?_append_left (show i < (controlTape assignments).length from hi)]
  have getBody : ∀ i < 30, code[entry + 6 + i]? =
      (exactMonicQuotientToCode (entry + 6) dstReg)[i]? := by
    intro i hi
    rw [Nat.add_assoc, fetch _ (by omega), lowDivisorQuotientCode,
      List.getElem?_append_right (show (controlTape assignments).length ≤ 6 + i from by
        change 6 ≤ 6 + i
        omega), show (controlTape assignments).length = 6 from rfl, Nat.add_sub_cancel_left]
  have timeline : t = afterControls s assignments :=
    controls_on_run code input time entry assignments getSetup pc live
  obtain ⟨tPc, tLive, tFields, tOps, tSpace⟩ := afterControls_frame s assignments
  have arrive : t.pc = entry + 6 := by rw [timeline, tPc, show s.pc = entry from pc]; rfl
  have running : t.status = .running := by rw [timeline, tLive, show s.status = .running from live]
  have fields : t.fields = s.fields := by rw [timeline, tFields]
  have ops : t.fieldOps = s.fieldOps := by rw [timeline, tOps]
  have room : t.fieldSpace = s.fieldSpace := by rw [timeline, tSpace]
  have nFrame (i : ℕ) (hi : 13 ≤ i) : t.naturals i = s.naturals i := by
    rw [timeline]
    simp [assignments, lowDivisorQuotientControls, afterControls, Assignment.apply, nextNat,
      Function.update_of_ne (show i ≠ 7 by omega), Function.update_of_ne (show i ≠ 8 by omega),
      Function.update_of_ne (show i ≠ 9 by omega), Function.update_of_ne (show i ≠ 10 by omega),
      Function.update_of_ne (show i ≠ 11 by omega), Function.update_of_ne (show i ≠ 12 by omega)]
  have args : Registers t e 0 u w scratch := by
    rw [timeline]
    constructor <;>
      simp [assignments, lowDivisorQuotientControls, afterControls, Assignment.apply, nextNat, s,
        widthReg, dArg, wArg, sArg, Function.update_of_ne (show dReg ≠ 7 by omega),
        Function.update_of_ne (show dReg ≠ 8 by omega), Function.update_of_ne (show dReg ≠ 9 by omega),
        Function.update_of_ne (show wReg ≠ 7 by omega), Function.update_of_ne (show wReg ≠ 8 by omega),
        Function.update_of_ne (show wReg ≠ 9 by omega), Function.update_of_ne (show wReg ≠ 10 by omega),
        Function.update_of_ne (show sReg ≠ 7 by omega), Function.update_of_ne (show sReg ≠ 8 by omega),
        Function.update_of_ne (show sReg ≠ 9 by omega), Function.update_of_ne (show sReg ≠ 10 by omega),
        Function.update_of_ne (show sReg ≠ 11 by omega)]
  have result := exactMonicQuotientTo_executes code input (time + 6) (entry + 6)
    dstReg e 0 u w scratch dst cap f h monic degree fit width divides dstHigh apart getBody
    arrive running args limits (room.le.trans space) ((nFrame dstReg (by omega)).trans dstArg)
    (fun i hi => (congrFun fields (u + i)).trans (dividend i hi))
    (fun i hi => by
      rw [Nat.zero_add]
      exact (congrFun fields i).trans (divisor i hi))
  exact ⟨⟨fields, ops, room, nFrame⟩, by simpa only [Nat.add_assoc] using result⟩

end ANTLocal.Ch20.SquarefreeKernels
end

@[expose] public section
namespace ANTLocal.Ch20.SquarefreeKernels

open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM
open ANTLocal.Ch20.DdfMachine ANTLocal.Ch20.Proposal ANTLocal.Ch20.Proposal.RIP
open ANTLocal.Ch20.DistinctDegree.Quotient

attribute [local irreducible] ANTLocal.Computation.FieldRAM.run

/-- Restore the canonical width of the retained low-bank divisor. Long
division reuses register zero, so the caller saves the width in a high cell. -/
def restoreSfdDivisorWidth (savedWidth : ℕ) : List Assignment :=
  [.const 9 0, .add 0 savedWidth 9]

def reenterLowDivisorCode (entry widthOfDivisor dividendReg widthReg scratchReg targetReg : ℕ) :
    Program :=
  controlTape (restoreSfdDivisorWidth widthOfDivisor) ++
    lowDivisorQuotientCode (entry + 2) dividendReg widthReg scratchReg targetReg

set_option maxHeartbeats 1300000 in
-- Derive the actual restoration and link it to the timed low-divisor block.
/-- A later peel can divide by the retained monic GCD again after an earlier
exact division clobbered its width register. Both runs consume only the
preserved caller parameters and the actual low-bank divisor coefficients. -/
theorem reenterLowDivisor_executes {F : Type*} [Field F] [Fintype F]
    (code : Program) (input : Input F)
    (time entry hReg dReg wReg sReg dstReg e u w scratch dst cap : ℕ)
    (f h : F[X]) (monic : h.Monic) (degree : h.natDegree = e)
    (fit : f.degree < (w : ℕ)) (width : e ≤ w) (divides : h ∣ f)
    (hHigh : 56 ≤ hReg) (dHigh : 56 ≤ dReg) (wHigh : 56 ≤ wReg)
    (sHigh : 56 ≤ sReg) (dstHigh : 56 ≤ dstReg)
    (apart : u + w ≤ dst ∨ dst + (w - e) ≤ u)
    (fetch : ∀ j < 38, code[entry + j]? = (reenterLowDivisorCode entry hReg dReg wReg sReg dstReg)[j]?)
    (pc : (run code input time).pc = entry) (live : (run code input time).status = .running)
    (hArg : (run code input time).naturals hReg = e + 1)
    (dArg : (run code input time).naturals dReg = u)
    (wArg : (run code input time).naturals wReg = w)
    (sArg : (run code input time).naturals sReg = scratch)
    (dstArg : (run code input time).naturals dstReg = dst)
    (limits : Limits e 0 u w scratch cap) (space : (run code input time).fieldSpace ≤ cap)
    (dividend : ∀ i < w, (run code input time).fields (u + i) = f.coeff i)
    (divisor : ∀ i < e, (run code input time).fields i = h.coeff i) :
    let start := run code input time
    let prepared := run code input (time + 8)
    let result := run code input (time + 8 + quotientFuel e w + quotientTransferFuel w e)
    (prepared.fields = start.fields ∧ prepared.fieldOps = start.fieldOps ∧
      prepared.fieldSpace = start.fieldSpace ∧
      (∀ i ≥ 13, prepared.naturals i = start.naturals i)) ∧
    ExactMonicQuotientTo prepared result (entry + 38) e u w scratch dst cap f h := by
  let s := run code input time
  let t := run code input (time + 2)
  let assignments := restoreSfdDivisorWidth hReg
  have getSetup : ∀ i < assignments.length, code[entry + i]? = (controlTape assignments)[i]? := by
    intro i hi
    rw [fetch i (by change i < 2 at hi; omega), reenterLowDivisorCode,
      List.getElem?_append_left (show i < (controlTape assignments).length from hi)]
  have getBody : ∀ i < 36, code[entry + 2 + i]? =
      (lowDivisorQuotientCode (entry + 2) dReg wReg sReg dstReg)[i]? := by
    intro i hi
    rw [Nat.add_assoc, fetch _ (by omega), reenterLowDivisorCode,
      List.getElem?_append_right (show (controlTape assignments).length ≤ 2 + i from by
        change 2 ≤ 2 + i
        omega), show (controlTape assignments).length = 2 from rfl, Nat.add_sub_cancel_left]
  have timeline : t = afterControls s assignments :=
    controls_on_run code input time entry assignments getSetup pc live
  obtain ⟨tPc, tLive, tFields, tOps, tRoom⟩ := afterControls_frame s assignments
  have arrive : t.pc = entry + 2 := by rw [timeline, tPc, show s.pc = entry from pc]; rfl
  have running : t.status = .running := by rw [timeline, tLive, show s.status = .running from live]
  have fields : t.fields = s.fields := by rw [timeline, tFields]
  have ops : t.fieldOps = s.fieldOps := by rw [timeline, tOps]
  have room : t.fieldSpace = s.fieldSpace := by rw [timeline, tRoom]
  have nFrame (i : ℕ) (hi : 13 ≤ i) : t.naturals i = s.naturals i := by
    rw [timeline]
    simp [assignments, restoreSfdDivisorWidth, afterControls, Assignment.apply, nextNat,
      Function.update_of_ne (show i ≠ 0 by omega), Function.update_of_ne (show i ≠ 9 by omega)]
  have restored : t.naturals 0 = e + 1 := by
    rw [timeline]
    simp [assignments, restoreSfdDivisorWidth, afterControls, Assignment.apply, nextNat, s,
      hArg, Function.update_of_ne (show hReg ≠ 9 by omega)]
  obtain ⟨⟨data, charge, storage, high⟩, result⟩ :=
    lowDivisorQuotient_executes code input (time + 2) (entry + 2)
      dReg wReg sReg dstReg e u w scratch dst cap f h monic degree fit width divides
      dHigh wHigh sHigh dstHigh apart getBody arrive running restored
      ((nFrame dReg (by omega)).trans dArg) ((nFrame wReg (by omega)).trans wArg)
      ((nFrame sReg (by omega)).trans sArg) ((nFrame dstReg (by omega)).trans dstArg)
      limits (room.le.trans space) (fun i hi => (congrFun fields _).trans (dividend i hi))
      (fun i hi => (congrFun fields _).trans (divisor i hi))
  have sameTime : time + 2 + 6 = time + 8 := by omega
  simp only [sameTime] at data charge storage high result
  exact ⟨⟨data.trans fields, charge.trans ops, storage.trans room,
    fun i hi => (high i hi).trans (nFrame i hi)⟩, by simpa only [Nat.add_assoc] using result⟩

end ANTLocal.Ch20.SquarefreeKernels
end

@[expose] public section
namespace ANTLocal.Ch20.SquarefreeKernels

open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM
open ANTLocal.Ch20.DdfMachine ANTLocal.Ch20.Proposal ANTLocal.Ch20.Proposal.RIP
open ANTLocal.Ch20.DistinctDegree.Quotient

attribute [local irreducible] ANTLocal.Computation.FieldRAM.run

/-- Widths of the two exact monic quotients, computed using the saved
width of the retained gcd. -/
def peelQuotientWidths : List Assignment :=
  [.const 54 1, .sub 54 119 54, .sub 114 112 54, .sub 117 122 54]

/-- Divide the tracked control and residue by the same monic gcd. The
caller-supplied addresses are in 111/113/115 and 121/123/116. Their input
widths are in 112 and 122. Register 119 saves the canonical divisor width. -/
def twoPeelQuotientsCode (entry : ℕ) : Program :=
  lowDivisorQuotientCode entry 111 112 113 115 ++
    reenterLowDivisorCode (entry + 36) 119 121 122 123 116 ++
    controlTape peelQuotientWidths

/-- A field address not changed by an exact division and quotient transfer. -/
def outsideQuotientBanks (e base width scratch target i : ℕ) : Prop :=
  i ≠ scratch ∧ (i < base ∨ base + width ≤ i) ∧ (i < target ∨ target + (width - e) ≤ i)

private theorem peelSlices (code whole before block after : Program) (entry offset i : ℕ)
    (fetch : ∀ j < 78, code[entry + j]? = whole[j]?) (length : whole.length = 78)
    (parts : whole = before ++ block ++ after) (start : before.length = offset)
    (inside : i < block.length) : code[entry + offset + i]? = block[i]? := by
  have bound : offset + i < 78 := by
    rw [parts, List.length_append, List.length_append, start] at length
    omega
  rw [Nat.add_assoc, fetch _ bound, parts, List.append_assoc,
    List.getElem?_append_right (by omega : before.length ≤ offset + i), start,
    Nat.add_sub_cancel_left, List.getElem?_append_left inside]

set_option maxHeartbeats 2200000 in
-- Match the two physical runs and their final register writes on one tape.
/-- One inner-pass arithmetic transition: compute the output factor G/H and
prepare the next compressed residue U/H, without clobbering the normalized H
or any other field bank outside the two work areas. The two padded quotient
widths are written into registers 114 and 117 for the next append/repack. -/
theorem twoPeelQuotients_executes {F : Type*} [Field F] [Fintype F]
    (code : Program) (input : Input F) (time entry e gb gw gs gm ub uw us un cap : ℕ)
    (g u h : F[X]) (monic : h.Monic) (degree : h.natDegree = e)
    (gFit : g.degree < (gw : ℕ)) (uFit : u.degree < (uw : ℕ))
    (gWidth : e ≤ gw) (uWidth : e ≤ uw) (hg : h ∣ g) (hu : h ∣ u)
    (gApart : gb + gw ≤ gm ∨ gm + (gw - e) ≤ gb)
    (uApart : ub + uw ≤ un ∨ un + (uw - e) ≤ ub)
    (gLimits : Limits e 0 gb gw gs cap) (uLimits : Limits e 0 ub uw us cap)
    (gRoom : gm + (gw - e) ≤ cap) (uRoom : un + (uw - e) ≤ cap)
    (uKept : ∀ i < uw, outsideQuotientBanks e gb gw gs gm (ub + i))
    (hKept1 : ∀ i ≤ e, outsideQuotientBanks e gb gw gs gm i)
    (hKept2 : ∀ i ≤ e, outsideQuotientBanks e ub uw us un i)
    (mKept : ∀ i < gw - e, outsideQuotientBanks e ub uw us un (gm + i))
    (fetch : ∀ j < 78, code[entry + j]? = (twoPeelQuotientsCode entry)[j]?)
    (pc : (run code input time).pc = entry) (live : (run code input time).status = .running)
    (space : (run code input time).fieldSpace ≤ cap)
    (gArg : (run code input time).naturals 111 = gb)
    (gwArg : (run code input time).naturals 112 = gw)
    (gsArg : (run code input time).naturals 113 = gs)
    (gmArg : (run code input time).naturals 115 = gm)
    (uArg : (run code input time).naturals 121 = ub)
    (uwArg : (run code input time).naturals 122 = uw)
    (usArg : (run code input time).naturals 123 = us)
    (unArg : (run code input time).naturals 116 = un)
    (divisorWidth : (run code input time).naturals 0 = e + 1)
    (savedWidth : (run code input time).naturals 119 = e + 1)
    (gMem : ∀ i < gw, (run code input time).fields (gb + i) = g.coeff i)
    (uMem : ∀ i < uw, (run code input time).fields (ub + i) = u.coeff i)
    (hMem : ∀ i ≤ e, (run code input time).fields i = h.coeff i) :
    let s := run code input time
    let mid := time + 6 + quotientFuel e gw + quotientTransferFuel gw e
    let stop := mid + 8 + quotientFuel e uw + quotientTransferFuel uw e
    let z := run code input (stop + 4)
    z.pc = entry + 78 ∧ z.status = .running ∧ z.fieldSpace ≤ cap ∧
      z.fieldOps = s.fieldOps + 2 * e * (gw - e) + 2 * e * (uw - e) ∧
      z.naturals 114 = gw - e ∧ z.naturals 117 = uw - e ∧
      (∀ i < gw - e, z.fields (gm + i) = (g / h).coeff i) ∧
      (∀ i < uw - e, z.fields (un + i) = (u / h).coeff i) ∧
      (∀ i ≤ e, z.fields i = h.coeff i) ∧
      (∀ j, 56 ≤ j → j ≠ 114 → j ≠ 117 → z.naturals j = s.naturals j) ∧
      (∀ j, outsideQuotientBanks e gb gw gs gm j → outsideQuotientBanks e ub uw us un j →
        z.fields j = s.fields j) := by
  let A := lowDivisorQuotientCode entry 111 112 113 115
  let B := reenterLowDivisorCode (entry + 36) 119 121 122 123 116
  let C := controlTape peelQuotientWidths
  have total : (twoPeelQuotientsCode entry).length = 78 := rfl
  have split : twoPeelQuotientsCode entry = A ++ B ++ C := rfl
  have fetch1 : ∀ i < 36, code[entry + i]? = A[i]? := by
    intro i hi
    simpa only [Nat.add_zero] using peelSlices code _ [] A (B ++ C) entry 0 i fetch total
      (by simpa only [List.nil_append, List.append_assoc] using split) rfl hi
  have fetch2 : ∀ i < 38, code[entry + 36 + i]? = B[i]? := by
    intro i hi
    exact peelSlices code _ A B C entry 36 i fetch total split rfl hi
  have fetch3 : ∀ i < peelQuotientWidths.length, code[entry + 74 + i]? = C[i]? := by
    intro i hi
    exact peelSlices code _ (A ++ B) C [] entry 74 i fetch total
      (by simpa only [List.append_nil, List.append_assoc] using split) rfl hi
  let s := run code input time
  let mid := time + 6 + quotientFuel e gw + quotientTransferFuel gw e
  let r := run code input mid
  let stop := mid + 8 + quotientFuel e uw + quotientTransferFuel uw e
  let last := run code input stop
  let z := run code input (stop + 4)
  obtain ⟨⟨fields1, ops1, _, ns1⟩, result1⟩ := lowDivisorQuotient_executes
    code input time entry 111 112 113 115 e gb gw gs gm cap g h monic degree gFit gWidth hg
    (by decide) (by decide) (by decide) (by decide) gApart fetch1 pc live divisorWidth
    gArg gwArg gsArg gmArg gLimits space gMem (fun i hi => hMem i hi.le)
  have before2 (i : ℕ) (hi : outsideQuotientBanks e gb gw gs gm i) : r.fields i = s.fields i :=
    (result1.fields i hi.1 hi.2.1 hi.2.2).trans (congrFun fields1 i)
  have high1 (i : ℕ) (hi : 56 ≤ i) : r.naturals i = s.naturals i :=
    (result1.naturals i (.inr (by omega))).trans (ns1 i (by omega))
  have room1 : r.fieldSpace ≤ cap := result1.space.trans (max_le le_rfl gRoom)
  obtain ⟨⟨fields2, ops2, _, ns2⟩, result2⟩ := reenterLowDivisor_executes
    code input mid (entry + 36) 119 121 122 123 116 e ub uw us un cap u h monic degree
    uFit uWidth hu (by decide) (by decide) (by decide) (by decide) (by decide)
    uApart fetch2 result1.pc result1.live
    ((high1 119 (by decide)).trans savedWidth) ((high1 121 (by decide)).trans uArg)
    ((high1 122 (by decide)).trans uwArg) ((high1 123 (by decide)).trans usArg)
    ((high1 116 (by decide)).trans unArg) uLimits room1
    (fun i hi => (before2 _ (uKept i hi)).trans (uMem i hi))
    (fun i hi => (before2 _ (hKept1 i hi.le)).trans (hMem i hi.le))
  have before3 (i : ℕ) (hi : outsideQuotientBanks e ub uw us un i) : last.fields i = r.fields i :=
    (result2.fields i hi.1 hi.2.1 hi.2.2).trans (congrFun fields2 i)
  have high2 (i : ℕ) (hi : 56 ≤ i) : last.naturals i = s.naturals i :=
    (result2.naturals i (.inr (by omega))).trans ((ns2 i (by omega)).trans (high1 i hi))
  have pc2 : last.pc = entry + 74 := result2.pc.trans (by omega)
  have timeline : z = afterControls last peelQuotientWidths :=
    controls_on_run code input stop (entry + 74) peelQuotientWidths fetch3 pc2 result2.live
  obtain ⟨finalPC, finalLive, mem, op, room⟩ := afterControls_frame last peelQuotientWidths
  rw [← timeline] at finalPC finalLive mem op room
  have widthH : last.naturals 119 = e + 1 := (high2 119 (by decide)).trans savedWidth
  have widthG : last.naturals 112 = gw := (high2 112 (by decide)).trans gwArg
  have widthU : last.naturals 122 = uw := (high2 122 (by decide)).trans uwArg
  have resultWidths : z.naturals 114 = gw - e ∧ z.naturals 117 = uw - e := by
    rw [timeline]
    simp [peelQuotientWidths, afterControls, Assignment.apply, nextNat, widthH, widthG, widthU]
  have exit : z.pc = entry + 78 := finalPC.trans (by
    change last.pc + 4 = entry + 78
    omega)
  refine ⟨exit, finalLive.trans result2.live, room.le.trans (result2.space.trans (max_le le_rfl uRoom)),
    ?_, resultWidths.1, resultWidths.2, ?_, ?_, ?_, ?_, ?_⟩
  · exact op.trans (result2.ops.trans (congrArg (· + 2 * e * (uw - e))
      (ops2.trans (result1.ops.trans (congrArg (· + 2 * e * (gw - e)) ops1)))))
  · intro i hi
    exact (congrFun mem _).trans ((before3 _ (mKept i hi)).trans (result1.quotient i hi))
  · intro i hi
    exact (congrFun mem _).trans (result2.quotient i hi)
  · intro i hi
    exact (congrFun mem _).trans ((before3 _ (hKept2 i hi)).trans
      ((before2 _ (hKept1 i hi)).trans (hMem i hi)))
  · intro i hi gGuard uGuard
    refine Eq.trans ?_ (high2 i hi)
    change z.naturals i = last.naturals i
    rw [timeline]
    simp [peelQuotientWidths, afterControls, Assignment.apply, nextNat,
      Function.update_of_ne (show i ≠ 54 by omega), Function.update_of_ne gGuard,
      Function.update_of_ne uGuard]
  · intro i ihG ihU
    exact (congrFun mem i).trans ((before3 i ihU).trans (before2 i ihG))

end ANTLocal.Ch20.SquarefreeKernels
end

@[expose] public section
namespace ANTLocal.Ch20.SquarefreeKernels

open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM
open ANTLocal.Ch20.DdfMachine ANTLocal.Ch20.DistinctDegree.Quotient

attribute [local irreducible] ANTLocal.Computation.FieldRAM.run

/-- Save the monic gcd before the output port reuses the low bank. Continue on
the same tape with both exact divisions and their width assignments. -/
def sfdPostGcdCode (entry : ℕ) : Program :=
  [.natAdd 119 0 62] ++ sfdBufferCode (entry + 1) 118 62 119 true ++
    twoPeelQuotientsCode (entry + 10)

theorem sfdPostGcdCode_length (entry : ℕ) : (sfdPostGcdCode entry).length = 88 := rfl

def sfdPostGcdFuel (e gw uw : ℕ) : ℕ :=
  1 + 3 + (6 * (e + 1) + 1) + 6 + quotientFuel e gw + quotientTransferFuel gw e +
    8 + quotientFuel e uw + quotientTransferFuel uw e + 4

structure SfdPostGcdResult {F : Type*} [Field F] (s z : State F)
    (entry n : ℕ) (g u h : F[X]) : Prop where
  pc : z.pc = entry + 88
  live : z.status = .running
  factorWidth : z.naturals 114 = (g / h).natDegree + 1
  residueWidth : z.naturals 117 = (u / h).natDegree + 1
  gcdWidth : z.naturals 119 = h.natDegree + 1
  factor : ∀ i ≤ (g / h).natDegree, z.fields (6 * n + 2 + i) = (g / h).coeff i
  residue : ∀ i ≤ (u / h).natDegree, z.fields (2 * n + 2 + i) = (u / h).coeff i
  savedGcd : ∀ i ≤ h.natDegree, z.fields (3 * n + 2 + i) = h.coeff i
  ops : z.fieldOps = s.fieldOps + 2 * h.natDegree * ((g / h).natDegree + 1) +
    2 * h.natDegree * ((u / h).natDegree + 1)
  space : z.fieldSpace ≤ max s.fieldSpace (7 * n + 4)
  natFrame : ∀ i, 56 ≤ i → i ≠ 67 → i ≠ 68 → i ≠ 69 → i ≠ 114 → i ≠ 117 → i ≠ 119 →
    z.naturals i = s.naturals i
  fieldFrame : ∀ i ≥ 7 * n + 4, z.fields i = s.fields i

private theorem sfdOrdinaryDivWidth {F : Type*} [Field F] {f h : F[X]}
    (nonzero : f ≠ 0) (monic : h.Monic) (divides : h ∣ f) :
    f.natDegree + 1 - h.natDegree = (f / h).natDegree + 1 := by
  have bound := natDegree_le_of_dvd divides nonzero
  have degree := natDegree_divByMonic f monic
  rw [divByMonic_eq_div f monic] at degree
  omega

set_option maxHeartbeats 2400000 in
-- Check the concrete seven-bank layout and connect three execution segments.
/-- The post-gcd transition writes the next quotient, output factor, and saved
monic gcd into independent high banks, with exact physical field charges. -/
theorem sfdPostGcdCode_executes {F : Type*} [Field F] [Fintype F]
    (code : Program) (input : Input F) (time entry n : ℕ) (g u h : F[X])
    (gMonic : g.Monic) (uMonic : u.Monic) (hMonic : h.Monic) (hg : h ∣ g) (hu : h ∣ u)
    (gFit : g.natDegree + 1 ≤ n) (uFit : u.natDegree + 1 ≤ n)
    (fetch : ∀ i < 88, code[entry + i]? = (sfdPostGcdCode entry)[i]?)
    (pc : (run code input time).pc = entry) (live : (run code input time).status = .running)
    (zero : (run code input time).naturals 62 = 0) (one : (run code input time).naturals 63 = 1)
    (lowWidth : (run code input time).naturals 0 = h.natDegree + 1)
    (addr : SfdPeelAddresses (run code input time) n)
    (r112 : (run code input time).naturals 112 = g.natDegree + 1)
    (r122 : (run code input time).naturals 122 = u.natDegree + 1)
    (gMem : ∀ i ≤ g.natDegree, (run code input time).fields (5 * n + 2 + i) = g.coeff i)
    (uMem : ∀ i ≤ u.natDegree, (run code input time).fields (4 * n + 2 + i) = u.coeff i)
    (hMem : ∀ i ≤ h.natDegree, (run code input time).fields i = h.coeff i) :
    SfdPostGcdResult (run code input time)
      (run code input (time + sfdPostGcdFuel h.natDegree (g.natDegree + 1) (u.natDegree + 1)))
      entry n g u h := by
  let e := h.natDegree
  let gw := g.natDegree + 1
  let uw := u.natDegree + 1
  let gb := 5 * n + 2
  let ub := 4 * n + 2
  let hb := 3 * n + 2
  let gs := 7 * n + 2
  let us := 7 * n + 3
  let gm := 6 * n + 2
  let un := 2 * n + 2
  let s := run code input time
  let cap := max s.fieldSpace (7 * n + 4)
  have eg : e ≤ g.natDegree := natDegree_le_of_dvd hg gMonic.ne_zero
  have eu : e ≤ u.natDegree := natDegree_le_of_dvd hu uMonic.ne_zero
  have en : e + 1 ≤ n := by omega
  have gwFit : gw ≤ n := gFit
  have uwFit : uw ≤ n := uFit
  have gWidth : e ≤ gw := by dsimp [gw]; omega
  have uWidth : e ≤ uw := by dsimp [uw]; omega
  have gDegree : g.degree < (gw : ℕ) := by
    rw [degree_eq_natDegree gMonic.ne_zero, Nat.cast_lt]
    exact Nat.lt_succ_self _
  have uDegree : u.degree < (uw : ℕ) := by
    rw [degree_eq_natDegree uMonic.ne_zero, Nat.cast_lt]
    exact Nat.lt_succ_self _
  have gmWidth : gw - e = (g / h).natDegree + 1 := sfdOrdinaryDivWidth gMonic.ne_zero hMonic hg
  have unWidth : uw - e = (u / h).natDegree + 1 := sfdOrdinaryDivWidth uMonic.ne_zero hMonic hu
  have capWork : 7 * n + 4 ≤ cap := le_max_right _ _
  have first : code[entry]? = some (.natAdd 119 0 62) := by
    simpa [sfdPostGcdCode] using fetch 0 (by decide)
  have getCopy : ∀ i < 9, code[entry + 1 + i]? = (sfdBufferCode (entry + 1) 118 62 119 true)[i]? := by
    intro i hi
    rw [Nat.add_assoc, fetch _ (by omega), sfdPostGcdCode, List.append_assoc,
      List.getElem?_append_right (by simp), List.length_singleton, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [sfdBufferCode_length]; exact hi)]
  have getDivisions : ∀ i < 78, code[entry + 10 + i]? = (twoPeelQuotientsCode (entry + 10))[i]? := by
    intro i hi
    rw [Nat.add_assoc, fetch _ (by omega), sfdPostGcdCode,
      List.getElem?_append_right (by simp [sfdBufferCode_length]), List.length_append,
      List.length_singleton, sfdBufferCode_length, show 1 + 9 = 10 by decide, Nat.add_sub_cancel_left]
  let x := run code input (time + 1)
  have snapshot : x = nextNat s 119 (e + 1) := by
    change run code input (time + 1) = _
    simp only [run]
    change step code s = _
    change s.pc = entry at pc
    change s.status = .running at live
    change s.naturals 0 = e + 1 at lowWidth
    change s.naturals 62 = 0 at zero
    simp [step, pc, live, first, lowWidth, zero]
  have xpc : x.pc = entry + 1 := by rw [snapshot]; exact congrArg (· + 1) pc
  have xlive : x.status = .running := by rw [snapshot]; exact live
  have xzero : x.naturals 62 = 0 := by simp [snapshot, nextNat, s, zero]
  have xone : x.naturals 63 = 1 := by simp [snapshot, nextNat, s, one]
  have xWidth : x.naturals 119 = e + 1 := by simp [snapshot, nextNat]
  have xFields : x.fields = s.fields := by rw [snapshot]; rfl
  have xOps : x.fieldOps = s.fieldOps := by rw [snapshot]; rfl
  have xRoom : x.fieldSpace = s.fieldSpace := by rw [snapshot]; rfl
  have xNat (i : ℕ) (neq : i ≠ 119) : x.naturals i = s.naturals i := by
    simp [snapshot, nextNat, Function.update_of_ne neq]
  have copied := sfdBufferCode_executes code input (time + 1) (entry + 1) 118 62 119
    hb 0 (e + 1) true (by decide) (by decide) (by decide) getCopy xpc xlive xzero xone
    ((xNat 118 (by decide)).trans addr.gBank) xzero xWidth (fun _ => .inr (by dsimp [hb]; omega))
  let divideTime := time + 1 + 3 + (6 * (e + 1) + 1)
  let y := run code input divideTime
  have ypc : y.pc = entry + 10 := copied.pc.trans (by omega)
  have yWidth : y.naturals 119 = e + 1 := (copied.nats 119 (by decide) (by decide) (by decide)).trans xWidth
  have yNat (i : ℕ) (a : i ≠ 67) (b : i ≠ 68) (c : i ≠ 69) (d : i ≠ 119) :
      y.naturals i = s.naturals i := (copied.nats i a b c).trans (xNat i d)
  have yFields (i : ℕ) (out : i < hb ∨ hb + (e + 1) ≤ i) : y.fields i = s.fields i :=
    (copied.frame i out).trans (congrFun xFields i)
  have yRoom : y.fieldSpace ≤ cap := by
    have bound := copied.space
    change y.fieldSpace ≤ max x.fieldSpace (if true then max (hb + (e + 1)) (0 + (e + 1))
      else hb + (e + 1)) at bound
    rw [xRoom] at bound
    simp only [if_true, Nat.zero_add] at bound
    exact bound.trans (max_le (le_max_left _ _) (max_le (by dsimp [hb]; omega) (by omega)))
  have gLimits : Limits e 0 gb gw gs cap := by
    dsimp [gb, gs]
    refine ⟨by omega, by omega, by omega, .inr (by omega), .inr (by omega)⟩
  have uLimits : Limits e 0 ub uw us cap := by
    dsimp [ub, us]
    refine ⟨by omega, by omega, by omega, .inr (by omega), .inr (by omega)⟩
  have divs := twoPeelQuotients_executes code input divideTime (entry + 10)
    e gb gw gs gm ub uw us un cap g u h hMonic rfl gDegree uDegree gWidth uWidth hg hu
    (.inl (by dsimp [gb, gm]; omega)) (.inr (by dsimp [ub, un]; omega)) gLimits uLimits
    (by dsimp [gm]; omega) (by dsimp [un]; omega)
    (fun i hi => by dsimp [outsideQuotientBanks, gb, ub, gs, gm]; omega)
    (fun i hi => by dsimp [outsideQuotientBanks, gb, gs, gm]; omega)
    (fun i hi => by dsimp [outsideQuotientBanks, ub, us, un]; omega)
    (fun i hi => by dsimp [outsideQuotientBanks, gm, ub, us, un]; omega)
    getDivisions ypc copied.live yRoom
    ((yNat 111 (by decide) (by decide) (by decide) (by decide)).trans addr.divG)
    ((yNat 112 (by decide) (by decide) (by decide) (by decide)).trans r112)
    ((yNat 113 (by decide) (by decide) (by decide) (by decide)).trans addr.scratchG)
    ((yNat 115 (by decide) (by decide) (by decide) (by decide)).trans addr.factor)
    ((yNat 121 (by decide) (by decide) (by decide) (by decide)).trans addr.divT)
    ((yNat 122 (by decide) (by decide) (by decide) (by decide)).trans r122)
    ((yNat 123 (by decide) (by decide) (by decide) (by decide)).trans addr.scratchT)
    ((yNat 116 (by decide) (by decide) (by decide) (by decide)).trans addr.tBank)
    ((yNat 0 (by decide) (by decide) (by decide) (by decide)).trans lowWidth) yWidth
    (fun i hi => (yFields _ (.inr (by dsimp [hb, gb]; omega))).trans (gMem i (Nat.le_of_lt_succ hi)))
    (fun i hi => (yFields _ (.inr (by dsimp [hb, ub]; omega))).trans (uMem i (Nat.le_of_lt_succ hi)))
    (fun i hi => (yFields i (.inl (by dsimp [hb]; omega))).trans (hMem i hi))
  obtain ⟨zp, zl, zs, zo, zmWidth, zaWidth, zm, za, _, zn, zf⟩ := divs
  have clock : time + sfdPostGcdFuel e gw uw = divideTime + 6 + quotientFuel e gw +
      quotientTransferFuel gw e + 8 + quotientFuel e uw + quotientTransferFuel uw e + 4 := by
    simp only [sfdPostGcdFuel, divideTime, Nat.add_assoc]
  change SfdPostGcdResult s (run code input (time + sfdPostGcdFuel e gw uw)) entry n g u h
  rw [clock]
  refine ⟨zp.trans (by omega), zl, zmWidth.trans gmWidth, zaWidth.trans unWidth,
    (zn 119 (by decide) (by decide) (by decide)).trans yWidth, ?_, ?_, ?_, ?_, zs, ?_, ?_⟩
  · intro i hi
    exact zm i (by rw [gmWidth]; exact Nat.lt_succ_of_le hi)
  · intro i hi
    exact za i (by rw [unWidth]; exact Nat.lt_succ_of_le hi)
  · intro i hi
    have saved := copied.data i (Nat.lt_succ_of_le hi)
    change y.fields (hb + i) = (if true then x.fields (0 + i) else 0) at saved
    simp only [if_pos rfl, Nat.zero_add, congrFun xFields i] at saved
    have keep1 : outsideQuotientBanks e gb gw gs gm (hb + i) := by
      dsimp [outsideQuotientBanks, hb, gb, gs, gm]
      omega
    have keep2 : outsideQuotientBanks e ub uw us un (hb + i) := by
      dsimp [outsideQuotientBanks, hb, ub, us, un]
      omega
    exact (zf _ keep1 keep2).trans (saved.trans (hMem i hi))
  · have ops : y.fieldOps = s.fieldOps := copied.ops.trans xOps
    rw [ops, gmWidth, unWidth] at zo
    exact zo
  · intro i hi p q r a b c
    exact (zn i hi a b).trans (yNat i p q r c)
  · intro i hi
    have keep1 : outsideQuotientBanks e gb gw gs gm i := by
      dsimp [outsideQuotientBanks, gb, gs, gm]
      omega
    have keep2 : outsideQuotientBanks e ub uw us un i := by
      dsimp [outsideQuotientBanks, ub, us, un]
      omega
    exact (zf i keep1 keep2).trans (yFields i (.inr (by dsimp [hb]; omega)))

end ANTLocal.Ch20.SquarefreeKernels
end

@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM
open ANTLocal.Ch17.DenseBezout ANTLocal.Ch17.LongRemainder
open ANTLocal.Ch20.DdfMachine ANTLocal.Ch20.FrobeniusTestMachine
open ANTLocal.Ch20.FrobeniusMachine.IPTOuter ANTLocal.Ch20.DistinctDegree
namespace ANTLocal.Ch20.SquarefreeKernels

attribute [local irreducible] ANTLocal.Computation.FieldRAM.run

def sfdInnerGcdCode (entry : ℕ) : Program :=
  compareGcdCode entry ++ normalizePackedCode (entry+48)

def sfdInnerCode (entry exit : ℕ) : Program :=
  copyPeelOperandsCode entry ++ sfdInnerGcdCode (entry+20) ++
    sfdPostGcdCode (entry+77) ++ sfdPeelTailCode (entry+165) entry exit

structure SfdInnerCheckpoint {F : Type*} [Field F] [DecidableEq F] (s : FieldRAM.State F)
    (entry exit N cap p w : ℕ) (t : SFD.InnerState F) : Prop where
  pc : s.pc=(if t.divisor.natDegree=0 then exit else entry)
  live : s.status=.running
  registers : SfdPeelAddresses s cap
  n0 : s.naturals 0=cap
  n1 : s.naturals 1=t.divisor.natDegree+1
  deg : s.naturals 60=(t.remainder/t.divisor).natDegree
  zero : s.naturals 62=0
  one : s.naturals 63=1
  exponent : s.naturals 93=p^(w-1)
  original : s.naturals 101=N
  characteristic : s.naturals 102=p
  extension : s.naturals 103=w
  scale : s.naturals 104=t.multiplicityScale
  index : s.naturals 105=t.index
  firstWidth : s.naturals 117=(t.remainder/t.divisor).natDegree+1
  secondWidth : s.naturals 119=t.divisor.natDegree+1
  left : ∀ i < cap, s.fields i=(t.remainder/t.divisor).coeff i
  right : ∀ i ≤ t.divisor.natDegree, s.fields (cap+i)=t.divisor.coeff i
  savedLeft : ∀ i ≤ (t.remainder/t.divisor).natDegree,
    s.fields (2*cap+2+i)=(t.remainder/t.divisor).coeff i
  savedRight : ∀ i ≤ t.divisor.natDegree, s.fields (3*cap+2+i)=t.divisor.coeff i
  stored : StoredFactors s (N+16) t.entries
  room : s.fieldSpace ≤ factorFieldBase (N+16)+(factorFields t.entries).length

private theorem monicQuotient {F : Type*} [Field F] [DecidableEq F] {a b : F[X]}
    (ma : a.Monic) (mb : b.Monic) (dvd : b∣a) :
    (a/b).Monic ∧ (a/b).natDegree ≤ a.natDegree := by
  have repr := EuclideanDomain.mul_div_cancel' mb.ne_zero dvd
  have monic := mb.of_mul_monic_left (by rw [repr];exact ma)
  have degree := congrArg natDegree repr
  rw [natDegree_mul mb.ne_zero monic.ne_zero] at degree
  exact ⟨monic,by omega⟩

private theorem innerFrame {F : Type*} {s z : FieldRAM.State F} {cap : ℕ}
    (addr : SfdPeelAddresses s cap)
    (f : ∀ i, i=111 ∨ i=113 ∨ i=115 ∨ i=116 ∨ i=118 ∨ i=120 ∨ i=121 ∨ i=123 →
      z.naturals i=s.naturals i) : SfdPeelAddresses z cap :=
  ⟨(f _ (by decide)).trans addr.tBank,(f _ (by decide)).trans addr.gBank,
   (f _ (by decide)).trans addr.divT,(f _ (by decide)).trans addr.divG,
   (f _ (by decide)).trans addr.factor,(f _ (by decide)).trans addr.scratchG,
   (f _ (by decide)).trans addr.scratchT,(f _ (by decide)).trans addr.capacity⟩

private theorem placeInner {P : Program} {entry exit : ℕ}
    (get : ∀ i < 242, P[entry+i]?=(sfdInnerCode entry exit)[i]?) :
    (∀ i < 20, P[entry+i]?=(copyPeelOperandsCode entry)[i]?) ∧
    (∀ i < 48, P[entry+20+i]?=
      (denseGcdUnitProgram[i]?).map (comparisonRelocate (entry+20) (entry+20+48))) ∧
    (∀ i < 9, P[(entry+20)+48+i]?=(normalizePackedCode (entry+20+48))[i]?) ∧
    (∀ i < 88, P[entry+77+i]?=(sfdPostGcdCode (entry+77))[i]?) ∧
    (∀ i < 77, P[entry+165+i]?=(sfdPeelTailCode (entry+165) entry exit)[i]?) := by
  let a := copyPeelOperandsCode entry
  let c := compareGcdCode (entry+20)
  let d := normalizePackedCode (entry+20+48)
  let m := sfdPostGcdCode (entry+77)
  let r := sfdPeelTailCode (entry+165) entry exit
  have la : a.length=20 := rfl
  have lc : c.length=48 := rfl
  have ld : d.length=9 := rfl
  have lm : m.length=88 := rfl
  have lr : r.length=77 := rfl
  have eq : sfdInnerCode entry exit=a++c++d++m++r := by
    simp only [sfdInnerCode,sfdInnerGcdCode,a,c,d,m,r,List.append_assoc]
  have all : ∀ i<(a++c++d++m++r).length, P[entry+i]?=(a++c++d++m++r)[i]? := by
    intro i hi
    rw [←eq]
    exact get i (by simpa [la,lc,ld,lm,lr] using hi)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [get i (by omega),eq,List.append_assoc,List.append_assoc,List.append_assoc,
      List.getElem?_append_left (la.symm ▸ hi)]
  · intro i hi
    have g := ddf_fetch P a c (d++m++r) entry
      (by simpa only [List.append_assoc] using all) i (lc.symm ▸ hi)
    simpa only [la,c,compareGcdCode,List.getElem?_map,List.getElem?_take_of_lt hi] using g
  · intro i hi
    have g := ddf_fetch P (a++c) d (m++r) entry
      (by simpa only [List.append_assoc] using all) i (ld.symm ▸ hi)
    simpa only [List.length_append,la,lc,Nat.add_assoc,Nat.reduceAdd] using g
  · intro i hi
    have g := ddf_fetch P (a++c++d) m r entry all i (lm.symm ▸ hi)
    simpa only [List.length_append,la,lc,ld,Nat.reduceAdd] using g
  · intro i hi
    have g := ddf_fetch P (a++c++d++m) r [] entry
      (by simpa only [List.append_nil] using all) i (lr.symm ▸ hi)
    simpa only [List.length_append,la,lc,ld,lm,Nat.reduceAdd] using g

set_option maxHeartbeats 3500000 in
-- Compose all four physical blocks with the same caller program and clock.
theorem sfdInnerCode_executes {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (P : Program) (input : Input F) (time entry exit N cap p w : ℕ)
    (x : SFD.InnerState F) (law : SFD.PeelAdmissible x)
    (size : x.remainder.natDegree+1 ≤ cap) (lim : cap ≤ N+1)
    (active : x.divisor ≠ 1)
    (get : ∀ i < 242, P[entry+i]?=(sfdInnerCode entry exit)[i]?)
    (ready : SfdInnerCheckpoint (run P input time) entry exit N cap p w x) :
    ∃ fuel, let z := run P input (time+fuel)
      SfdInnerCheckpoint z entry exit N cap p w (SFD.innerStep x) ∧
      z.fieldOps ≤ (run P input time).fieldOps+64*(cap-1)*x.divisor.natDegree := by
  let a := x.remainder/x.divisor
  let b := x.divisor
  let h := gcd a b
  let m := b/h
  let next := a/h
  let s := run P input time
  have aM : a.Monic := law.firstQuotient.1
  have bM : b.Monic := law.divisorMonic
  have bdeg : 0<b.natDegree := Nat.pos_of_ne_zero
    (fun z ↦ active (eq_one_of_monic_natDegree_zero bM z))
  have ad : a.natDegree+1 ≤ cap := by
    have le : a.natDegree ≤ x.remainder.natDegree := (monicQuotient law.remainderMonic bM law.divisorDvd).2
    omega
  have bd : b.natDegree+1 ≤ cap := by
    have le : b.natDegree ≤ x.remainder.natDegree := natDegree_le_of_dvd law.divisorDvd law.remainderMonic.ne_zero
    omega
  have pc : s.pc=entry := by
    rw [ready.pc]
    simp [show x.divisor.natDegree ≠ 0 from bdeg.ne']
  obtain ⟨copyFetch,gcdFetch,normFetch,postFetch,tailFetch⟩ := placeInner get
  let t1 := time+(3+(6*(a.natDegree+1)+1)+3+(6*(b.natDegree+1)+1)+2)
  let s1 := run P input t1
  have copy : SfdPeelCopied s s1 entry cap a b :=
    copyPeelOperands_executes P input time entry cap a b copyFetch pc ready.live ready.registers
      ready.zero ready.one ready.firstWidth ready.secondWidth ad bd ready.savedLeft ready.savedRight
  have nats1 (i : ℕ) (ne67 : i ≠ 67) (ne68 : i ≠ 68) (ne69 : i ≠ 69)
      (ne112 : i ≠ 112) (ne122 : i ≠ 122) : s1.naturals i=s.naturals i :=
    copy.control i ne67 ne68 ne69 ne112 ne122
  have leadingA : width a=a.natDegree+1 := if_neg aM.ne_zero
  have leadingB : width b=b.natDegree+1 := if_neg bM.ne_zero
  obtain ⟨k,gcdResult⟩ :=
    linkedMonicPackedGcd_rectangular P input t1 (entry+20) cap a b bM.ne_zero
      (leadingA.symm ▸ ad) (leadingB.symm ▸ bd) gcdFetch normFetch copy.pc copy.live
      ((nats1 0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ready.n0)
      (by rw [leadingB]; exact (nats1 1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ready.n1)
      (fun i hi ↦ (copy.fields i (Or.inl (by omega))).trans (ready.left i hi))
      (fun i hi ↦ (copy.fields _ (Or.inl (by rw [leadingB] at hi;omega))).trans
        (ready.right i (by
          have lt : i < b.natDegree+1 := by rw [← leadingB]; exact hi
          exact Nat.le_of_lt_succ lt)))
  let t2 := t1+k
  let s2 := run P input t2
  have gPC : s2.pc=entry+77 := by simpa only [Nat.add_assoc,Nat.reduceAdd] using gcdResult.pc
  have gNats (i : ℕ) (lo : 55 ≤ i) (ne67 : i ≠ 67) (ne68 : i ≠ 68) (ne69 : i ≠ 69)
      (ne112 : i ≠ 112) (ne122 : i ≠ 122) : s2.naturals i=s.naturals i :=
    (gcdResult.naturals i lo).trans (nats1 i ne67 ne68 ne69 ne112 ne122)
  have hM : h.Monic := gcdResult.monic
  have hFit : h.natDegree+1 ≤ cap := gcdResult.widthBound
  have addrs : SfdPeelAddresses s2 cap := innerFrame ready.registers
    (fun i hi ↦ gNats i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  let fuel3 := sfdPostGcdFuel h.natDegree (b.natDegree+1) (a.natDegree+1)
  let t3 := t2+fuel3
  let s3 := run P input t3
  have post : SfdPostGcdResult s2 s3 (entry+77) cap b a h :=
    sfdPostGcdCode_executes P input t2 (entry+77) cap b a h bM aM hM (gcd_dvd_right _ _)
      (gcd_dvd_left _ _) bd ad postFetch gPC gcdResult.live
      ((gNats 62 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ready.zero)
      ((gNats 63 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ready.one)
      gcdResult.width addrs
      ((gcdResult.naturals 112 (by decide)).trans copy.gWidth)
      ((gcdResult.naturals 122 (by decide)).trans copy.tWidth)
      (fun i hi ↦ (gcdResult.fields _ (by omega)).trans (copy.bDiv i hi))
      (fun i hi ↦ (gcdResult.fields _ (by omega)).trans (copy.aDiv i hi))
      (fun i hi ↦ gcdResult.coeffs i (by omega))
  have postPc : s3.pc=entry+165 := by simpa only [Nat.add_assoc,Nat.reduceAdd] using post.pc
  have capSpace : 7*cap+4 ≤ factorFieldBase (N+16) := by unfold factorFieldBase;omega
  have n3 (i : ℕ) (ok : i=62 ∨ i=63 ∨ i=74 ∨ i=75 ∨ i=93 ∨
      i=101 ∨ i=102 ∨ i=103 ∨ i=104 ∨ i=105 ∨ i=111 ∨ i=113 ∨ i=115 ∨
      i=116 ∨ i=118 ∨ i=120 ∨ i=121 ∨ i=123 ∨ 132 ≤ i) : s3.naturals i=s.naturals i :=
    (post.natFrame i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      (gNats i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have F3 (i : ℕ) (hi : factorFieldBase (N+16) ≤ i) : s3.fields i=s.fields i :=
    (post.fieldFrame i (by omega)).trans
      ((gcdResult.fields i (by omega)).trans (copy.fields i (Or.inr (by omega))))
  have stored : StoredFactors s3 (N+16) x.entries := ready.stored.transport
    (n3 74 (by decide)) (n3 75 (by decide)) F3
    (fun i hi ↦ n3 i (by
      have bound : 132 ≤ factorNatBase (N+16) := by unfold factorNatBase;omega
      omega))
  obtain ⟨mM,md0⟩ := monicQuotient bM hM (gcd_dvd_right _ _)
  obtain ⟨nextM,nd0⟩ := monicQuotient aM hM (gcd_dvd_left _ _)
  have md : m.natDegree+1 ≤ cap := by change m.natDegree ≤ b.natDegree at md0;omega
  have nd : next.natDegree+1 ≤ cap := by change next.natDegree ≤ a.natDegree at nd0;omega
  let out := if m=1 then x.entries else x.entries++[(m,x.index*x.multiplicityScale)]
  obtain ⟨ticks,endPC,endLive,R0,R1,R60,R105,finalStored,finalFee,left,right,
    high,preserved,finalRoom⟩ :=
    sfdPeelTailCode_executes P input t3 (entry+165) entry exit N (s3.naturals 60)
      x.index x.multiplicityScale cap (2*cap+2) (3*cap+2) (6*cap+2)
      next h m x.entries mM (by omega)
      tailFetch postPc post.live rfl
      ((n3 62 (by decide)).trans ready.zero) ((n3 63 (by decide)).trans ready.one)
      ((n3 101 (by decide)).trans ready.original) ((n3 104 (by decide)).trans ready.scale)
      ((n3 105 (by decide)).trans ready.index) post.factorWidth
      ((n3 115 (by decide)).trans ready.registers.factor)
      ((n3 116 (by decide)).trans ready.registers.tBank) post.residueWidth
      ((n3 118 (by decide)).trans ready.registers.gBank) post.gcdWidth
      ((n3 120 (by decide)).trans ready.registers.capacity)
      nd hFit md (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      post.residue post.savedGcd (fun i hi ↦ post.factor i (Nat.le_of_lt_succ hi)) stored
  let elapsed := (t1-time)+k+fuel3+ticks
  have timeline : time+elapsed=t3+ticks := by dsimp [elapsed,t3,t2,t1];omega
  let stop := run P input (t3+ticks)
  have nEnd (i : ℕ) (ok : i=62 ∨ i=63 ∨ i=93 ∨ i=101 ∨ i=102 ∨ i=103 ∨ i=104 ∨
      i=111 ∨ i=113 ∨ i=115 ∨ i=116 ∨ i=118 ∨ i=120 ∨ i=121 ∨ i=123) :
      stop.naturals i=s.naturals i :=
    (preserved i (by omega)).trans (n3 i (by omega))
  have savedA (i : ℕ) (hi : i ≤ next.natDegree) : stop.fields (2*cap+2+i)=next.coeff i :=
    (high _ (by omega) (by omega)).trans (post.residue i hi)
  have savedB (i : ℕ) (hi : i ≤ h.natDegree) : stop.fields (3*cap+2+i)=h.coeff i :=
    (high _ (by omega) (by omega)).trans (post.savedGcd i hi)
  have delta : (factorFields x.entries).length ≤ (factorFields out).length := by
    by_cases empty : m=1
    · simp [out,empty]
    · simp [out,empty,factorFields,List.map_append,List.flatten_append]
  have space3 : s3.fieldSpace ≤ factorFieldBase (N+16)+(factorFields out).length := by
    apply post.space.trans
    apply max_le _ (capSpace.trans (Nat.le_add_right _ _))
    apply gcdResult.fieldSpace.trans
    apply max_le _ (by omega)
    apply copy.room.trans
    exact max_le (ready.room.trans (Nat.add_le_add_left delta _)) (by omega)
  have stopSpace : stop.fieldSpace ≤ factorFieldBase (N+16)+(factorFields out).length :=
    finalRoom.trans (max_le space3 le_rfl)
  have z117 : stop.naturals 117=next.natDegree+1 :=
    (preserved 117 (by decide)).trans post.residueWidth
  have z119 : stop.naturals 119=h.natDegree+1 :=
    (preserved 119 (by decide)).trans post.gcdWidth
  have WDiv {u : F[X]} (hmonic : u.Monic) (dvd : h∣u) :
      (u/h).natDegree+1=u.natDegree+1-h.natDegree := by
    have eq := natDegree_divByMonic u hM
    rw [divByMonic_eq_div _ hM] at eq
    have deg := natDegree_le_of_dvd dvd hmonic.ne_zero
    omega
  have feeBound :
      (2*width b+4)*(width a+width b)+cap+1+cap+
        2*h.natDegree*((b/h).natDegree+1)+2*h.natDegree*((a/h).natDegree+1)
        ≤ 64*(cap-1)*b.natDegree := by
    have capEq : cap-1+1=cap := by omega
    have cost := sfdInnerCycle_charge (cap-1) b.natDegree (a.natDegree+1)
      h.natDegree (b.natDegree+1) (a.natDegree+1)
      bdeg (by omega) (by omega) (natDegree_le_of_dvd (gcd_dvd_right a b) bM.ne_zero)
      (by omega) (by omega)
    rw [leadingA,leadingB,WDiv bM (gcd_dvd_right a b),WDiv aM (gcd_dvd_left a b)]
    simpa only [capEq] using cost
  have fee : stop.fieldOps ≤ s.fieldOps+64*(cap-1)*b.natDegree := by
    rw [show stop.fieldOps=s3.fieldOps from finalFee,post.ops]
    have p := gcdResult.fieldOps
    change s2.fieldOps ≤ s1.fieldOps+((2*width b+4)*(width a+width b)+cap+1)+cap at p
    rw [show s1.fieldOps=s.fieldOps from copy.ops] at p
    omega
  refine ⟨elapsed,?_⟩
  dsimp only
  rw [timeline]
  refine ⟨?_,fee⟩
  rw [law.step_data]
  exact ⟨endPC,endLive,innerFrame ready.registers (fun i hi ↦ nEnd i (by omega)),
    R0,R1,R60,(nEnd 62 (by decide)).trans ready.zero,(nEnd 63 (by decide)).trans ready.one,
    (nEnd 93 (by decide)).trans ready.exponent,(nEnd 101 (by decide)).trans ready.original,
    (nEnd 102 (by decide)).trans ready.characteristic,(nEnd 103 (by decide)).trans ready.extension,
    (nEnd 104 (by decide)).trans ready.scale,R105,z117,z119,left,right,savedA,savedB,finalStored,stopSpace⟩

end ANTLocal.Ch20.SquarefreeKernels
end

@[expose] public section
namespace ANTLocal.Ch20.SquarefreeKernels

open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM
open ANTLocal.Ch20.DdfMachine

attribute [local irreducible] ANTLocal.Computation.FieldRAM.run

/-- Pack the initial persistent SFD operands for the same concrete loop used
on reentry. The caller's factor streams and outer-phase data survive. -/
theorem SfdPersistentInput.repackedCheckpoint {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (P : Program) (input : Input F) (time entry priorEntry again exit N cap p w : ℕ)
    (t : SFD.InnerState F) (prior : State F)
    (initial : SfdPersistentInput prior (run P input time) priorEntry cap
      ((t.remainder / t.divisor).natDegree + 1) (t.divisor.natDegree + 1)
      (t.remainder / t.divisor) t.divisor)
    (atEntry : (run P input time).pc = entry)
    (index : t.index = 1) (capFit : cap ≤ N + 1)
    (fitT : (t.remainder / t.divisor).natDegree + 1 ≤ cap)
    (fitG : t.divisor.natDegree + 1 ≤ cap)
    (r93 : (run P input time).naturals 93 = p ^ (w - 1))
    (r101 : (run P input time).naturals 101 = N)
    (r102 : (run P input time).naturals 102 = p)
    (r103 : (run P input time).naturals 103 = w)
    (r104 : (run P input time).naturals 104 = t.multiplicityScale)
    (stored : StoredFactors (run P input time) (N + 16) t.entries)
    (space : (run P input time).fieldSpace ≤ factorFieldBase (N + 16) + (factorFields t.entries).length)
    (fetch : ∀ i < 31, P[entry + i]? = (sfdRepackCode entry again exit)[i]?) :
    let a := t.remainder / t.divisor
    let b := t.divisor
    let done := time + 3 + (6 * cap + 1) + 3 + (6 * (a.natDegree + 1) + 1) +
      3 + (6 * (b.natDegree + 1) + 1) + 3 + 1
    let z := run P input done
    SfdInnerCheckpoint z again exit N cap p w t ∧ z.fieldOps = (run P input time).fieldOps := by
  let a := t.remainder / t.divisor
  let b := t.divisor
  let hw := initial.registers
  have packed := sfdRepackCode_executes P input time entry again exit cap (2 * cap + 2)
    (3 * cap + 2) a b atEntry initial.live hw.zero hw.one hw.residueBase hw.residueWidth
    hw.controlBase hw.controlWidth hw.phaseCapacity fitT fitG (by omega) (by omega)
    (fun i hi => initial.residue i (Nat.lt_succ_of_le hi))
    (fun i hi => initial.control i (Nat.lt_succ_of_le hi)) fetch
  have addr := SfdPeelAddresses.mk
    ((packed.nats 116 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hw.residueBase)
    ((packed.nats 118 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hw.controlBase)
    ((packed.nats 121 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hw.residueDividend)
    ((packed.nats 111 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hw.controlDividend)
    ((packed.nats 115 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hw.factorBase)
    ((packed.nats 113 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hw.scratch)
    ((packed.nats 123 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hw.workspace)
    ((packed.nats 120 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hw.phaseCapacity)
  have bankLimit : 4 * cap + 2 ≤ factorFieldBase (N + 16) := by unfold factorFieldBase; omega
  refine ⟨⟨packed.pc, packed.live, addr, packed.capRegister, packed.rightWidth, packed.residueDegree,
    (packed.nats 62 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hw.zero,
    (packed.nats 63 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hw.one,
    (packed.nats 93 (by decide) (by decide) (by decide) (by decide) (by decide)).trans r93,
    (packed.nats 101 (by decide) (by decide) (by decide) (by decide) (by decide)).trans r101,
    (packed.nats 102 (by decide) (by decide) (by decide) (by decide) (by decide)).trans r102,
    (packed.nats 103 (by decide) (by decide) (by decide) (by decide) (by decide)).trans r103,
    (packed.nats 104 (by decide) (by decide) (by decide) (by decide) (by decide)).trans r104,
    (packed.nats 105 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (hw.index.trans index.symm),
    (packed.nats 117 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hw.residueWidth,
    (packed.nats 119 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hw.controlWidth,
    packed.first, packed.second, ?_, ?_, ?_, ?_⟩, packed.ops⟩
  · intro i hi
    exact (packed.high _ (by omega)).trans (initial.residue i (Nat.lt_succ_of_le hi))
  · intro i hi
    exact (packed.high _ (by omega)).trans (initial.control i (Nat.lt_succ_of_le hi))
  · apply stored.transport
    · exact packed.nats 74 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact packed.nats 75 (by decide) (by decide) (by decide) (by decide) (by decide)
    · intro i hi
      exact packed.high i (by omega)
    · intro i hi
      simp only [factorNatBase] at hi
      exact packed.nats i (by omega) (by omega) (by omega) (by omega) (by omega)
  · refine packed.space.trans (max_le space ?_)
    have aFits : a.natDegree + 1 ≤ cap := fitT
    have bFits : b.natDegree + 1 ≤ cap := fitG
    have h : max (2 * cap + 2 + (a.natDegree + 1))
        (3 * cap + 2 + (b.natDegree + 1)) ≤ 4 * cap + 2 := max_le (by omega) (by omega)
    exact h.trans (bankLimit.trans (Nat.le_add_right _ _))

end ANTLocal.Ch20.SquarefreeKernels
end

@[expose] public section
namespace ANTLocal.Ch20.SquarefreeKernels

open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM
open ANTLocal.Ch17.DenseBezout ANTLocal.Ch20.DdfMachine

attribute [local irreducible] ANTLocal.Computation.FieldRAM.run

/-- The prelude through the first packed inner state, followed by the actual
caller continuation. The two branch addresses are resolved at assembly. -/
def sfdPositiveBootCode (initial continuation : Program) (rootEntry again exit : ℕ) : Program :=
  let entry := initial.length
  let beforeGcd := initial ++ saveSfdCode entry
  let resume := entry + 124
  let afterGcd := sfdQuotientCode (beforeGcd.length + 82) resume ++
    (persistentSfdInitCode resume ++ (sfdRepackCode (entry + 159) again exit ++ continuation))
  beforeGcd ++ packedDerivativeGcdBody beforeGcd.length rootEntry ++ afterGcd

private theorem sfdInitialCanonicalGcd {F : Type*} [Field F] [DecidableEq F] (f d : F[X])
    (nonzero : f ≠ 0) : monicGCD f d = gcd f d := by
  let x := EuclideanDomain.gcd f d
  have hx : x ≠ 0 := fun eq => nonzero (zero_dvd_iff.mp (eq ▸ EuclideanDomain.gcd_dvd_left f d))
  change x * C x.leadingCoeff⁻¹ = gcd f d
  rw [← show normalize x = x * C x.leadingCoeff⁻¹ by
    rw [normalize_apply, Polynomial.coe_normUnit_of_ne_zero hx]]
  apply dvd_antisymm_of_normalize_eq (normalize_idem _) (normalize_gcd _ _)
  · exact normalize_dvd_iff.mpr
      (dvd_gcd (EuclideanDomain.gcd_dvd_left f d) (EuclideanDomain.gcd_dvd_right f d))
  · exact dvd_normalize_iff.mpr
      (EuclideanDomain.dvd_gcd (gcd_dvd_left f d) (gcd_dvd_right f d))

private theorem sfdPositiveBoot_input_algebra {F : Type*} [Field F] [DecidableEq F]
    (f : F[X]) (monic : f.Monic) (nonzero : f.derivative ≠ 0) :
    let h := gcd f f.derivative
    let g := f /ₘ h
    g = f / monicGCD f f.derivative ∧ f / g = h ∧
      h.natDegree ≤ f.natDegree ∧ g.natDegree ≤ f.natDegree ∧ 0 < g.natDegree := by
  let h := gcd f f.derivative
  let g := f /ₘ h
  have hDiv : h ∣ f := gcd_dvd_left _ _
  have hZero : h ≠ 0 := fun eq => monic.ne_zero (zero_dvd_iff.mp (eq ▸ hDiv))
  have hMonic : h.Monic := (normalize_eq_self_iff_monic hZero).mp (normalize_gcd _ _)
  have exactDiv : f %ₘ h = 0 := (modByMonic_eq_zero_iff_dvd hMonic).mpr hDiv
  have product := modByMonic_add_div f h
  rw [exactDiv, zero_add] at product
  change h * g = f at product
  have gMonic : g.Monic := hMonic.of_mul_monic_left (by rw [product]; exact monic)
  have widths := congrArg natDegree product
  rw [natDegree_mul hMonic.ne_zero gMonic.ne_zero] at widths
  have lt := degree_derivative_lt monic.ne_zero
  rw [degree_eq_natDegree nonzero, degree_eq_natDegree monic.ne_zero, Nat.cast_lt] at lt
  have hDeg : h.natDegree < f.natDegree :=
    (natDegree_le_of_dvd (gcd_dvd_right _ _) nonzero).trans_lt lt
  change g = f / monicGCD f f.derivative ∧ f / g = h ∧
    h.natDegree ≤ f.natDegree ∧ g.natDegree ≤ f.natDegree ∧ 0 < g.natDegree
  refine ⟨?_, ?_, by omega, by omega, by omega⟩
  · rw [sfdInitialCanonicalGcd f f.derivative monic.ne_zero]
    exact divByMonic_eq_div f hMonic
  · exact (EuclideanDomain.eq_div_of_mul_eq_left gMonic.ne_zero product).symm

private theorem sfdPositiveBoot_charge (n d e : ℕ) (hn : 0 < n) (he : e ≤ n) :
    2 * n + (n - d) + 1 +
      ((2 * (n + 1) + 4) * (2 * (n + 1)) + (n + 1) + 1) + (n + 1) +
      2 * e * (n + 1 - e) ≤ 56 * n ^ 2 := by
  have gcd : (2 * (n + 1) + 4) * (2 * (n + 1)) ≤ 32 * n ^ 2 := calc
    _ ≤ (8 * n) * (4 * n) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring
  have division : 2 * e * (n + 1 - e) ≤ 4 * n ^ 2 := calc
    _ ≤ (2 * n) * (2 * n) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring
  have hn2 : n ≤ n ^ 2 := Nat.le_pow (by decide)
  omega

set_option maxHeartbeats 2500000 in
-- Fetch the concrete continuation and package the normalized source operands.
/-- From the actual positive-derivative prelude, reach the first checkpoint on
the reentrant inner tape with the exact source divisor and source remainder.
The prelude and packing carry the caller's already emitted factors. -/
theorem sfdPositiveBoot_executes {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (initial continuation : Program) (input : Input F) (time rootEntry again exit N p w : ℕ)
    (outer : SFD.State F) (monic : outer.remainder.Monic) (nonzero : outer.remainder.derivative ≠ 0)
    (active : 0 < outer.remainder.natDegree) (fits : outer.remainder.natDegree ≤ N) :
    let f := outer.remainder
    let n := f.natDegree
    let code := sfdPositiveBootCode initial continuation rootEntry again exit
    let s := run code input time
    s.pc = initial.length → s.status = .running → s.naturals 60 = n →
    (∀ i ≤ n, s.fields i = f.coeff i) →
    s.naturals 93 = p ^ (w - 1) → s.naturals 101 = N → s.naturals 102 = p →
    s.naturals 103 = w → s.naturals 104 = outer.multiplicityScale →
    StoredFactors s (N + 16) outer.entries →
    s.fieldSpace ≤ factorFieldBase (N + 16) + (factorFields outer.entries).length →
    ∃ done ≥ time,
      let z := run code input done
      let t : SFD.InnerState F := ⟨outer, f / monicGCD f f.derivative, 1⟩
      SfdInnerCheckpoint z again exit N (n + 1) p w t ∧
      z.pc = again ∧ z.fieldOps ≤ s.fieldOps + 56 * n ^ 2 := by
  intro f n code s pc live degree data r93 r101 r102 r103 r104 stored space
  let entry := initial.length
  let next := sfdRepackCode (entry + 159) again exit
  let tail := next ++ continuation
  obtain ⟨clock, clockGe, persistent, atRepack, charge, room, natFrame, fieldFrame⟩ :=
    sfdInitialPersistent_withFrame initial tail input time rootEntry n f rfl monic nonzero
      pc live degree data
  let h := gcd f f.derivative
  let g := f /ₘ h
  let cap := n + 1
  let t : SFD.InnerState F := ⟨outer, f / monicGCD f f.derivative, 1⟩
  obtain ⟨gEq, uEq, hFit, gFit, positive⟩ := sfdPositiveBoot_input_algebra f monic nonzero
  have control : t.divisor = g := gEq.symm
  have residue : t.remainder / t.divisor = h := by
    change f / t.divisor = h
    rw [control]
    exact uEq
  let mid := clock + persistentSfdInitFuel cap h.natDegree
  let y := run code input mid
  have prepared : SfdPersistentInput (run code input clock) y (entry + 124) cap
      ((t.remainder / t.divisor).natDegree + 1) (t.divisor.natDegree + 1)
      (t.remainder / t.divisor) t.divisor := by
    rw [residue, control]
    exact persistent
  have cut : 4 * n + 6 ≤ factorFieldBase (N + 16) := by
    have nle : n ≤ N := fits
    unfold factorFieldBase
    omega
  have stillStored : StoredFactors y (N + 16) t.entries := by
    apply stored.transport
    · exact natFrame 74 (by decide)
    · exact natFrame 75 (by decide)
    · intro i hi
      exact fieldFrame i (cut.trans hi)
    · intro i hi
      unfold factorNatBase at hi
      exact natFrame i (.inr (by omega))
  have stillRoom : y.fieldSpace ≤ factorFieldBase (N + 16) + (factorFields t.entries).length :=
    room.trans (max_le space (cut.trans (Nat.le_add_right _ _)))
  let save := saveSfdCode entry
  let deriv := packedDerivativeGcdBody (initial ++ save).length rootEntry
  let div := sfdQuotientCode ((initial ++ save).length + 82) (entry + 124)
  let persist := persistentSfdInitCode (entry + 124)
  let bootPrefix := initial ++ save ++ deriv ++ div ++ persist
  have split : code = bootPrefix ++ next ++ continuation := by
    dsimp [code, sfdPositiveBootCode, bootPrefix, save, deriv, div, persist, next, entry]
    simp only [List.append_assoc]
  have preLength : bootPrefix.length = entry + 159 := by
    simp only [bootPrefix, List.length_append, show save.length = 15 from rfl,
      show deriv.length = 82 from rfl, show div.length = 27 from rfl, show persist.length = 35 from rfl]
    change entry + 15 + 82 + 27 + 35 = entry + 159
    omega
  have fetch : ∀ i < 31, code[entry + 159 + i]? = (sfdRepackCode (entry + 159) again exit)[i]? := by
    intro i hi
    rw [split, List.append_assoc, List.getElem?_append_right (by omega), preLength,
      Nat.add_sub_cancel_left,
      List.getElem?_append_left (show i < next.length from hi)]
  have fitT : (t.remainder / t.divisor).natDegree + 1 ≤ cap := by
    rw [residue]
    exact Nat.add_le_add_right hFit 1
  have fitG : t.divisor.natDegree + 1 ≤ cap := by
    rw [control]
    exact Nat.add_le_add_right gFit 1
  have ready := prepared.repackedCheckpoint code input mid (entry + 159) (entry + 124) again exit
    N cap p w t (run code input clock) atRepack rfl (Nat.add_le_add_right fits 1) fitT fitG
    ((natFrame 93 (by decide)).trans r93) ((natFrame 101 (by decide)).trans r101)
    ((natFrame 102 (by decide)).trans r102) ((natFrame 103 (by decide)).trans r103)
    ((natFrame 104 (by decide)).trans r104) stillStored stillRoom fetch
  let done := mid + 3 + (6 * cap + 1) + 3 + (6 * ((t.remainder / t.divisor).natDegree + 1) + 1) +
    3 + (6 * (t.divisor.natDegree + 1) + 1) + 3 + 1
  refine ⟨done, by dsimp [done, mid]; omega, ready.1, ?_, ?_⟩
  · have gPositive : t.divisor.natDegree ≠ 0 := by rw [control]; exact positive.ne'
    exact ready.1.pc.trans (if_neg gPositive)
  · have bound := sfdPositiveBoot_charge n (width f.derivative) h.natDegree active hFit
    change y.fieldOps ≤ s.fieldOps + 2 * n + (n - width f.derivative) + 1 +
      ((2 * (n + 1) + 4) * (2 * (n + 1)) + (n + 1) + 1) + (n + 1) +
      2 * h.natDegree * (n + 1 - h.natDegree) at charge
    have charged : y.fieldOps ≤ s.fieldOps +
        (2 * n + (n - width f.derivative) + 1 +
          ((2 * (n + 1) + 4) * (2 * (n + 1)) + (n + 1) + 1) + (n + 1) +
          2 * h.natDegree * (n + 1 - h.natDegree)) := by
      simpa only [Nat.add_assoc] using charge
    exact (ready.2.le.trans charged).trans (Nat.add_le_add_left bound s.fieldOps)

end ANTLocal.Ch20.SquarefreeKernels
end

@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM
namespace ANTLocal.Ch20.SquarefreeKernels

/-- Verify the whole inner while loop, re-entering its same compiled
arithmetic block until the monic control divisor is one. -/
theorem sfdInnerLoop_executes {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (P : Program) (input : Input F) (time entry exit N cap p w : ℕ)
    (x : SFD.InnerState F) (law : SFD.PeelAdmissible x)
    (size : x.remainder.natDegree+1 ≤ cap) (lim : cap ≤ N+1)
    (get : ∀ i < 242, P[entry+i]?=(sfdInnerCode entry exit)[i]?)
    (ready : SfdInnerCheckpoint (run P input time) entry exit N cap p w x) :
    ∃ fuel, let z := run P input (time+fuel)
      let v := SFD.innerRun (x.remainder.natDegree+1) x
      SfdInnerCheckpoint z entry exit N cap p w v ∧
      v.divisor=1 ∧ SFD.PeelAdmissible v ∧ z.pc=exit ∧
      z.naturals 60=v.remainder.natDegree ∧
      (∀ i < cap, z.fields i=v.remainder.coeff i) ∧
      z.fieldOps ≤ (run P input time).fieldOps+64*(cap-1)*x.remainder.natDegree := by
  let R := fun (s : FieldRAM.State F) (t : SFD.InnerState F) ↦ SfdInnerCheckpoint s entry exit N cap p w t
  have init : x.remainder.natDegree ≤ cap-1 := by omega
  obtain ⟨fuel,reach,one,live,charge⟩ :=
    SFD.replayInnerRun P input (cap-1) 64 R x law init time ready
      (fun t u inv small nonunit pulled ↦
        sfdInnerCode_executes P input t entry exit N cap p w u inv (by omega) lim nonunit get pulled)
  let v := SFD.innerRun (x.remainder.natDegree+1) x
  let z := run P input (time+fuel)
  have atExit : z.pc=exit := by simpa [one] using reach.pc
  have degree : z.naturals 60=v.remainder.natDegree := by simpa [one] using reach.deg
  have value (i : ℕ) (hi : i<cap) : z.fields i=v.remainder.coeff i := by
    simpa [one] using reach.left i hi
  exact ⟨fuel,reach,one,live,atExit,degree,value,(Nat.le_add_right _ _).trans charge⟩

end ANTLocal.Ch20.SquarefreeKernels
end

@[expose] public section
open Polynomial EdFComplexity ANTLocal.Computation ANTLocal.Computation.FieldRAM
open ANTLocal.Ch20.DdfMachine
namespace ANTLocal.Ch20.SquarefreeKernels

set_option maxRecDepth 4096

def sfdRestOfPhase : Program :=
  sfdRepackCode 176 207 449 ++ sfdInnerCode 207 449 ++
    [.branchNatEq 60 62 16 450] ++ sfdRootCode 450 16

/-- The four addresses 176, 207, 449 and 450 are respectively the first
repack, reentrant peeling entry, unit test and characteristic-root entry. -/
def sfdBody : Program :=
  saveSfdCode 17 ++ packedDerivativeGcdBody 32 450 ++ sfdQuotientCode 114 141 ++
    persistentSfdInitCode 141 ++ sfdRestOfPhase

private def sfdPrefix : Program :=
  sfdStartCode 16 ++ [.branchNatEq 60 62 483 17]

private def sfdContinuation : Program :=
  sfdRestOfPhase ++ finishSfdTail 483

private theorem sfdPhase_code :
    sfdTape sfdBody = sfdPrefix ++ saveSfdCode 17 ++ packedDerivativeGcdBody 32 450 ++
      (sfdQuotientCode 114 141 ++ (persistentSfdInitCode 141 ++ sfdContinuation)) := by
  change sfdTape sfdBody = _
  have length : sfdBody.length = 466 := rfl
  have stop : 17+sfdBody.length=483 := by rw [length]
  unfold sfdTape
  dsimp only
  rw [stop]
  simp only [sfdPrefix,sfdBody,sfdContinuation,sfdRestOfPhase,List.append_assoc]

private theorem rootFetch_real :
    ∀ j < 33, (sfdTape sfdBody)[450+j]?=(sfdRootCode 450 16)[j]? := by
  intro j hj
  let left := sfdPrefix ++ saveSfdCode 17 ++ packedDerivativeGcdBody 32 450 ++
    sfdQuotientCode 114 141 ++ persistentSfdInitCode 141 ++ sfdRepackCode 176 207 449 ++
    sfdInnerCode 207 449 ++ [.branchNatEq 60 62 16 450]
  have length : left.length=450 := rfl
  have codeEq : sfdTape sfdBody=left++sfdRootCode 450 16++finishSfdTail 483 := by
    rw [sfdPhase_code]
    simp only [left,sfdContinuation,sfdRestOfPhase,List.append_assoc]
  rw [codeEq,List.append_assoc,List.getElem?_append_right (by omega : left.length ≤ 450+j),
    length,Nat.add_sub_cancel_left,List.getElem?_append_left (show j<(sfdRootCode 450 16).length from hj)]

private theorem repackFetch_real :
    ∀ j < 31, (sfdTape sfdBody)[176+j]?=(sfdRepackCode 176 207 449)[j]? := by
  intro j hj
  let left := sfdPrefix ++ saveSfdCode 17 ++ packedDerivativeGcdBody 32 450 ++
    sfdQuotientCode 114 141 ++ persistentSfdInitCode 141
  have length : left.length=176 := rfl
  have codeEq : sfdTape sfdBody=left++sfdRepackCode 176 207 449++(sfdInnerCode 207 449++
      [.branchNatEq 60 62 16 450]++sfdRootCode 450 16++finishSfdTail 483) := by
    rw [sfdPhase_code]
    simp only [left,sfdContinuation,sfdRestOfPhase,List.append_assoc]
  rw [codeEq,List.append_assoc,List.getElem?_append_right (by omega : left.length ≤ 176+j),
    length,Nat.add_sub_cancel_left,List.getElem?_append_left (show j<(sfdRepackCode 176 207 449).length from hj)]

private theorem innerFetch_real :
    ∀ j < 242, (sfdTape sfdBody)[207+j]?=(sfdInnerCode 207 449)[j]? := by
  intro j hj
  let left := sfdPrefix ++ saveSfdCode 17 ++ packedDerivativeGcdBody 32 450 ++
    sfdQuotientCode 114 141 ++ persistentSfdInitCode 141 ++ sfdRepackCode 176 207 449
  have length : left.length=207 := rfl
  have codeEq : sfdTape sfdBody=left++sfdInnerCode 207 449++
      ([.branchNatEq 60 62 16 450]++sfdRootCode 450 16++finishSfdTail 483) := by
    rw [sfdPhase_code]
    simp only [left,sfdContinuation,sfdRestOfPhase,List.append_assoc]
  rw [codeEq,List.append_assoc,List.getElem?_append_right (by omega : left.length ≤ 207+j),
    length,Nat.add_sub_cancel_left,List.getElem?_append_left (show j<(sfdInnerCode 207 449).length from hj)]

private theorem finalBranch_real : (sfdTape sfdBody)[449]?=some (.branchNatEq 60 62 16 450) := rfl

attribute [local irreducible] ANTLocal.Computation.FieldRAM.run

private theorem rootBits_le (p k : ℕ) : (p^k).size ≤ k*p.size+1 := by
  cases k with
  | zero => simp
  | succ k =>
    have lt : p^(k+1)<(2^p.size)^(k+1) :=
      Nat.pow_lt_pow_left (Nat.lt_size_self _) (by omega)
    rw [←pow_mul] at lt
    exact (Nat.size_le.mpr lt).trans (by rw [Nat.mul_comm p.size];omega)

private theorem joinedFees (N p w n m ordinary spent before : ℕ)
    (npos : 0<n) (nN : n ≤ N) (hp : 2 ≤ p) (shrink : p*m ≤ n)
    (bound : ordinary ≤ 120*N*n)
    (cost : spent ≤ before+ordinary+2*(m+1)*(p^(w-1)).size)
    (mpos : 0<m) :
    spent+sfdPotential N p ((w-1)*Nat.size p) m ≤
      before+sfdPotential N p ((w-1)*Nat.size p) n := by
  let E := (w-1)*Nat.size p
  have d : m ≤ n := (by omega : m ≤ 2*m).trans ((Nat.mul_le_mul_right _ hp).trans shrink)
  have b := Nat.mul_le_mul_left (2*(m+1)) (rootBits_le p (w-1))
  have excess : 2*(m+1) ≤ 8*N*n := by
    have a : n ≤ N*n := by
      simpa only [Nat.one_mul] using (Nat.mul_le_mul_right n (show 1 ≤ N by omega))
    rw [Nat.mul_assoc]
    omega
  have debit := packedRoot_amortized_charge n m p E hp mpos shrink
  have ample : ordinary+2*(m+1) ≤128*N*n := by
    rw [Nat.mul_assoc] at bound excess ⊢
    omega
  have root : 2*(m+1)*E ≤16*(n/p-m/p)*E := by
    exact debit.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 8 ≤ 16)))
  have pay := sfdPotential_pays N p E n m (ordinary+2*(m+1)) (2*(m+1)*E)
    hp shrink ample root
  change spent+sfdPotential N p E m ≤ before+sfdPotential N p E n
  change 2*(m+1)*(p^(w-1)).size ≤ 2*(m+1)*(E+1) at b
  rw [Nat.mul_add,Nat.mul_one] at b
  calc
    spent+sfdPotential N p E m ≤
        before+ordinary+2*(m+1)*(p^(w-1)).size+sfdPotential N p E m :=
      Nat.add_le_add_right cost _
    _ ≤ before+ordinary+(2*(m+1)*E+2*(m+1))+sfdPotential N p E m :=
      Nat.add_le_add_right (Nat.add_le_add_left b _) _
    _ = before+(ordinary+2*(m+1)+2*(m+1)*E+sfdPotential N p E m) := by ac_rfl
    _ ≤ _ := Nat.add_le_add_left pay before

set_option maxHeartbeats 3000000 in
-- Resolve the two concrete tape layouts and retain the guarded source state.
private theorem zeroSfdPhase {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (p w : ℕ) (hp : p.Prime) (hw : 0<w) (card : Fintype.card F=p^w)
    (f : F[X]) (time : ℕ) (t : SFD.State F)
    (hm : t.remainder.Monic) (hn : 0<t.remainder.natDegree)
    (nN : t.remainder.natDegree ≤ f.natDegree) (hz : t.remainder.derivative=0)
    (ready : OuterCheckpoint (run (sfdTape sfdBody) (polynomialInput [p,w] [f]) time)
      16 f.natDegree p w t) :
    ∃ tick,
      let P := sfdTape sfdBody
      let input := polynomialInput [p,w] [f]
      let u := SFD.outerStep p w t
      let phi := sfdPotential f.natDegree p ((w-1)*Nat.size p)
      OuterCheckpoint (run P input (time+tick)) 16 f.natDegree p w u ∧
      (run P input (time+tick)).fieldOps+phi u.remainder.natDegree ≤
        (run P input time).fieldOps+phi t.remainder.natDegree := by
  let N := f.natDegree
  let n := t.remainder.natDegree
  let P := sfdTape sfdBody
  let input := polynomialInput [p,w] [f]
  let s := run P input time
  let start := run P input (time+1)
  have nonunit : t.remainder ≠ 1 := fun e ↦ by simp [e] at hn
  have opened : start={s with pc:=17} := by
    simpa only [if_neg nonunit] using sfdGuard_executes sfdBody input time N p w t hm ready
  let suffix := sfdQuotientCode 114 141 ++ (persistentSfdInitCode 141 ++ sfdContinuation)
  have Pshape : P=(sfdPrefix++saveSfdCode sfdPrefix.length)++
    packedDerivativeGcdBody (sfdPrefix++saveSfdCode sfdPrefix.length).length 450++suffix := by
      rw [show sfdPrefix.length=17 from rfl,
        show (sfdPrefix++saveSfdCode 17).length=32 from rfl]
      exact sfdPhase_code
  have pc : start.pc=17 := by rw [opened]
  have live : start.status=.running := by rw [opened]; exact ready.live
  have reg : start.naturals 60=n := by rw [opened]; exact ready.degree
  have coefficients (i : ℕ) (hi : i ≤ n) : start.fields i=t.remainder.coeff i := by
    rw [opened]
    exact ready.polynomial i hi
  have init : SfdZeroPrelude start (run P input ((time+1)+sfdInitialZeroFuel n)) 450 n t.remainder := by
    rw [show start=run P input (time+1) from rfl,Pshape]
    apply sfdInitialZeroPrelude_executes sfdPrefix suffix input (time+1) 450 n t.remainder le_rfl hz
    · exact Pshape ▸ pc
    · exact Pshape ▸ live
    · exact Pshape ▸ reg
    · exact Pshape ▸ coefficients
  let T := (time+1)+sfdInitialZeroFuel n
  let z := run P input T
  have regs (i : ℕ) (hi : 71 ≤ i) : z.naturals i=s.naturals i :=
    (init.naturals i hi).trans (by rw [opened])
  have saveFields : ∀ i≥factorFieldBase (N+16), z.fields i=s.fields i := by
    intro i hi
    have high : 3*n+5 ≤ i := by unfold factorFieldBase at hi;omega
    exact (init.fields i high).trans (by rw [opened])
  have stored : StoredFactors z (N+16) t.entries := ready.factors.transport
    (regs 74 (by decide)) (regs 75 (by decide)) saveFields
    (fun i hi ↦ regs i (by unfold factorNatBase at hi;omega))
  have space : z.fieldSpace ≤ factorFieldBase (N+16)+(factorFields t.entries).length := by
    apply init.space.trans
    rw [opened]
    exact max_le ready.space (by unfold factorFieldBase;omega)
  obtain ⟨mono,pos,small,fuel,finished,ops⟩ :=
    sfdRootCode_resumes P input T 450 16 N p w t hp hw card hm hn hz nN rootFetch_real
      init.pc init.live init.degree ((regs 93 (by decide)).trans ready.exponent)
      ((regs 101 (by decide)).trans ready.original)
      ((regs 102 (by decide)).trans ready.characteristic)
      ((regs 103 (by decide)).trans ready.extension)
      ((regs 104 (by decide)).trans ready.scale) init.coefficients space stored
  let g := finitePthRoot p w t.remainder
  have eq := SFD.outerStep_zeroDerivative p w t hm hn hz
  let k := 1+sfdInitialZeroFuel n+fuel
  have clock : time+k=T+fuel := by dsimp [k,T];omega
  have paid : (run P input (T+fuel)).fieldOps ≤ s.fieldOps+3*n+2*(g.natDegree+1)*(p^(w-1)).size := by
    have spent : z.fieldOps=s.fieldOps+3*n := init.ops.trans (by rw [opened])
    exact ops.trans (by rw [spent])
  have head : 3*n ≤ 120*N*n := by
    exact Nat.mul_le_mul_right n (by omega)
  have cost := joinedFees N p w n g.natDegree (3*n) (run P input (T+fuel)).fieldOps
    s.fieldOps hn nN hp.two_le small.le head paid pos
  refine ⟨k,?_⟩
  dsimp only
  rw [clock,eq]
  exact ⟨finished,cost⟩

set_option maxHeartbeats 3800000 in
-- Replay the actual prelude, inner while loop, and residual branch.
private theorem positiveSfdPhase {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (p w : ℕ) [CharP F p] (hp : p.Prime) (hw : 0<w) (card : Fintype.card F=p^w)
    (f : F[X]) (time : ℕ) (t : SFD.State F) (valid : SFD.OuterCorrect f t)
    (nonunit : t.remainder ≠ 1) (nN : t.remainder.natDegree ≤ f.natDegree)
    (hz : t.remainder.derivative ≠ 0)
    (ready : OuterCheckpoint (run (sfdTape sfdBody) (polynomialInput [p,w] [f]) time)
      16 f.natDegree p w t) :
    ∃ tick,
      let P := sfdTape sfdBody
      let input := polynomialInput [p,w] [f]
      let u := SFD.outerStep p w t
      let phi := sfdPotential f.natDegree p ((w-1)*Nat.size p)
      OuterCheckpoint (run P input (time+tick)) 16 f.natDegree p w u ∧
      (run P input (time+tick)).fieldOps+phi u.remainder.natDegree ≤
        (run P input time).fieldOps+phi t.remainder.natDegree := by
  let N := f.natDegree
  let P := sfdTape sfdBody
  let input := polynomialInput [p,w] [f]
  let n := t.remainder.natDegree
  let init : SFD.InnerState F :=
    ⟨t,t.remainder/monicGCD t.remainder t.remainder.derivative,1⟩
  let u := SFD.innerRun (n+1) init
  let s := run P input time
  let start := run P input (time+1)
  have mono : t.remainder.Monic := valid.monic
  have hn : 0<n := Nat.pos_of_ne_zero (fun e ↦ nonunit (eq_one_of_monic_natDegree_zero mono e))
  have opened : start={s with pc:=17} := by
    simpa only [if_neg nonunit] using sfdGuard_executes sfdBody input time N p w t mono ready
  let bodyTail := sfdInnerCode 207 449 ++ [.branchNatEq 60 62 16 450] ++
    sfdRootCode 450 16 ++ finishSfdTail 483
  have Pboot : P=sfdPositiveBootCode sfdPrefix bodyTail 450 207 449 := by
    rw [show P=sfdTape sfdBody by rfl,sfdPhase_code]
    unfold sfdPositiveBootCode
    rw [show sfdPrefix.length=17 from rfl]
    dsimp only
    rw [show (sfdPrefix++saveSfdCode 17).length=32 from rfl]
    simp only [sfdContinuation,sfdRestOfPhase,bodyTail,Nat.reduceAdd,List.append_assoc]
  have boot :=
    sfdPositiveBoot_executes sfdPrefix bodyTail input (time+1) 450 207 449 N p w t mono hz hn nN
  rw [← Pboot] at boot
  have initStore : StoredFactors start (N+16) t.entries := by
    rw [opened]
    exact ready.factors.transport rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
  have initRoom : start.fieldSpace ≤ factorFieldBase (N+16)+(factorFields t.entries).length := by
    rw [opened];exact ready.space
  obtain ⟨begun,begunBound,placed,initPC,initOps⟩ := boot
    (by change start.pc=17;rw [opened])
    (by change start.status=.running;rw [opened];exact ready.live)
    (by change start.naturals 60=n;rw [opened];exact ready.degree)
    (fun i hi ↦ by change start.fields i=_;rw [opened];exact ready.polynomial i hi)
    (by change start.naturals 93=_;rw [opened];exact ready.exponent)
    (by change start.naturals 101=_;rw [opened];exact ready.original)
    (by change start.naturals 102=_;rw [opened];exact ready.characteristic)
    (by change start.naturals 103=_;rw [opened];exact ready.extension)
    (by change start.naturals 104=_;rw [opened];exact ready.scale)
    initStore initRoom
  obtain ⟨admissible,unit,remMono,remSize,remDerivative,scale,shrink⟩ :=
    SFD.outerPhaseData p w hp hw card t valid nonunit
  obtain ⟨fuelInner,reached,_,innerLaw,atEnd,finalDegree,finalCoeffs,innerFees⟩ :=
    sfdInnerLoop_executes P input begun 207 449 N (n+1) p w init admissible le_rfl
      (Nat.succ_le_succ nN) innerFetch_real placed
  let T := begun+fuelInner
  let z := run P input T
  let guarded := run P input (T+1)
  have branch : guarded={z with pc:=if u.remainder=1 then 16 else 450} := by
    have eq0 : u.remainder.natDegree=0 ↔ u.remainder=1 :=
      ⟨eq_one_of_monic_natDegree_zero remMono,fun h ↦ by simp [h]⟩
    change run P input (T+1)=_
    rw [run]
    change step P z=_
    have zpc : z.pc=449 := atEnd
    have zl : z.status=.running := reached.live
    have zd : z.naturals 60=u.remainder.natDegree := finalDegree
    have z0 : z.naturals 62=0 := reached.zero
    have get : P[449]?=some (.branchNatEq 60 62 16 450) := finalBranch_real
    simp [step,zpc,zl,get,zd,z0,eq0]
  have outerEq : SFD.outerStep p w t =
      if u.remainder=1 then u.toState else
        ⟨finitePthRoot p w u.remainder,p*u.multiplicityScale,u.entries⟩ := rfl
  have chargeOrdinary : z.fieldOps ≤ s.fieldOps+120*n^2 := by
    have startOps : start.fieldOps=s.fieldOps := by rw [opened]
    change (run P input begun).fieldOps ≤ start.fieldOps+56*n^2 at initOps
    rw [startOps] at initOps
    change z.fieldOps ≤ (run P input begun).fieldOps+64*((n+1)-1)*n at innerFees
    have sum := innerFees.trans (Nat.add_le_add_right initOps _)
    exact sum.trans_eq (by simp only [Nat.add_sub_cancel]; ring)
  have allowed : 120*n^2 ≤ 120*N*n := by
    simpa only [pow_two,Nat.mul_assoc] using
      Nat.mul_le_mul_left 120 (Nat.mul_le_mul_right n nN)
  have advanced : time ≤ T := by dsimp [T];omega
  by_cases terminal : u.remainder=1
  · have returned : guarded={z with pc:=16} := by rw [branch,if_pos terminal]
    have checkpoint : OuterCheckpoint guarded 16 N p w u.toState := by
      rw [returned]
      refine ⟨rfl,reached.live,finalDegree,reached.zero,reached.one,reached.original,
        reached.characteristic,reached.extension,reached.scale,reached.exponent,
        reached.stored.transport rfl rfl (fun _ _ => rfl) (fun _ _ => rfl),
        (fun i hi ↦ finalCoeffs i (Nat.lt_succ_of_le (hi.trans remSize))),reached.room⟩
    let ticks := T+1-time
    have clock : time+ticks=T+1 := by dsimp [ticks];omega
    have fee : guarded.fieldOps ≤ s.fieldOps+120*n^2 := by rw [returned];exact chargeOrdinary
    have pay := sfdPotential_pays N p ((w-1)*Nat.size p) n 0 (120*n^2) 0
      hp.two_le (by simp) (allowed.trans (Nat.mul_le_mul_right n (Nat.mul_le_mul_right N (by decide : 120 ≤ 128))))
      (Nat.zero_le _)
    have deg0 : u.remainder.natDegree=0 := by simp [terminal]
    refine ⟨ticks,?_⟩
    dsimp only
    rw [clock,outerEq,if_pos terminal]
    refine ⟨checkpoint,?_⟩
    change guarded.fieldOps+sfdPotential N p ((w-1)*Nat.size p) u.remainder.natDegree ≤
      s.fieldOps+sfdPotential N p ((w-1)*Nat.size p) n
    rw [deg0]
    simp only [Nat.add_zero] at pay
    omega
  · have entered : guarded={z with pc:=450} := by rw [branch,if_neg terminal]
    have positive : 0<u.remainder.natDegree :=
      Nat.pos_of_ne_zero (fun e ↦ terminal (eq_one_of_monic_natDegree_zero remMono e))
    have saved : StoredFactors guarded (N+16) u.entries := by
      rw [entered]
      exact reached.stored.transport rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
    have space : guarded.fieldSpace ≤ factorFieldBase (N+16)+(factorFields u.entries).length := by
      rw [entered];exact reached.room
    obtain ⟨monoRoot,posRoot,exactDegree,k,resumed,charged⟩ :=
      sfdRootCode_resumes P input (T+1) 450 16 N p w u.toState hp hw card
        remMono positive remDerivative (remSize.trans nN) rootFetch_real
        (by change guarded.pc=450;rw [entered])
        (by change guarded.status=.running;rw [entered];exact reached.live)
        (by change guarded.naturals 60=_;rw [entered];exact finalDegree)
        (by change guarded.naturals 93=_;rw [entered];exact reached.exponent)
        (by change guarded.naturals 101=_;rw [entered];exact reached.original)
        (by change guarded.naturals 102=_;rw [entered];exact reached.characteristic)
        (by change guarded.naturals 103=_;rw [entered];exact reached.extension)
        (by change guarded.naturals 104=_;rw [entered];exact reached.scale)
        (fun i hi ↦ by change guarded.fields i=_;rw [entered];exact finalCoeffs i (Nat.lt_succ_of_le (hi.trans remSize)))
        space saved
    let r := finitePthRoot p w u.remainder
    have hm : p*r.natDegree ≤ n := exactDegree.trans_le remSize
    have endCost : (run P input (T+1+k)).fieldOps ≤ s.fieldOps+120*n^2+
        2*(r.natDegree+1)*(p^(w-1)).size := by
      have op : guarded.fieldOps=z.fieldOps := by rw [entered]
      change (run P input (T+1+k)).fieldOps ≤ guarded.fieldOps+_ at charged
      rw [op] at charged
      exact charged.trans (Nat.add_le_add_right chargeOrdinary _)
    let ticks := T+1+k-time
    have clock : time+ticks=T+1+k := by dsimp [ticks];omega
    refine ⟨ticks,?_⟩
    dsimp only
    rw [clock,outerEq,if_neg terminal]
    exact ⟨resumed,joinedFees N p w n r.natDegree (120*n^2) _ s.fieldOps hn nN
      hp.two_le hm allowed endCost posRoot⟩

theorem sfdBody_verified : SfdPhaseCertificate sfdBody := by
  constructor
  intro F _ _ _ p w _ hp hw card f time t correct fits nonunit
  dsimp only
  intro state
  have hn : 0<t.remainder.natDegree :=
    Nat.pos_of_ne_zero (fun e ↦ nonunit (eq_one_of_monic_natDegree_zero correct.monic e))
  by_cases zero : t.remainder.derivative=0
  · exact zeroSfdPhase p w hp hw card f time t correct.monic hn fits zero state
  · exact positiveSfdPhase p w hp hw card f time t correct nonunit fits zero state

end ANTLocal.Ch20.SquarefreeKernels
end

@[expose] public section
open Polynomial ANTLocal.Computation
namespace ANTLocal.Ch20.Theorem_20_3_3
theorem squarefree_decomposition_complexity :
    ∃ (code : FieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F],
      ∀ (p w : ℕ) (f : F[X]), Nat.Prime p → 0 < w →
        Fintype.card F=p^w → f.Monic → 0 < f.natDegree →
        ∃ (out : FieldRAM.Output F) (factors : List (F[X] × ℕ)),
          ANTLocal.Ch20.factorizationOutput out factors ∧
          ANTLocal.Ch20.squarefreeDecomposition f factors ∧
          FieldRAM.ComputesWithWorkspace code (polynomialInput [p,w] [f]) out
            (C*(f.natDegree^2+(f.natDegree*(w-1)*Nat.size p+p-1)/p))
            (C*(f.natDegree+1)^2) := by
  exact ANTLocal.Ch20.SquarefreeKernels.squarefree_decomposition_of_phase_certificate
    ANTLocal.Ch20.SquarefreeKernels.sfdBody ANTLocal.Ch20.SquarefreeKernels.sfdBody_verified
end ANTLocal.Ch20.Theorem_20_3_3
end
