/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding
public import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

@[expose] public section
open Polynomial ANTLocal.Computation

namespace ANTLocal.Ch20.DistinctDegree.Quotient

open Polynomial ANTLocal.Computation.FieldRAM

/-- Dense descending monic division. The pivot slot keeps the quotient
coefficient while only strictly lower dividend slots are updated. -/
def quotientCode (entry ret : ℕ) : Program :=
  [.natConst 7 1, .natConst 6 0, .natSub 4 11 8,
    .branchNatEq 4 6 ret (entry+4), .natSub 4 4 7, .natAdd 1 4 8,
    .natAdd 1 1 10, .natAdd 2 4 10, .natAdd 3 9 6, .natConst 0 0,
    .branchNatLt 0 8 (entry+11) (entry+17), .fieldMul 12 1 3, .fieldSub 2 2 12,
    .natAdd 2 2 7, .natAdd 3 3 7, .natAdd 0 0 7, .jump (entry+10), .jump (entry+3)]

def quotientFuel (e w : ℕ) : ℕ := 4 + (w-e)*(9+7*e)

structure Registers {F : Type*} (s : State F) (e B U w S : ℕ) : Prop where
  degree : s.naturals 8=e
  divisor : s.naturals 9=B
  dividend : s.naturals 10=U
  width : s.naturals 11=w
  scratch : s.naturals 12=S

structure Limits (e B U w S cap : ℕ) : Prop where
  bank : B+e+1≤U
  range : U+w≤cap
  work : S+1≤cap
  workDivisor : S<B ∨ B+e<S
  workDividend : S<U ∨ U+w≤S

private def High {F : Type*} (s z : State F) : Prop :=
  ∀ r, 8≤r → z.naturals r=s.naturals r

private theorem High.trans {F : Type*} {s t z : State F} (h : High s t) (q : High t z) : High s z :=
  fun r hr ↦ (q r hr).trans (h r hr)

private theorem Registers.of_high {F : Type*} {s z : State F} {e B U w S : ℕ}
    (h : Registers s e B U w S) (frame : High s z) : Registers z e B U w S :=
  ⟨(frame 8 le_rfl).trans h.degree,(frame 9 (by decide)).trans h.divisor,
    (frame 10 (by decide)).trans h.dividend,(frame 11 (by decide)).trans h.width,
    (frame 12 (by decide)).trans h.scratch⟩

private structure Ready {F : Type*} (s : State F)
    (entry e B U w S j : ℕ) : Prop where
  regs : Registers s e B U w S
  pc : s.pc=entry+3
  live : s.status=.running
  zero : s.naturals 6=0
  one : s.naturals 7=1
  counter : s.naturals 4=j

private structure Inner {F : Type*} (s : State F)
    (entry e B U w S j k : ℕ) : Prop where
  regs : Registers s e B U w S
  pc : s.pc=entry+10
  live : s.status=.running
  zero : s.naturals 6=0
  one : s.naturals 7=1
  counter : s.naturals 4=j
  index : s.naturals 0=k
  pivot : s.naturals 1=U+(j+e)
  dest : s.naturals 2=U+(j+k)
  source : s.naturals 3=B+k

variable {F : Type*} [CommRing F] [Nontrivial F] {code : Program} {input : Input F}
variable {time entry ret e B U w S cap j k : ℕ}

private theorem startup
    (fetch : ∀ i<18, code[entry+i]?=(quotientCode entry ret)[i]?)
    (regs : Registers (run code input time) e B U w S)
    (pc : (run code input time).pc=entry) (live : (run code input time).status=.running) :
    let s := run code input time
    let z := run code input (time+3)
    Ready z entry e B U w S (w-e) ∧ z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧
      z.fieldSpace=s.fieldSpace ∧ High s z := by
  have f0 : code[entry]?=some (.natConst 7 1) := by
    have h : code[entry+0]?=some (.natConst 7 1) := fetch 0 (by decide)
    rwa [Nat.add_zero] at h
  have f1 : code[entry+1]?=some (.natConst 6 0) := fetch 1 (by decide)
  have f2 : code[entry+2]?=some (.natSub 4 11 8) := fetch 2 (by decide)
  have high (r : ℕ) (hr : 8≤r) : Function.update (Function.update (Function.update
      (run code input time).naturals 7 1) 6 0) 4 (w-e) r = (run code input time).naturals r := by
    simp [Function.update_of_ne (show r≠4 by omega),
      Function.update_of_ne (show r≠6 by omega),Function.update_of_ne (show r≠7 by omega)]
  simp only [run]
  simp [step,pc,live,f0,f1,f2,nextNat,Nat.add_assoc,regs.degree,regs.width,High,high]
  exact ⟨⟨⟨by simp [regs.degree],by simp [regs.divisor],by simp [regs.dividend],
    by simp [regs.width],by simp [regs.scratch]⟩,rfl,rfl,by simp,by simp,by simp⟩,high⟩

set_option maxHeartbeats 1800000 in
private theorem header
    (fetch : ∀ i<18, code[entry+i]?=(quotientCode entry ret)[i]?)
    (h : Ready (run code input time) entry e B U w S (j+1)) :
    let s := run code input time
    let z := run code input (time+7)
    Inner z entry e B U w S j 0 ∧ z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧
      z.fieldSpace=s.fieldSpace ∧ High s z := by
  have f3 : code[entry+3]?=some (.branchNatEq 4 6 ret (entry+4)) := fetch 3 (by decide)
  have f4 : code[entry+4]?=some (.natSub 4 4 7) := fetch 4 (by decide)
  have f5 : code[entry+5]?=some (.natAdd 1 4 8) := fetch 5 (by decide)
  have f6 : code[entry+6]?=some (.natAdd 1 1 10) := fetch 6 (by decide)
  have f7 : code[entry+7]?=some (.natAdd 2 4 10) := fetch 7 (by decide)
  have f8 : code[entry+8]?=some (.natAdd 3 9 6) := fetch 8 (by decide)
  have f9 : code[entry+9]?=some (.natConst 0 0) := fetch 9 (by decide)
  rcases h with ⟨⟨de,bs,us,ws,ss⟩,pc,live,zero,one,count⟩
  simp only [run]
  simp [step,pc,live,count,zero,one,f3,f4,f5,f6,f7,f8,f9,nextNat,Nat.add_assoc,
    de,us,bs]
  refine ⟨⟨⟨by simp [de],by simp [bs],by simp [us],by simp [ws],by simp [ss]⟩,
    rfl,rfl,by simp [zero],by simp [one],by simp,by simp,?_,?_,by simp⟩,?_⟩
  · simp [Nat.add_comm, Nat.add_left_comm]
  · simp [Nat.add_comm]
  · intro r hr
    simp [Function.update_of_ne (show r≠0 by omega),Function.update_of_ne (show r≠1 by omega),
      Function.update_of_ne (show r≠2 by omega),Function.update_of_ne (show r≠3 by omega),
      Function.update_of_ne (show r≠4 by omega)]

set_option maxHeartbeats 1500000 in
private theorem cell
    (fetch : ∀ i<18, code[entry+i]?=(quotientCode entry ret)[i]?)
    (h : Inner (run code input time) entry e B U w S j k) (hk : k<e)
    (sp : (run code input time).fieldSpace≤cap) (bounds : Limits e B U w S cap)
    (pivotWithin : j+e<w) :
    let s := run code input time
    let z := run code input (time+7)
    Inner z entry e B U w S j (k+1) ∧ z.fieldOps=s.fieldOps+2 ∧ z.fieldSpace≤cap ∧
      z.fields=Function.update (Function.update s.fields S
        (s.fields (U+(j+e))*s.fields (B+k))) (U+(j+k))
        (s.fields (U+(j+k))-s.fields (U+(j+e))*s.fields (B+k)) ∧ High s z := by
  have f10 : code[entry+10]?=some (.branchNatLt 0 8 (entry+11) (entry+17)) := fetch 10 (by decide)
  have f11 : code[entry+11]?=some (.fieldMul 12 1 3) := fetch 11 (by decide)
  have f12 : code[entry+12]?=some (.fieldSub 2 2 12) := fetch 12 (by decide)
  have f13 : code[entry+13]?=some (.natAdd 2 2 7) := fetch 13 (by decide)
  have f14 : code[entry+14]?=some (.natAdd 3 3 7) := fetch 14 (by decide)
  have f15 : code[entry+15]?=some (.natAdd 0 0 7) := fetch 15 (by decide)
  have f16 : code[entry+16]?=some (.jump (entry+10)) := fetch 16 (by decide)
  have away : U+(j+k)≠S := by rcases bounds.workDividend with h₁|h₂ <;> omega
  have range := bounds.range
  have work := bounds.work
  have bank := bounds.bank
  rcases h with ⟨⟨de,bs,us,ws,ss⟩,pc,live,zero,one,count,ix,pv,ds,src⟩
  simp only [run]
  simp [step,pc,live,de,ss,one,ix,pv,ds,src,hk,sp,max_le_iff,
    f10,f11,f12,f13,f14,f15,f16,nextNat,nextField,touch,Nat.add_assoc,Function.update_of_ne away]
  refine ⟨⟨⟨by simp [de],by simp [bs],by simp [us],by simp [ws],by simp [ss]⟩,
      rfl,rfl,zero,one,count,by simp,pv,by simp [ds,Nat.add_assoc],by simp [src,Nat.add_assoc]⟩,
    by omega,?_⟩
  intro r hr
  simp [Function.update_of_ne (show r≠0 by omega),Function.update_of_ne (show r≠2 by omega),
    Function.update_of_ne (show r≠3 by omega)]

private theorem leaveRow
    (fetch : ∀ i<18, code[entry+i]?=(quotientCode entry ret)[i]?)
    (h : Inner (run code input time) entry e B U w S j e) :
    let s := run code input time
    let z := run code input (time+2)
    Ready z entry e B U w S j ∧ z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧
      z.fieldSpace=s.fieldSpace ∧ High s z := by
  have f10 : code[entry+10]?=some (.branchNatLt 0 8 (entry+11) (entry+17)) := fetch 10 (by decide)
  have f17 : code[entry+17]?=some (.jump (entry+3)) := fetch 17 (by decide)
  simp only [run]
  simp [step,h.pc,h.live,h.index,h.regs.degree,f10,f17,High]
  exact ⟨⟨h.regs.degree,h.regs.divisor,h.regs.dividend,h.regs.width,h.regs.scratch⟩,
    rfl,rfl,h.zero,h.one,h.counter⟩

private theorem exit
    (fetch : ∀ i<18, code[entry+i]?=(quotientCode entry ret)[i]?)
    (h : Ready (run code input time) entry e B U w S 0) :
    let s := run code input time
    let z := run code input (time+1)
    z.pc=ret ∧ z.status=.running ∧ z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧
      z.fieldSpace=s.fieldSpace ∧ High s z := by
  have f3 : code[entry+3]?=some (.branchNatEq 4 6 ret (entry+4)) := fetch 3 (by decide)
  simp [run,step,h.pc,h.live,h.counter,h.zero,f3,High]


private structure Row {F : Type*} [CommRing F] [Nontrivial F] (s z : State F)
    (entry e B U w S j cap k : ℕ) : Prop where
  ready : Inner z entry e B U w S j k
  ops : z.fieldOps=s.fieldOps+2*k
  space : z.fieldSpace≤cap
  high : High s z
  cells : ∀ i<e, z.fields (U+(j+i)) =
    if i<k then s.fields (U+(j+i))-s.fields (U+(j+e))*s.fields (B+i)
    else s.fields (U+(j+i))
  frame : ∀ x, x≠S → (x < U+j ∨ U+j+e≤x) → z.fields x=s.fields x

private theorem innerLoop
    (fetch : ∀ i<18, code[entry+i]?=(quotientCode entry ret)[i]?)
    (h : Inner (run code input time) entry e B U w S j 0)
    (space : (run code input time).fieldSpace≤cap) (bounds : Limits e B U w S cap)
    (fit : j+e<w) (k : ℕ) (le : k≤e) :
    Row (run code input time) (run code input (time+7*k)) entry e B U w S j cap k := by
  have div := bounds.bank
  have workG := bounds.workDividend
  have workH := bounds.workDivisor
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact ⟨h,by simp,space,fun _ _ ↦ rfl,fun _ _ ↦ by simp,fun _ _ _ ↦ rfl⟩
  | succ k ih =>
    let t := time+7*k
    have old := ih (by omega)
    have lt : k<e := by omega
    obtain ⟨ready,ops,sp,mem,high⟩ :=
      cell (time:=t) fetch old.ready lt old.space bounds fit
    rw [show time+7*(k+1)=t+7 by dsimp [t]; omega]
    refine ⟨ready,?_,sp,old.high.trans high,?_,?_⟩
    · rw [ops,old.ops]
      omega
    · intro i hi
      have dst : U+(j+i)≠S := by rcases workG with x|x <;> omega
      by_cases eq : i=k
      · subst i
        have pivot : (run code input t).fields (U+(j+e)) =
            (run code input time).fields (U+(j+e)) :=
          old.frame _ (by rcases workG with x|x <;> omega) (Or.inr (by omega))
        have divisor : (run code input t).fields (B+k) = (run code input time).fields (B+k) :=
          old.frame _ (by rcases workH with x|x <;> omega) (Or.inl (by omega))
        rw [mem,Function.update_self,pivot,divisor,old.cells k hi,if_neg (Nat.lt_irrefl _),
          if_pos (by omega)]
      · rw [mem,Function.update_of_ne (show U+(j+i)≠U+(j+k) by omega),
          Function.update_of_ne dst,old.cells i hi]
        by_cases before : i<k
        · rw [if_pos before,if_pos (by omega)]
        · rw [if_neg before,if_neg (by omega)]
    · intro x work outside
      rw [mem,Function.update_of_ne (show x≠U+(j+k) by omega),Function.update_of_ne work]
      exact old.frame x work outside

private theorem row
    (fetch : ∀ i<18, code[entry+i]?=(quotientCode entry ret)[i]?)
    (h : Ready (run code input time) entry e B U w S (j+1))
    (space : (run code input time).fieldSpace≤cap) (bounds : Limits e B U w S cap)
    (fit : j+e<w) :
    let s := run code input time
    let z := run code input (time+(9+7*e))
    Ready z entry e B U w S j ∧ z.fieldOps=s.fieldOps+2*e ∧ z.fieldSpace≤cap ∧
      High s z ∧
      (∀ i<e, z.fields (U+(j+i))=
        s.fields (U+(j+i))-s.fields (U+(j+e))*s.fields (B+i)) ∧
      (∀ x, x≠S → (x<U+j ∨ U+j+e≤x) → z.fields x=s.fields x) := by
  obtain ⟨ih,hm,ho,hsp,hn⟩ := header fetch h
  let t := time+7
  have i := innerLoop (time:=t) fetch ih (hsp.symm ▸ space) bounds fit e le_rfl
  obtain ⟨ready,mem,ops,sp,high⟩ := leaveRow fetch i.ready
  dsimp only
  rw [show time+(9+7*e)=t+7*e+2 by dsimp [t]; omega]
  refine ⟨ready,?_,sp.symm ▸ i.space,hn.trans (i.high.trans high),?_,?_⟩
  · rw [ops,i.ops,ho]
  · intro k hk
    rw [mem,i.cells _ hk,if_pos hk,hm]
  · intro x work outside
    rw [mem,i.frame x work outside,hm]

private noncomputable def lowPart (p : F[X]) (j : ℕ) : F[X] :=
  ∑ i ∈ Finset.range j, monomial i (p.coeff i)

private theorem lowPart_coeff (p : F[X]) (j k : ℕ) :
    (lowPart p j).coeff k = if k<j then p.coeff k else 0 := by
  classical
  rw [lowPart, finsetSum_coeff]
  simp only [coeff_monomial,Finset.sum_ite_eq',Finset.mem_range]

private theorem lowPart_full {p : F[X]} {j : ℕ} (fit : p.degree < (j : ℕ)) :
    lowPart p j=p := by
  ext k
  rw [lowPart_coeff]
  split_ifs with h
  · rfl
  · exact ((degree_lt_iff_coeff_zero p j).mp fit k (Nat.le_of_not_gt h)).symm

private theorem coeff_shifted (h : F[X]) (c : F) (j i : ℕ) :
    (monomial j c * h).coeff i = if j ≤ i then c*h.coeff (i-j) else 0 := by
  rw [← C_mul_X_pow_eq_monomial,mul_assoc,coeff_C_mul,coeff_X_pow_mul']
  by_cases le : j ≤ i <;> simp [le]

private theorem coeff_step (h r : F[X]) (j i : ℕ) :
    (h*lowPart r (j+1)).coeff i = (h*lowPart r j).coeff i +
      if j ≤ i then r.coeff j*h.coeff (i-j) else 0 := by
  have next : lowPart r (j+1)=lowPart r j+monomial j (r.coeff j) := by
    unfold lowPart
    exact Finset.sum_range_succ _ _
  rw [next,mul_add,coeff_add,mul_comm h (monomial _ _),coeff_shifted]

private theorem coeff_pivot (h r : F[X]) (mono : h.Monic) (degree : h.natDegree=e) (j : ℕ) :
    (h*lowPart r (j+1)).coeff (j+e)=r.coeff j := by
  have below : (h*lowPart r j).coeff (j+e)=0 := by
    rw [lowPart,Finset.mul_sum,finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro i hi
    have lt : i<j := Finset.mem_range.mp hi
    rw [mul_comm h,coeff_shifted,if_pos (by omega),
      coeff_eq_zero_of_natDegree_lt (show h.natDegree<j+e-i by omega),mul_zero]
  rw [coeff_step,below,if_pos (by omega),show j+e-j=e by omega,← degree,
    mono.coeff_natDegree,mul_one,zero_add]


private structure Descend {F : Type*} [CommRing F] [Nontrivial F] (s z : State F)
    (entry e B U w S cap : ℕ) (h q v : F[X]) (j : ℕ) : Prop where
  ready : Ready z entry e B U w S 0
  ops : z.fieldOps=s.fieldOps+2*e*j
  space : z.fieldSpace≤cap
  high : High s z
  low : ∀ i<e, z.fields (U+i)=v.coeff i
  upper : ∀ i<w-e, z.fields (U+(e+i))=q.coeff i
  frame : ∀ x, x≠S → (x<U ∨ U+w≤x) → z.fields x=s.fields x

set_option maxHeartbeats 1400000 in
private theorem descend
    (fetch : ∀ i<18, code[entry+i]?=(quotientCode entry ret)[i]?)
    (bounds : Limits e B U w S cap) (space : (run code input time).fieldSpace≤cap)
    (pol q v : F[X]) (mono : pol.Monic) (degree : pol.natDegree=e)
    (remainderFit : v.degree < (e : ℕ)) (j : ℕ) (fit : j+e≤w)
    (ready : Ready (run code input time) entry e B U w S j)
    (active : ∀ i<j+e, (run code input time).fields (U+i)=(pol*lowPart q j+v).coeff i)
    (saved : ∀ i, j ≤ i → i<w-e → (run code input time).fields (U+(e+i))=q.coeff i)
    (divisor : ∀ i<e, (run code input time).fields (B+i)=pol.coeff i) :
    Descend (run code input time) (run code input (time+j*(9+7*e)))
      entry e B U w S cap pol q v j := by
  have apart := bounds.bank
  have workG := bounds.workDividend
  have workH := bounds.workDivisor
  induction j generalizing time with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero]
    refine ⟨ready,by simp,space,fun _ _ ↦ rfl,?_,fun i hi ↦ saved i (Nat.zero_le _) hi,
      fun _ _ _ ↦ rfl⟩
    intro i hi
    simpa [lowPart] using active i (by omega)
  | succ j ih =>
    let t := time+(9+7*e)
    have pfit : j+e<w := by omega
    obtain ⟨pre,op,sp,high,write,frame⟩ := row (time:=time) fetch ready space bounds pfit
    have pivot : (run code input time).fields (U+(j+e))=q.coeff j := by
      rw [active _ (by omega),coeff_add,coeff_pivot pol q mono degree j,
        (degree_lt_iff_coeff_zero v e).mp remainderFit _ (by omega),add_zero]
    have living : ∀ i<j+e, (run code input t).fields (U+i)=(pol*lowPart q j+v).coeff i := by
      intro i hi
      rw [coeff_add]
      have old := active i (by omega)
      rw [coeff_add,coeff_step] at old
      by_cases lo : i<j
      · rw [frame _ (by rcases workG with z|z <;> omega) (Or.inl (by omega)),old,if_neg (by omega)]
        simp
      · let k := i-j
        have ke : k<e := by dsimp [k]; omega
        have ik : i=j+k := by dsimp [k]; omega
        calc
          (run code input t).fields (U+i) =
              (run code input time).fields (U+i)-q.coeff j*pol.coeff k := by
            rw [ik,write _ ke,pivot,divisor _ ke]
          _ = (pol*lowPart q j).coeff i+v.coeff i := by
            rw [old,if_pos (by omega)]
            dsimp [k]
            ring
    have recorded : ∀ i, j ≤ i → i<w-e → (run code input t).fields (U+(e+i))=q.coeff i := by
      intro i ji iw
      rw [frame _ (by rcases workG with x|x <;> omega) (Or.inr (by omega))]
      by_cases eq : i=j
      · subst i
        simpa only [Nat.add_comm e j] using pivot
      · exact saved _ (by omega) iw
    have keepDiv : ∀ i<e, (run code input t).fields (B+i)=pol.coeff i := by
      intro i hi
      rw [frame _ (by rcases workH with x|x <;> omega) (Or.inl (by omega)),divisor _ hi]
    have next := ih (time:=t) sp (by omega) pre living recorded keepDiv
    have clock : time+(j+1)*(9+7*e)=t+j*(9+7*e) := by
      dsimp [t]
      rw [Nat.add_mul,one_mul]
      omega
    rw [clock]
    refine ⟨next.ready,?_,next.space,high.trans next.high,next.low,next.upper,?_⟩
    · rw [next.ops,op,Nat.mul_add,mul_one]
      omega
    · intro x away outside
      exact (next.frame x away outside).trans (frame x away (by omega))

/-- The packed quotient, ordinary low-degree remainder, and resources of a
single monic division in the same machine used by the factorization loop. -/
structure Outcome {F : Type*} [CommRing F] [Nontrivial F] (s z : State F)
    (ret e B U w S cap : ℕ) (g h : F[X]) : Prop where
  pc : z.pc=ret
  live : z.status=.running
  fieldOps : z.fieldOps=s.fieldOps+2*e*(w-e)
  fieldSpace : z.fieldSpace≤cap
  quotient : ∀ i<w-e, z.fields (U+(e+i))=(g /ₘ h).coeff i
  remainder : ∀ i<e, z.fields (U+i)=(g %ₘ h).coeff i
  fields : ∀ x, x≠S → (x<U ∨ U+w≤x) → z.fields x=s.fields x
  naturals : ∀ r, 8≤r → z.naturals r=s.naturals r

private theorem quotient_fit (g h : F[X]) (mono : h.Monic) (degree : h.natDegree=e)
    (fit : g.degree < (w : ℕ)) (le : e≤w) : (g /ₘ h).degree < ((w-e : ℕ) : WithBot ℕ) := by
  by_cases smaller : g.degree < h.degree
  · rw [(divByMonic_eq_zero_iff mono).mpr smaller,degree_zero]
    exact WithBot.bot_lt_coe _
  · have qnz : g /ₘ h ≠ 0 := fun eq ↦ smaller ((divByMonic_eq_zero_iff mono).mp eq)
    have gnz : g≠0 := by intro eq; simp [eq] at qnz
    have cost := degree_add_divByMonic mono (le_of_not_gt smaller)
    rw [degree_eq_natDegree mono.ne_zero,degree,degree_eq_natDegree qnz,
      degree_eq_natDegree gnz,←Nat.cast_add,Nat.cast_inj] at cost
    rw [degree_eq_natDegree gnz,Nat.cast_lt] at fit
    rw [degree_eq_natDegree qnz,Nat.cast_lt]
    omega

/-- Physical monic division leaves the divisor unchanged, overwrites the
dividend bank with low remainder and high quotient, and preserves the
pre-existing registers above the loop's scratch registers. -/
theorem division_correct (g h : F[X]) (mono : h.Monic) (degree : h.natDegree=e)
    (fit : g.degree < (w : ℕ)) (le : e≤w)
    (fetch : ∀ i<18, code[entry+i]?=(quotientCode entry ret)[i]?)
    (regs : Registers (run code input time) e B U w S)
    (bounds : Limits e B U w S cap)
    (pc : (run code input time).pc=entry) (live : (run code input time).status=.running)
    (space : (run code input time).fieldSpace≤cap)
    (dvdMem : ∀ i<w, (run code input time).fields (U+i)=g.coeff i)
    (dvrMem : ∀ i<e, (run code input time).fields (B+i)=h.coeff i) :
    Outcome (run code input time) (run code input (time+quotientFuel e w)) ret e B U w S cap g h := by
  let q := g /ₘ h
  let v := g %ₘ h
  have hf : lowPart q (w-e)=q := lowPart_full (quotient_fit g h mono degree fit le)
  have vf : v.degree < (e : ℕ) := by
    simpa [v,degree_eq_natDegree mono.ne_zero,degree] using degree_modByMonic_lt g mono
  have identity : h*lowPart q (w-e)+v=g := by
    rw [hf,add_comm]
    exact modByMonic_add_div g h
  obtain ⟨ready,mem,ops,room,high⟩ := startup fetch regs pc live
  have descendResult := descend (time:=time+3) fetch bounds (room.symm ▸ space) h q v mono degree vf
    (w-e) (by omega) ready
    (fun i hi ↦ by rw [identity,mem,dvdMem _ (by omega)])
    (fun i hi hw ↦ (False.elim (by omega)))
    (fun i hi ↦ by rw [mem,dvrMem _ hi])
  obtain ⟨halt,run',data,charge,sp,naturals⟩ := exit fetch descendResult.ready
  have timeEq : time+quotientFuel e w = time+3+(w-e)*(9+7*e)+1 := by
    unfold quotientFuel
    omega
  rw [timeEq]
  refine ⟨halt,run',?_,sp.symm ▸ descendResult.space,?_,?_,?_,high.trans (descendResult.high.trans naturals)⟩
  · rw [charge,descendResult.ops,ops]
  · intro i hi
    rw [data,descendResult.upper _ hi]
  · intro i hi
    rw [data,descendResult.low _ hi]
  · intro i hi out
    rw [data,descendResult.frame _ hi out,mem]

/-- The low part is all zero when the monic divisor exactly divides the
input, as needed when DDF removes one entire factor. -/
theorem Outcome.exact_remainder {s z : State F} {g h : F[X]}
    (out : Outcome s z ret e B U w S cap g h) (mono : h.Monic) (divides : h ∣ g)
    (i : ℕ) (hi : i<e) : z.fields (U+i)=0 := by
  rw [out.remainder i hi,(modByMonic_eq_zero_iff_dvd mono).mpr divides,coeff_zero]

end ANTLocal.Ch20.DistinctDegree.Quotient
end
