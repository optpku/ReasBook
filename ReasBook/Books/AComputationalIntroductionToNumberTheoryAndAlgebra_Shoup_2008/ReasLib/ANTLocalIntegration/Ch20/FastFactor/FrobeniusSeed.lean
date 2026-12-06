/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.Theorem_20_1_1
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic

/-! The first Frobenius power from the two-parameter input of Exercise 20.13.
The extra parameter m remains in register 700 through the complete power. -/
@[expose] public section
namespace ANTLocal.Ch20.FastFactor.Seed
open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM
open ANTLocal.Ch20.FrobeniusMachine ANTLocal.Ch20.FrobeniusMachine.IPTInput
open ANTLocal.Ch20.FrobeniusMachine.PowerControl

def seedSetup : Program :=
  [.natConst 40 0, .natConst 41 1, .natAdd 14 1 40, .natAdd 21 2 40,
   .natSub 17 21 41, .natAdd 22 21 17, .natAdd 18 22 17,
   .natAdd 23 18 17, .natAdd 19 23 17, .natAdd 42 17 17,
   .natAdd 24 19 42, .natAdd 20 24 42, .natAdd 43 21 41,
   .fieldConst 43 1, .fieldConst 22 1, .fieldConst 18 1,
   .natAdd 700 0 40, .natConst 69 1]

structure Control {F : Type*} (s : State F) (d m q : ℕ) : Prop where
  m700 : s.naturals 700=m
  zero : s.naturals 40=0
  one : s.naturals 41=1
  regs : PowerRegs s d q (s.naturals 15)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem setupFromTwo {F : Type*} [Ring F] (code : Program) (input : Input F)
    (t entry d m q : ℕ) (hd : 0 < d)
    (fetch : ∀ j < 18, code[entry+j]? = seedSetup[j]?)
    (pc : (run code input t).pc=entry) (runStatus : (run code input t).status=.running)
    (save : (run code input t).naturals 0=m) (r0 : (run code input t).naturals 1=q) (r1 : (run code input t).naturals 2=d+1) :
    let s := run code input t
    let z := run code input (t+18)
    z.pc=entry+18 ∧ z.status=.running ∧ z.fieldOps=s.fieldOps ∧
      z.fieldSpace ≤ max s.fieldSpace (3*d+2) ∧ z.fields=setupFields s.fields d ∧
      z.naturals 14=q ∧ z.naturals 17=d ∧ z.naturals 18=3*d+1 ∧
      z.naturals 19=5*d+1 ∧ z.naturals 20=9*d+1 ∧ z.naturals 21=d+1 ∧
      z.naturals 22=2*d+1 ∧ z.naturals 23=4*d+1 ∧ z.naturals 24=7*d+1 ∧
      z.naturals 700=m ∧ z.naturals 40=0 ∧ z.naturals 41=1 := by
  have f0 : code[entry]?=some (.natConst 40 0) := by simpa [seedSetup] using fetch 0 (by decide)
  have f1 : code[entry+1]?=some (.natConst 41 1) := fetch 1 (by decide)
  have f2 : code[entry+2]?=some (.natAdd 14 1 40) := fetch 2 (by decide)
  have f3 : code[entry+3]?=some (.natAdd 21 2 40) := fetch 3 (by decide)
  have f4 : code[entry+4]?=some (.natSub 17 21 41) := fetch 4 (by decide)
  have f5 : code[entry+5]?=some (.natAdd 22 21 17) := fetch 5 (by decide)
  have f6 : code[entry+6]?=some (.natAdd 18 22 17) := fetch 6 (by decide)
  have f7 : code[entry+7]?=some (.natAdd 23 18 17) := fetch 7 (by decide)
  have f8 : code[entry+8]?=some (.natAdd 19 23 17) := fetch 8 (by decide)
  have f9 : code[entry+9]?=some (.natAdd 42 17 17) := fetch 9 (by decide)
  have f10 : code[entry+10]?=some (.natAdd 24 19 42) := fetch 10 (by decide)
  have f11 : code[entry+11]?=some (.natAdd 20 24 42) := fetch 11 (by decide)
  have f12 : code[entry+12]?=some (.natAdd 43 21 41) := fetch 12 (by decide)
  have f13 : code[entry+13]?=some (.fieldConst 43 1) := fetch 13 (by decide)
  have f14 : code[entry+14]?=some (.fieldConst 22 1) := fetch 14 (by decide)
  have f15 : code[entry+15]?=some (.fieldConst 18 1) := fetch 15 (by decide)
  have f16 : code[entry+16]?=some (.natAdd 700 0 40) := fetch 16 (by decide)
  have f17 : code[entry+17]?=some (.natConst 69 1) := fetch 17 (by decide)
  simp only [run]
  simp [step,pc,runStatus,f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13,f14,f15,f16,f17,
    nextNat,nextField,touch,save,r0,r1,Nat.add_assoc,setupFields]
  try omega
  refine ⟨?_,?_,by omega,by omega,by omega,by omega,by omega,by omega⟩
  · have hmax : max 3 (1 + (d + (d + 1))) = 2*d+2 := by
      rw [max_eq_right (by omega)]
      omega
    rw [hmax,show d+(2*d+2)=3*d+2 by omega]
    omega
  · rw [show d+(1+d)=2*d+1 by omega, show d+(1+(d+d))=3*d+1 by omega]

private theorem tick {F : Type*} [Field F] (P : Program) (I : Input F) (t : ℕ) :
    run P I (t+1)=step P (run P I t) := rfl

attribute [local irreducible] run

set_option maxHeartbeats 800000 in
private theorem setup_run {F : Type*} [Field F] (code : Program) (f : F[X]) (m q : ℕ)
    (pos : 0<f.natDegree) (fetch : ∀ j<18, code[j]?=seedSetup[j]?) :
    let d := f.natDegree
    let input := polynomialInput [m,q] [f]
    let z := run code input 18
    z.pc=18 ∧ z.status=.running ∧ z.fieldOps=0 ∧ z.fieldSpace≤3*d+2 ∧
      z.fields=setupFields (initial input).fields d ∧ Control z d m q := by
  let d := f.natDegree
  let I := polynomialInput [m,q] [f]
  have s : (initial I).fieldSpace=d+1 := by simp [I,d,initial,polynomialInput,polynomialCoefficients]
  have start : run code I 0=initial I := by rw [run]
  obtain ⟨pc,live,ops,space,fields,ex,wd,ac,wk,sc,b,u,p,o,sv,zero,one⟩ :=
    setupFromTwo code I 0 0 d m q pos (fun j hj=>by simpa using fetch j hj) (by rw [start]; rfl) (by rw [start]; rfl)
      (by rw [start]; rfl) (by rw [start]; rfl) (by rw [start]; rfl)
  rw [start] at ops space fields
  exact ⟨pc,live,ops,space.trans (max_le (by change (initial I).fieldSpace≤_; omega) le_rfl),
    fields,sv,zero,one,ex,rfl,wd,ac,wk,sc,b,u,p,o⟩

def fixBase : Program := [.branchNatEq 17 41 19 22, .fieldConst 21 0, .fieldSub 21 21 40, .jump 22]
def seedCode : Program := seedSetup ++ (fixBase ++ (highestMaskCode 22 ++ modularPowerCode 30))

def Covers (P : Program) (e : ℕ) (xs : Program) := ∀ j<xs.length, P[e+j]?=xs[j]?
private theorem subsites {P a b : Program} {e : ℕ} (h : Covers P e (a++b)) :
    Covers P e a ∧ Covers P (e+a.length) b := by
  constructor
  · intro j hj
    exact (h j (by simp; omega)).trans (List.getElem?_append_left hj)
  · intro j hj
    simpa only [Nat.add_assoc,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
      using h (a.length+j) (by simp; omega)

private noncomputable def patched {F : Type*} [Ring F] (f : F[X]) (m q : ℕ) : ℕ → F :=
  let init := (initial (polynomialInput [m,q] [f])).fields
  let fields := setupFields init f.natDegree
  if f.natDegree=1 then Function.update fields 2 (-(init 0)) else fields

private theorem patched_banks {F : Type*} [Field F] (f : F[X]) (m q : ℕ)
    (hm : f.Monic) (hd : 0<f.natDegree) (z : State F) (h : z.fields=patched f m q) :
    PowerBanks z f.natDegree f ((X : F[X]) %ₘ f) 1 := by
  have orig (i : ℕ) : (initial (polynomialInput [m,q] [f])).fields i=f.coeff i :=
    (setup_input_headers q f).2.2.2 i
  by_cases lin : f.natDegree=1
  · have remX : (X : F[X]) %ₘ f = C (-(f.coeff 0)) := by
      have e : f=X-C (-f.coeff 0) := by simpa using hm.eq_X_add_C lin
      calc X %ₘ f = X %ₘ (X-C (-f.coeff 0)) := congrArg (_ %ₘ ·) e
           _ = _ := by rw [modByMonic_X_sub_C_eq_C_eval]; simp
    have high (i : ℕ) (hi : 1< i) : f.coeff i=0 := coeff_eq_zero_of_natDegree_lt (by omega)
    constructor
    · intro i hi
      rw [h]
      simp only [patched,lin,if_true,setupFields,Nat.reduceAdd,Nat.reduceMul]
      simp only [Function.update_of_ne (show i≠2 by omega),Function.update_of_ne (show i≠3 by omega),
        Function.update_of_ne (show i≠4 by omega),orig]
    · intro i hi
      obtain rfl : i=0 := by omega
      simp [h,patched,lin,remX,setupFields,orig]
    · intro i hi
      obtain rfl : i=0 := by omega
      simp [h,patched,lin,setupFields]
    · intro i hi
      obtain rfl : i=0 := by omega
      simp [h,patched,lin,setupFields]
    · intro i hi
      simp only [h,patched,lin,if_true,setupFields,Nat.reduceMul,Nat.reduceAdd,
        Function.update_of_ne (show 6+i≠2 by omega),Function.update_of_ne (show 6+i≠3 by omega),
        Function.update_of_ne (show 6+i≠4 by omega),orig,high _ (by omega : 1<6+i)]
    · intro i hi
      simp only [h,patched,lin,if_true,setupFields,Nat.reduceMul,Nat.reduceAdd,
        Function.update_of_ne (show 8+i≠2 by omega),Function.update_of_ne (show 8+i≠3 by omega),
        Function.update_of_ne (show 8+i≠4 by omega),orig,high _ (by omega : 1<8+i)]
  · have hd2 : 2≤f.natDegree := by omega
    have remX : (X : F[X]) %ₘ f = X := by
      apply (modByMonic_eq_self_iff hm).mpr
      rw [degree_X,degree_eq_natDegree hm.ne_zero]
      exact_mod_cast (show 1<f.natDegree by omega)
    have fields : z.fields=setupFields (initial (polynomialInput [q] [f])).fields f.natDegree := by
      have same : (initial (polynomialInput [m,q] [f])).fields=(initial (polynomialInput [q] [f])).fields := rfl
      simpa only [patched,if_neg lin,same] using h
    rw [remX]
    obtain ⟨modulus,gen,unit,acc,zero⟩ := setup_field_banks f hd2 q
    constructor
    · intro i hi; rw [fields]; exact modulus i (by omega)
    · intro i hi; rw [fields]; exact gen i hi
    · intro i hi; rw [fields]; exact unit i hi
    · intro i hi; rw [fields]; exact acc i hi
    · intro i hi; rw [fields]; exact zero i (by omega)
    · intro i hi; rw [fields]
      rw [show 7*f.natDegree+1+i = 5*f.natDegree+1+(2*f.natDegree+i) by omega]
      exact zero _ (by omega)

private theorem seed_high {F : Type*} [Field F] (f : F[X]) (m q i : ℕ)
    (hd : 0<f.natDegree) (hi : 9*f.natDegree+3≤ i) : patched f m q i=0 := by
  have raw : (initial (polynomialInput [m,q] [f])).fields i = f.coeff i :=
    (setup_input_headers q f).2.2.2 i
  have big : f.coeff i=0 := coeff_eq_zero_of_natDegree_lt (by omega)
  unfold patched
  split <;> simp only [setupFields,Function.update_of_ne (show i≠2 by omega),
    Function.update_of_ne (show i≠3*f.natDegree+1 by omega),
    Function.update_of_ne (show i≠2*f.natDegree+1 by omega),
    Function.update_of_ne (show i≠f.natDegree+2 by omega),raw,big]

private theorem linear_steps {F : Type*} [Field F] (P : Program) (s : State F)
    (pc : s.pc=18) (live : s.status=.running)
    (b0 : P[18]?=some (.branchNatEq 17 41 19 22)) (b1 : P[19]?=some (.fieldConst 21 0))
    (b2 : P[20]?=some (.fieldSub 21 21 40)) (b3 : P[21]?=some (.jump 22))
    (r17 : s.naturals 17=1) (r21 : s.naturals 21=2) (one : s.naturals 41=1) (zero : s.naturals 40=0) :
    step P (step P (step P (step P s))) =
      {s with
        pc := 22
        fields := Function.update (Function.update s.fields 2 0) 2 (-(s.fields 0))
        fieldOps := s.fieldOps+1
        fieldSpace := max (max s.fieldSpace 3) 3} := by
  simp [step,pc,live,b0,b1,b2,b3,r17,r21,one,zero,nextField,touch]

private theorem control_of_naturals {F : Type*} {s z : State F} {d m q : ℕ}
    (c : Control s d m q) (eq : z.naturals=s.naturals) : Control z d m q := by
  refine ⟨eq ▸ c.m700,eq ▸ c.zero,eq ▸ c.one,?_⟩
  constructor
  all_goals rw [eq]
  all_goals
    first
    | exact c.regs.exp
    | rfl
    | exact c.regs.width
    | exact c.regs.acc
    | exact c.regs.work
    | exact c.regs.scratch
    | exact c.regs.base
    | exact c.regs.one
    | exact c.regs.pick
    | exact c.regs.out

set_option maxHeartbeats 1000000 in
private theorem patch_run {F : Type*} [Field F] (P : Program) (f : F[X]) (m q : ℕ)
    (hd : 0<f.natDegree) (st : Covers P 0 seedSetup) (loc : Covers P 18 fixBase) :
    let d := f.natDegree
    let I := polynomialInput [m,q] [f]
    ∃ fuel, let z := run P I fuel
            z.pc=22 ∧ z.status=.running ∧ z.fieldOps=(if d=1 then 1 else 0) ∧
            z.fieldSpace ≤ 3*d+2 ∧ z.fields=patched f m q ∧ Control z d m q := by
  let d := f.natDegree
  let I := polynomialInput [m,q] [f]
  let s := run P I 18
  obtain ⟨pc,live,free,space,fields,ctrl⟩ := setup_run P f m q hd (fun j hj => by simpa using st j hj)
  change s.pc=18 at pc
  change s.status=.running at live
  change Control s d m q at ctrl
  change s.fieldOps=0 at free
  change s.fieldSpace≤3*d+2 at space
  change s.fields=setupFields (initial I).fields d at fields
  have one : s.naturals 41=1 := ctrl.one
  have r17 : s.naturals 17=d := ctrl.regs.width
  have r21 : s.naturals 21=d+1 := ctrl.regs.base
  have b0 : P[18]?=some (.branchNatEq 17 41 19 22) := loc 0 (by decide)
  have b1 : P[19]?=some (.fieldConst 21 0) := loc 1 (by decide)
  have b2 : P[20]?=some (.fieldSub 21 21 40) := loc 2 (by decide)
  have b3 : P[21]?=some (.jump 22) := loc 3 (by decide)
  by_cases lin : d=1
  · let vals := Function.update (Function.update s.fields 2 0) 2 (-(s.fields 0))
    let z : State F := {s with pc:=22,fields:=vals,fieldOps:=s.fieldOps+1,fieldSpace:=max (max s.fieldSpace 3) 3}
    have eq : run P I 22=z := by
      rw [show 22=18+1+1+1+1 from rfl,tick,tick,tick,tick]
      change step P (step P (step P (step P s)))=z
      exact linear_steps P s pc live b0 b1 b2 b3 (r17.trans lin)
        (r21.trans (by omega)) ctrl.one ctrl.zero
    refine ⟨22,?_⟩
    change (run P I 22).pc=_ ∧ _
    rw [eq]
    refine ⟨rfl,live,by change s.fieldOps+1=(if d=1 then 1 else 0); rw [free,if_pos lin],
      by change max (max s.fieldSpace 3) 3 ≤ 3*d+2; omega,?_,control_of_naturals ctrl rfl⟩
    change vals=_
    have low : s.fields 0=(initial I).fields 0 := by
      rw [fields]; simp [setupFields,lin]
    change vals=(if d=1 then Function.update (setupFields (initial I).fields d) 2 (-((initial I).fields 0))
      else setupFields (initial I).fields d)
    rw [if_pos lin,← fields]
    simp only [vals,low,Function.update_idem]
  · have eq : run P I 19={s with pc:=22} := by
      rw [show 19=18+1 from rfl,tick]
      change step P s=_
      simp [step,pc,live,b0,r17,one,lin]
    refine ⟨19,?_⟩
    change (run P I 19).pc=_ ∧ _
    rw [eq]
    refine ⟨rfl,live,?_,space,?_,control_of_naturals ctrl rfl⟩
    · change s.fieldOps=(if d=1 then 1 else 0)
      rw [if_neg lin]; exact free
    · change s.fields=(if d=1 then Function.update (setupFields (initial I).fields d) 2 (-((initial I).fields 0))
        else setupFields (initial I).fields d)
      rw [if_neg lin]; exact fields

/-- The exercise input stores m before q. All positive degrees use the
same program, including linear f where the reduced generator is constant. -/
theorem seed_frobenius_run {F : Type*} [Field F] (P : Program) (f : F[X]) (m q : ℕ)
    (hm : f.Monic) (hd : 0<f.natDegree) (hq : 0<q) (loc : Covers P 0 seedCode) :
    let d := f.natDegree
    let I := polynomialInput [m,q] [f]
    ∃ fuel, let z := run P I fuel
            z.pc=177 ∧ z.status=.running ∧ z.naturals 700=m ∧ PowerRegs z d q 0 ∧
            PowerBanks z d f ((X : F[X])%ₘf) ((X^q)%ₘf) ∧
            z.fieldOps=(if d=1 then 1 else 0)+q.size*(8*d*d) ∧ z.fieldSpace≤9*d+3 ∧
            ∀ i, 9*d+3≤ i → z.fields i=0 := by
  let I := polynomialInput [m,q] [f]
  let d := f.natDegree
  obtain ⟨init,rest⟩ := subsites (a:=seedSetup) loc
  obtain ⟨fix,rest⟩ := subsites (a:=fixBase) rest
  obtain ⟨mkMask,power⟩ := subsites (a:=highestMaskCode 22) rest
  obtain ⟨t,pc,live,fee,space,fields,ctrl⟩ := patch_run P f m q hd init fix
  let s := run P I t
  obtain ⟨pc2,mask,fr⟩ := highestMask_correct (code:=P) (input:=I) (entry:=22)
    (fun j hj=>mkMask j hj) q t hq pc live ctrl.regs.exp
  let t₂ := t+4+4*(q.size-1)+1
  let v := run P I t₂
  change maskFrame s v at fr
  have same (i : ℕ) (h₀ : i≠15) (h₁ : i≠40) (h₂ : i≠42) (h₃ : i≠43) :=
    fr.2.2.2.2 i h₀ h₁ h₂ h₃
  have pm : powerMask q.size=2^(q.size-1) := by
    cases h : q.size with
    | zero => have := Nat.size_pos.mpr hq; omega
    | succ n => simp [powerMask]
  have regs : PowerRegs v d q (powerMask q.size) := by
    constructor
    all_goals first
      | exact mask.trans pm.symm
      | (rw [same _ (by decide) (by decide) (by decide) (by decide)]; first
          | exact ctrl.regs.exp | exact ctrl.regs.width | exact ctrl.regs.acc | exact ctrl.regs.work
          | exact ctrl.regs.scratch | exact ctrl.regs.base | exact ctrl.regs.one | exact ctrl.regs.pick
          | exact ctrl.regs.out)
  have vals : v.fields=patched f m q := fr.2.1.trans fields
  have small : ((X : F[X]) %ₘ f).natDegree<d :=
    natDegree_modByMonic_lt _ hm (by intro h; rw [h] at hd; simp at hd)
  obtain ⟨finish,ok,r,b,paid,room,keep,high⟩ := modularPower_framed_correct P I t₂ 30 d q f (X%ₘf)
    (fun j hj => power j (by simpa only [modularPowerCode_length] using hj)) hd hm rfl small
    pc2 (fr.1.trans live) regs (patched_banks f m q hm hd v vals)
  have reduce : (((X : F[X]) %ₘ f)^q)%ₘ f = (X^q)%ₘ f := by
    apply (modByMonic_eq_of_dvd_sub hm)
    exact AdjoinRoot.mk_eq_mk.mp (by rw [map_pow,map_pow,AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub _ _)])
  refine ⟨_,finish,ok,(keep 700 (by decide)).trans ((same _ (by decide) (by decide) (by decide) (by decide)).trans ctrl.m700),
    r,reduce ▸ b,paid.trans (by rw [fr.2.2.1,fee]),room.trans (max_le ((fr.2.2.2.1 ▸ space).trans (by omega)) le_rfl),
    fun i hi => (high i hi).trans (by rw [vals]; exact seed_high _ _ _ _ hd hi)⟩

end ANTLocal.Ch20.FastFactor.Seed
