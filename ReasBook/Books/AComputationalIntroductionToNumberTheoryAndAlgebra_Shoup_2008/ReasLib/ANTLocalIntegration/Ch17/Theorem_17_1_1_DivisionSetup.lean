/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch17.Theorem_17_1_1_UnitAlgebra
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch17.Theorem_17_1_1_ScaleCopy
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.Theorem_20_1_1
import Mathlib.Tactic.IntervalCases

@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM
open ANTLocal.Ch20.FrobeniusMachine.IPTInput

namespace ANTLocal.Ch17.UnitDivisionMachine

/-- Invert the leading coefficient, copy the normalized divisor and dividend
into disjoint banks, and load the monic kernel's address registers. -/
def setupCode : Program :=
  [.natConst 20 0, .natConst 21 1, .natAdd 30 0 20, .natAdd 31 1 20,
   .natSub 32 31 21, .natSub 33 32 30, .natAdd 33 33 30,
   .natAdd 34 30 31, .natAdd 35 34 31, .natAdd 36 35 33,
   .natAdd 37 36 21, .natSub 38 34 21, .fieldInv 36 38,
   .natAdd 49 30 20, .natAdd 50 34 20, .natAdd 51 31 20, .natAdd 53 36 20] ++
  scaleCopyCode 17 ++
  [.natConst 49 0, .natAdd 50 35 20, .natAdd 51 30 20] ++ copyBankCode 28 ++
  [.natAdd 8 32 20, .natAdd 9 34 20, .natAdd 10 35 20, .natAdd 11 33 20,
   .natAdd 12 37 20]

def setupFuel (m n : ℕ) : ℕ := 31 + 6 * (m+n)

variable {R : Type*} [CommRing R]

attribute [local irreducible] run

/-- Dense payload size in the public division encoding. -/
theorem setup_input_length (g h : R[X]) :
    (polynomialInput [] [g,h]).fields.length = (g.natDegree+1)+(h.natDegree+1) := by
  simp [polynomialInput,polynomialCoefficients]
  omega

private theorem setup_input_left (g h : R[X]) (i : ℕ) (hi : i<g.natDegree+1) :
    (initial (polynomialInput [] [g,h])).fields i = g.coeff i := by
  change ((polynomialInput [] [g,h]).fields[i]?).getD 0 = _
  rw [show (polynomialInput [] [g,h]).fields =
      polynomialCoefficients g ++ polynomialCoefficients h by simp [polynomialInput]]
  rw [List.getElem?_append_left (by simpa [polynomialCoefficients] using hi)]
  simp only [polynomialCoefficients,List.getElem?_ofFn,dif_pos hi,Option.getD_some]

private theorem setup_input_right (g h : R[X]) (i : ℕ) (hi : i<h.natDegree+1) :
    (initial (polynomialInput [] [g,h])).fields ((g.natDegree+1)+i) = h.coeff i := by
  change ((polynomialInput [] [g,h]).fields[(g.natDegree+1)+i]?).getD 0 = _
  rw [show (polynomialInput [] [g,h]).fields =
      polynomialCoefficients g ++ polynomialCoefficients h by simp [polynomialInput]]
  rw [List.getElem?_append_right (by simp [polynomialCoefficients])]
  have clear : (g.natDegree+1)+i-(polynomialCoefficients g).length = i := by
    simp [polynomialCoefficients]
  rw [clear]
  simp only [polynomialCoefficients,List.getElem?_ofFn,dif_pos hi,Option.getD_some]

private theorem setup_input_zero (g h : R[X]) (i : ℕ)
    (hi : (g.natDegree+1)+(h.natDegree+1) ≤ i) :
    (initial (polynomialInput [] [g,h])).fields i = 0 := by
  change ((polynomialInput [] [g,h]).fields[i]?).getD 0 = _
  rw [List.getElem?_eq_none ((setup_input_length g h).trans_le hi)]
  rfl

private structure HighRegisters (s : State R) (m n e w B U c S : ℕ) : Prop where
  r20 : s.naturals 20 = 0
  r21 : s.naturals 21 = 1
  r30 : s.naturals 30 = m
  r31 : s.naturals 31 = n
  r32 : s.naturals 32 = e
  r33 : s.naturals 33 = w
  r34 : s.naturals 34 = B
  r35 : s.naturals 35 = U
  r36 : s.naturals 36 = c
  r37 : s.naturals 37 = S

omit [CommRing R] in
private theorem HighRegisters.frame {s z : State R} {m n e w B U c S : ℕ}
    (reg : HighRegisters s m n e w B U c S) (h : copyNaturalFrame s z) :
    HighRegisters z m n e w B U c S := by
  obtain ⟨r20,r21,r30,r31,r32,r33,r34,r35,r36,r37⟩ := reg
  constructor
  all_goals first
    | exact (h _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans r20
    | exact (h _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans r21
    | exact (h _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans r30
    | exact (h _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans r31
    | exact (h _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans r32
    | exact (h _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans r33
    | exact (h _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans r34
    | exact (h _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans r35
    | exact (h _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans r36
    | exact (h _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans r37

private theorem setup_prefix (code : Program)
    (fetch : ∀ j < 41, code[j]? = setupCode[j]?) (g h : R[X]) :
    let m := g.natDegree+1
    let n := h.natDegree+1
    let e := h.natDegree
    let w := max m e
    let B := m+n
    let U := B+n
    let c := U+w
    let S := c+1
    let input := polynomialInput [] [g,h]
    let s := run code input 12
    s.pc=12 ∧ s.status=.running ∧ HighRegisters s m n e w B U c S ∧
      s.naturals 38=B-1 ∧ s.fields=(initial input).fields ∧
      s.fieldOps=0 ∧ s.fieldSpace=B := by
  dsimp only
  have f0 : code[0]?=some (.natConst 20 0) := fetch 0 (by decide)
  have f1 : code[1]?=some (.natConst 21 1) := fetch 1 (by decide)
  have f2 : code[2]?=some (.natAdd 30 0 20) := fetch 2 (by decide)
  have f3 : code[3]?=some (.natAdd 31 1 20) := fetch 3 (by decide)
  have f4 : code[4]?=some (.natSub 32 31 21) := fetch 4 (by decide)
  have f5 : code[5]?=some (.natSub 33 32 30) := fetch 5 (by decide)
  have f6 : code[6]?=some (.natAdd 33 33 30) := fetch 6 (by decide)
  have f7 : code[7]?=some (.natAdd 34 30 31) := fetch 7 (by decide)
  have f8 : code[8]?=some (.natAdd 35 34 31) := fetch 8 (by decide)
  have f9 : code[9]?=some (.natAdd 36 35 33) := fetch 9 (by decide)
  have f10 : code[10]?=some (.natAdd 37 36 21) := fetch 10 (by decide)
  have f11 : code[11]?=some (.natSub 38 34 21) := fetch 11 (by decide)
  have lens : (polynomialInput [] [g,h]).naturals = [g.natDegree+1,h.natDegree+1] := rfl
  have room := setup_input_length g h
  have w : h.natDegree - (g.natDegree+1) + (g.natDegree+1) =
      max (g.natDegree+1) h.natDegree := by omega
  simp only [run]
  simp [step,nextNat,initial,lens,room,f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,w]
  constructor <;> simp


private theorem setup_inverse {code : Program} {input : Input R}
    (fetch : ∀ j < 41, code[j]? = setupCode[j]?) (time m n e w B U c S : ℕ)
    (h : R[X]) (u : IsUnit h.leadingCoeff)
    (pc : (run code input time).pc=12) (live : (run code input time).status=.running)
    (regs : HighRegisters (run code input time) m n e w B U c S)
    (lead : (run code input time).naturals 38=B-1)
    (value : (run code input time).fields (B-1)=h.leadingCoeff) (hb : B≤c+1)
    (space : (run code input time).fieldSpace=B) :
    let s := run code input time
    let z := run code input (time+1)
    z.pc=13 ∧ z.status=.running ∧ HighRegisters z m n e w B U c S ∧
      z.fields=Function.update s.fields c ((u.unit⁻¹ : Rˣ) : R) ∧
      z.fieldOps=s.fieldOps+1 ∧ z.fieldSpace≤c+1 := by
  let s := run code input time
  have f12 : code[12]?=some (.fieldInv 36 38) := fetch 12 (by decide)
  have hu : IsUnit (s.fields (s.naturals 38)) := by simpa only [s,lead,value] using u
  have eqU : hu.unit = u.unit := Units.ext (by rw [hu.unit_spec,u.unit_spec,show
    s.fields (s.naturals 38)=h.leadingCoeff by rw [show s.naturals 38=B-1 from lead]; exact value])
  have inv : run code input (time+1) =
      nextField s c ((u.unit⁻¹ : Rˣ) : R) [B-1] 1 := by
    rw [run]
    change step code s = _
    simp only [step,show s.status=.running from live,show s.pc=12 from pc,f12]
    rw [dif_pos hu,eqU,show s.naturals 38=B-1 from lead,show s.naturals 36=c from regs.r36]
    simp
  dsimp only
  rw [inv]
  have room : B-1+1≤c+1 := by omega
  simp [nextField,touch,show s.pc=12 from pc,show s.status=.running from live,
    show s.fieldSpace=B from space,hb,room]
  exact ⟨⟨regs.r20,regs.r21,regs.r30,regs.r31,regs.r32,regs.r33,regs.r34,
      regs.r35,regs.r36,regs.r37⟩,rfl,rfl⟩

private theorem setup_load_scale {code : Program} {input : Input R}
    (fetch : ∀ j < 41, code[j]? = setupCode[j]?) (time m n e w B U c S : ℕ)
    (pc : (run code input time).pc=13) (live : (run code input time).status=.running)
    (regs : HighRegisters (run code input time) m n e w B U c S) :
    let s := run code input time
    let z := run code input (time+4)
    z.pc=17 ∧ z.status=.running ∧ HighRegisters z m n e w B U c S ∧
      z.naturals 49=m ∧ z.naturals 50=B ∧ z.naturals 51=n ∧ z.naturals 53=c ∧
      z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace := by
  have f13 : code[13]?=some (.natAdd 49 30 20) := fetch 13 (by decide)
  have f14 : code[14]?=some (.natAdd 50 34 20) := fetch 14 (by decide)
  have f15 : code[15]?=some (.natAdd 51 31 20) := fetch 15 (by decide)
  have f16 : code[16]?=some (.natAdd 53 36 20) := fetch 16 (by decide)
  dsimp only
  simp only [run]
  simp [step,nextNat,pc,live,f13,f14,f15,f16,regs.r20,regs.r30,regs.r31,regs.r34,regs.r36]
  constructor <;> simp [regs.r20,regs.r21,regs.r30,regs.r31,regs.r32,regs.r33,
    regs.r34,regs.r35,regs.r36,regs.r37]

private theorem setup_pre_scale (code : Program)
    (fetch : ∀ j < 41, code[j]? = setupCode[j]?) (g h : R[X])
    (u : IsUnit h.leadingCoeff) :
    let m := g.natDegree+1
    let n := h.natDegree+1
    let e := h.natDegree
    let w := max m e
    let B := m+n
    let U := B+n
    let c := U+w
    let S := c+1
    let input := polynomialInput [] [g,h]
    let s := run code input 17
    s.pc=17 ∧ s.status=.running ∧ HighRegisters s m n e w B U c S ∧
      s.naturals 49=m ∧ s.naturals 50=B ∧ s.naturals 51=n ∧ s.naturals 53=c ∧
      s.fields = Function.update (initial input).fields c ((u.unit⁻¹ : Rˣ) : R) ∧
      s.fieldOps=1 ∧ s.fieldSpace≤c+1 := by
  let m := g.natDegree+1
  let n := h.natDegree+1
  let e := h.natDegree
  let w := max m e
  let B := m+n
  let U := B+n
  let c := U+w
  let S := c+1
  let input := polynomialInput [] [g,h]
  obtain ⟨pc,live,regs,lead,fields,ops,space⟩ := setup_prefix code fetch g h
  change (run code input 12).fields = (initial input).fields at fields
  have addr : B-1 = m+e := by dsimp [B,n,e]
  have hlead : (run code input 12).fields (B-1) = h.leadingCoeff := by
    rw [fields,addr]
    exact setup_input_right g h e (Nat.lt_succ_self _)
  have hb : B≤c+1 := by dsimp [c,U]; omega
  obtain ⟨pc',live',regs',mem',ops',space'⟩ :=
    setup_inverse fetch 12 m n e w B U c S h u pc live regs lead hlead hb space
  obtain ⟨pc'',live'',regs'',src,dst,len,factor,mem'',ops'',space''⟩ :=
    setup_load_scale fetch 13 m n e w B U c S pc' live' regs'
  change (run code input 17).pc=17 ∧ _
  refine ⟨pc'',live'',regs'',src,dst,len,factor,?_,?_,space''.trans_le space'⟩
  · change (run code input 17).fields = _
    rw [mem'',mem',fields]
  · change (run code input 17).fieldOps = _
    rw [ops'',ops',ops]

private theorem setup_to_copy {code : Program} {input : Input R}
    (fetch : ∀ j < 41, code[j]? = setupCode[j]?) (time m n e w B U c S : ℕ)
    (pc : (run code input time).pc=25) (live : (run code input time).status=.running)
    (regs : HighRegisters (run code input time) m n e w B U c S) :
    let s := run code input time
    let z := run code input (time+3)
    z.pc=28 ∧ z.status=.running ∧ HighRegisters z m n e w B U c S ∧
      z.naturals 49=0 ∧ z.naturals 50=U ∧ z.naturals 51=m ∧
      z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace := by
  have f25 : code[25]?=some (.natConst 49 0) := fetch 25 (by decide)
  have f26 : code[26]?=some (.natAdd 50 35 20) := fetch 26 (by decide)
  have f27 : code[27]?=some (.natAdd 51 30 20) := fetch 27 (by decide)
  dsimp only
  simp only [run]
  simp [step,nextNat,pc,live,f25,f26,f27,regs.r20,regs.r30,regs.r35]
  constructor <;> simp [regs.r20,regs.r21,regs.r30,regs.r31,regs.r32,regs.r33,
    regs.r34,regs.r35,regs.r36,regs.r37]

private theorem setup_from_copy {code : Program} {input : Input R}
    (fetch : ∀ j < 41, code[j]? = setupCode[j]?) (time m n e w B U c S : ℕ)
    (pc : (run code input time).pc=36) (live : (run code input time).status=.running)
    (regs : HighRegisters (run code input time) m n e w B U c S) :
    let s := run code input time
    let z := run code input (time+5)
    z.pc=41 ∧ z.status=.running ∧ HighRegisters z m n e w B U c S ∧
      z.naturals 8=e ∧ z.naturals 9=B ∧ z.naturals 10=U ∧ z.naturals 11=w ∧
      z.naturals 12=S ∧ z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace := by
  have f36 : code[36]?=some (.natAdd 8 32 20) := fetch 36 (by decide)
  have f37 : code[37]?=some (.natAdd 9 34 20) := fetch 37 (by decide)
  have f38 : code[38]?=some (.natAdd 10 35 20) := fetch 38 (by decide)
  have f39 : code[39]?=some (.natAdd 11 33 20) := fetch 39 (by decide)
  have f40 : code[40]?=some (.natAdd 12 37 20) := fetch 40 (by decide)
  dsimp only
  simp only [run]
  simp [step,nextNat,pc,live,f36,f37,f38,f39,f40,regs.r20,regs.r32,regs.r33,
    regs.r34,regs.r35,regs.r37]
  constructor <;> simp [regs.r20,regs.r21,regs.r30,regs.r31,regs.r32,regs.r33,
    regs.r34,regs.r35,regs.r36,regs.r37]

/-- The input banks owned by the long division routine. -/
structure SetupResult (s : State R) (g h : R[X]) (u : IsUnit h.leadingCoeff) : Prop where
  pc : s.pc = 41
  live : s.status = .running
  fieldOps : s.fieldOps = 1+(h.natDegree+1)
  spaceUpper : s.fieldSpace ≤
    ((g.natDegree+1)+(h.natDegree+1))+(h.natDegree+1)+max (g.natDegree+1) h.natDegree+2
  reg8 : s.naturals 8 = h.natDegree
  reg9 : s.naturals 9 = (g.natDegree+1)+(h.natDegree+1)
  reg10 : s.naturals 10 = ((g.natDegree+1)+(h.natDegree+1))+(h.natDegree+1)
  reg11 : s.naturals 11 = max (g.natDegree+1) h.natDegree
  reg12 : s.naturals 12 =
    ((g.natDegree+1)+(h.natDegree+1))+(h.natDegree+1)+max (g.natDegree+1) h.natDegree+1
  reg20 : s.naturals 20 = 0
  reg21 : s.naturals 21 = 1
  reg30 : s.naturals 30 = g.natDegree+1
  reg31 : s.naturals 31 = h.natDegree+1
  reg32 : s.naturals 32 = h.natDegree
  reg33 : s.naturals 33 = max (g.natDegree+1) h.natDegree
  reg34 : s.naturals 34 = (g.natDegree+1)+(h.natDegree+1)
  reg35 : s.naturals 35 = ((g.natDegree+1)+(h.natDegree+1))+(h.natDegree+1)
  reg36 : s.naturals 36 =
    ((g.natDegree+1)+(h.natDegree+1))+(h.natDegree+1)+max (g.natDegree+1) h.natDegree
  reg37 : s.naturals 37 =
    ((g.natDegree+1)+(h.natDegree+1))+(h.natDegree+1)+max (g.natDegree+1) h.natDegree+1
  dividend : ∀ i<max (g.natDegree+1) h.natDegree,
    s.fields (((g.natDegree+1)+(h.natDegree+1))+(h.natDegree+1)+i) = g.coeff i
  divisor : ∀ i<h.natDegree+1,
    s.fields ((g.natDegree+1)+(h.natDegree+1)+i) = (normalize h u).coeff i
  inverse : s.fields (((g.natDegree+1)+(h.natDegree+1))+(h.natDegree+1)+
    max (g.natDegree+1) h.natDegree) = ((u.unit⁻¹ : Rˣ) : R)


set_option maxHeartbeats 1400000 in
/-- The single input-independent tape places both coefficient banks and the
inverse in the registers and cells expected by the monic division kernel. -/
theorem setup_correct (g h : R[X]) (u : IsUnit h.leadingCoeff) (code : Program)
    (fetch : ∀ j < 41, code[j]? = setupCode[j]?) :
    SetupResult (run code (polynomialInput [] [g,h])
      (setupFuel (g.natDegree+1) (h.natDegree+1))) g h u := by
  let m := g.natDegree+1
  let n := h.natDegree+1
  let e := h.natDegree
  let w := max m e
  let B := m+n
  let U := B+n
  let c := U+w
  let S := c+1
  let input := polynomialInput [] [g,h]
  let ts := 17+2+6*n+1
  let tc := ts+3+2+6*m+1
  let pre := run code input 17
  let scaled := run code input ts
  let pending := run code input (ts+3)
  let copied := run code input tc
  let done := run code input (tc+5)
  have hw : m≤w := le_max_left _ _
  have hb : B≤U := by dsimp [U]; omega
  have hu : U≤c := by dsimp [c]; omega
  have hm : m≤B := by dsimp [B]; omega
  have scaleFetch : ∀ j < 8, code[17+j]? = (scaleCopyCode 17)[j]? := by
    intro j hj
    have f := fetch (17+j) (by omega)
    interval_cases j <;> exact f
  have copyFetch : ∀ j < 8, code[28+j]? = (copyBankCode 28)[j]? := by
    intro j hj
    have f := fetch (28+j) (by omega)
    interval_cases j <;> exact f
  obtain ⟨pc0,live0,reg0,read0,write0,len0,factor0,mem0,ops0,space0⟩ :=
    setup_pre_scale code fetch g h u
  change HighRegisters pre m n e w B U c S at reg0
  change pre.fields=Function.update (initial input).fields c ((u.unit⁻¹ : Rˣ) : R) at mem0
  change pre.fieldOps=1 at ops0
  change pre.fieldSpace≤c+1 at space0
  obtain ⟨pc1,live1,ops1,space1,nat1,bank1,factor1,_,frame1⟩ :=
    scaleCopy_correct (input:=input) scaleFetch 17 m B c n (Or.inl le_rfl) (Or.inr hu)
      pc0 live0 read0 write0 len0 factor0
  have reg1 : HighRegisters scaled m n e w B U c S := reg0.frame nat1
  obtain ⟨pc2,live2,reg2,read2,write2,len2,mem2,ops2,space2⟩ :=
    setup_to_copy fetch ts m n e w B U c S pc1 live1 reg1
  obtain ⟨pc3,live3,ops3,space3,nat3,bank3,frame3⟩ :=
    copyBank_correct (input:=input) copyFetch (ts+3) 0 U m (Or.inl (by omega))
      pc2 live2 read2 write2 len2
  have reg3 : HighRegisters copied m n e w B U c S := reg2.frame nat3
  obtain ⟨pc4,live4,reg4,reg8,reg9,reg10,reg11,reg12,mem4,ops4,space4⟩ :=
    setup_from_copy fetch tc m n e w B U c S pc3 live3 reg3
  change scaled.fieldOps=pre.fieldOps+n at ops1
  change scaled.fieldSpace≤max pre.fieldSpace (max (m+n) (max (B+n) (c+1))) at space1
  change ∀ i<n, scaled.fields (B+i)=pre.fields (m+i)*pre.fields c at bank1
  change scaled.fields c=pre.fields c at factor1
  change (∀ i : ℕ, (i < B ∨ B + n ≤ i) → scaled.fields i = pre.fields i) at frame1
  change pending.fields=scaled.fields at mem2
  change pending.fieldOps=scaled.fieldOps at ops2
  change pending.fieldSpace=scaled.fieldSpace at space2
  change copied.fieldOps=pending.fieldOps at ops3
  change copied.fieldSpace≤max pending.fieldSpace (max (0+m) (U+m)) at space3
  change ∀ i<m, copied.fields (U+i)=pending.fields (0+i) at bank3
  change (∀ i : ℕ, (i < U ∨ U + m ≤ i) → copied.fields i = pending.fields i) at frame3
  change done.fieldOps=copied.fieldOps at ops4
  change done.fieldSpace=copied.fieldSpace at space4
  change done.fields=copied.fields at mem4
  have time : setupFuel m n=tc+5 := by dsimp [setupFuel,tc,ts]; omega
  change SetupResult (run code input (setupFuel m n)) g h u
  rw [time]
  change SetupResult done g h u
  refine ⟨pc4,live4,?_,?_,reg8,reg9,reg10,reg11,reg12,
    reg4.r20,reg4.r21,reg4.r30,reg4.r31,reg4.r32,reg4.r33,reg4.r34,reg4.r35,
    reg4.r36,reg4.r37,?_,?_,?_⟩
  · rw [ops4,ops3,ops2,ops1,ops0]
  · change done.fieldSpace ≤ S+1
    rw [space4]
    have aux1 : scaled.fieldSpace≤c+1 := space1.trans (by dsimp [U,B] at *; omega)
    have aux2 : copied.fieldSpace≤c+1 := space3.trans (by
      rw [space2]; dsimp [c] at *; omega)
    dsimp [S]
    omega
  · change ∀ i < w, done.fields (U+i) = g.coeff i
    intro i hi
    by_cases fit : i<m
    · rw [mem4,bank3 i fit,zero_add,mem2,frame1 i (Or.inl (by omega)),mem0,
        Function.update_of_ne (by omega)]
      exact setup_input_left g h i fit
    · have addr : U+i≠c := by dsimp [c]; omega
      rw [mem4,frame3 _ (Or.inr (by omega)),mem2,frame1 _ (Or.inr (by dsimp [U]; omega)),
        mem0,Function.update_of_ne addr,setup_input_zero g h _ (by omega)]
      exact (coeff_eq_zero_of_natDegree_lt (p := g) (by dsimp [m] at fit; omega)).symm
  · change ∀ i < n, done.fields (B+i) = (normalize h u).coeff i
    intro i hi
    have dst : B+i<U := by dsimp [U]; omega
    have src : m+i≠c := by dsimp [B,U,c]; omega
    rw [mem4,frame3 _ (Or.inl dst),mem2,bank1 i hi,mem0,Function.update_self,
      Function.update_of_ne src,setup_input_right g h i hi,normalize,coeff_C_mul,mul_comm]
  · change done.fields c = _
    rw [mem4,frame3 _ (Or.inr (by dsimp [c]; omega)),mem2,factor1,mem0,Function.update_self]

end ANTLocal.Ch17.UnitDivisionMachine
