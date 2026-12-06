/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding
public import Mathlib.Algebra.Polynomial.FieldDivision
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Definition_16_8_2
@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM

namespace ANTLocal.Ch17

/-- The output computed by the extended Euclidean algorithm and reduction modulo `f`.
The gcd degree distinguishes coprime inputs, and `rationalMod 1 h f` scales the Bézout
coefficient by the inverse leading coefficient of that gcd before taking the remainder. -/
noncomputable def modularInverseOutput {F : Type*} [Field F] (f h : F[X]) : Output F := by
  classical
  exact if (EuclideanDomain.gcd h f).natDegree = 0 then
    ⟨[1], polynomialCoefficients (ANTLocal.Ch16.rationalMod 1 h f)⟩
  else
    ⟨[0], []⟩

private theorem decode_dense_coefficients {R : Type*} [Semiring R] (p : R[X]) :
    polynomialOfList (polynomialCoefficients p) = p := by
  classical
  ext i
  have hlen : (polynomialCoefficients p).length = p.natDegree + 1 := by
    simp [polynomialCoefficients]
  rw [polynomialOfList, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq', Finset.mem_range, hlen]
  split_ifs with hi
  · rw [List.getElem?_eq_getElem (by rwa [hlen])]
    simp only [polynomialCoefficients, List.getElem_ofFn]
    rfl
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- The two branches give the encoded failure or the reduced inverse for every nonzero modulus.
The algebraic specification also holds when the input representative has not yet been reduced. -/
theorem modularInverseOutput_spec {F : Type*} [Field F] (f h : F[X]) (hf : f ≠ 0) :
    let out := modularInverseOutput f h
    (¬ IsCoprime h f ∧ out.naturals = [0] ∧ out.fields = []) ∨
      (IsCoprime h f ∧ out.naturals = [1] ∧
        (polynomialOfList out.fields).degree < f.degree ∧
        f ∣ h * polynomialOfList out.fields - 1) := by
  classical
  let d := EuclideanDomain.gcd h f
  have hd0 : d ≠ 0 := by
    intro he
    have hh := EuclideanDomain.gcd_dvd_right h f
    change d ∣ f at hh
    rw [he, zero_dvd_iff] at hh
    exact hf hh
  have hC (hd : d.natDegree = 0) : d = C d.leadingCoeff := by
    simpa only [Polynomial.leadingCoeff, hd] using eq_C_of_natDegree_eq_zero hd
  have hco : IsCoprime h f ↔ d.natDegree = 0 := by
    constructor
    · intro hp
      exact natDegree_eq_zero_of_isUnit (EuclideanDomain.gcd_isUnit_iff.mpr hp)
    · intro hd
      apply EuclideanDomain.gcd_isUnit_iff.mp
      change IsUnit d
      rw [hC hd]
      exact isUnit_C.mpr ((leadingCoeff_ne_zero.mpr hd0).isUnit)
  unfold modularInverseOutput
  change (¬ IsCoprime h f ∧ (if d.natDegree = 0 then _ else _ : Output F).naturals = [0] ∧
       (if d.natDegree = 0 then _ else _ : Output F).fields = []) ∨ _
  split_ifs with hd
  · right
    refine ⟨hco.mpr hd, rfl, ?_, ?_⟩ <;> rw [decode_dense_coefficients]
    · unfold ANTLocal.Ch16.rationalMod
      exact degree_mod_lt _ hf
    · let a := EuclideanDomain.gcdA h f * C d.leadingCoeff⁻¹
      let b := EuclideanDomain.gcdB h f * C d.leadingCoeff⁻¹
      have hlc := leadingCoeff_ne_zero.mpr hd0
      have hnorm : d * C d.leadingCoeff⁻¹ = 1 := by
        calc
          _ = C d.leadingCoeff * C d.leadingCoeff⁻¹ :=
            congrArg (fun p : F[X] ↦ p * C d.leadingCoeff⁻¹) (hC hd)
          _ = 1 := by rw [← C_mul, mul_inv_cancel₀ hlc, C_1]
      have hab : h * a + f * b = 1 := by
        calc
          _ = (h * EuclideanDomain.gcdA h f + f * EuclideanDomain.gcdB h f) *
              C d.leadingCoeff⁻¹ := by
                dsimp [a, b]
                ring
          _ = d * C d.leadingCoeff⁻¹ := by rw [← EuclideanDomain.gcd_eq_gcd_ab]
          _ = 1 := hnorm
      have hrem : a % f + f * (a / f) = a := EuclideanDomain.mod_add_div a f
      have hvalue : ANTLocal.Ch16.rationalMod 1 h f = a % f := by
        unfold ANTLocal.Ch16.rationalMod
        simp only [one_mul]
        rfl
      rw [hvalue]
      refine ⟨-b - h * (a / f), ?_⟩
      linear_combination hab + h * hrem
  · exact Or.inl ⟨fun hp ↦ hd (hco.mp hp), rfl, rfl⟩

/-- A nonzero constant modulus forces the reduced input to be zero, and the successful
branch encodes the unique reduced representative as the one-element coefficient list `[0]`. -/
theorem modularInverseOutput_constant {F : Type*} [Field F] (f h : F[X])
    (hf : f ≠ 0) (hc : f.natDegree = 0) (hh : h.degree < f.degree) :
    h = 0 ∧ modularInverseOutput f h = ⟨[1], [0]⟩ := by
  classical
  have hfdeg : f.degree = 0 := by rw [degree_eq_natDegree hf, hc, Nat.cast_zero]
  have hh0 : h = 0 := by
    rw [hfdeg] at hh
    ext i
    rw [coeff_zero]
    exact (degree_lt_iff_coeff_zero h 0).mp hh i (Nat.zero_le i)
  refine ⟨hh0, ?_⟩
  subst h
  simp [modularInverseOutput, hc, ANTLocal.Ch16.rationalMod,
    EuclideanDomain.gcdA_zero_left, EuclideanDomain.gcd_zero_left,
    polynomialCoefficients, List.ofFn_succ]


/-- Constant-polynomial branch of extended Euclid. Register 0 initially points past
the modulus to the sole coefficient of `h`. A constant modulus has zero remainder
for every polynomial, including its inverse representative. -/
def constantInverseProgram : Program :=
  [.natConst 3 1, .branchNatEq 0 3 6 2, .branchFieldZero 0 10 3,
   .natConst 1 0, .fieldInv 1 0, .jump 8, .natConst 1 0, .fieldConst 1 0,
   .natConst 2 1, .jump 12, .natConst 2 0, .natConst 3 0, .natConst 0 1,
   .natAdd 1 3 4, .halt]

private theorem constantInverse_layout {F : Type*} [Field F] (f : F[X]) (a : F) :
    let input := polynomialInput [] [f, C a]
    (initial input).naturals 0 = f.natDegree + 1 ∧ (initial input).naturals 4 = 0 ∧
    (initial input).fields (f.natDegree+1) = a ∧ input.fields.length = f.natDegree+2 := by
  have hc : polynomialCoefficients (C a) = [a] := by
    simp [polynomialCoefficients, List.ofFn_succ]
  have hl : (polynomialCoefficients f).length = f.natDegree+1 := by simp [polynomialCoefficients]
  simp only [polynomialInput, List.map_cons, List.map_nil, List.nil_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, initial, hc, List.getElem?_cons_zero, Option.getD_some,
    List.length_append, List.length_singleton, hl]
  have he : (polynomialCoefficients f).length ≤ f.natDegree + 1 := hl.le
  simp [List.getElem?_append_right he,hl]

private theorem inverse_steps_run {F : Type*} [Field F] (input : Input F) (fuel : ℕ) :
    run constantInverseProgram input fuel = (step constantInverseProgram)^[fuel] (initial input) := by
  induction fuel with
  | zero => rfl
  | succ n ih => rw [run, ih, Function.iterate_succ_apply']

private theorem constantInverse_finish {F : Type*} [Field F] (s : State F)
    (hpc : s.pc = 12) (hs : s.status = .running) (h4 : s.naturals 4 = 0) :
    let z := (step constantInverseProgram)^[3] s
    z.status = .done ∧ z.naturals 0 = 1 ∧ z.naturals 1 = s.naturals 3 ∧
    z.naturals 2 = s.naturals 2 ∧ z.fields = s.fields ∧ z.fieldOps = s.fieldOps ∧
    z.fieldSpace = max s.fieldSpace (s.naturals 3) := by
  classical
  simp [Function.iterate_succ_apply, step, constantInverseProgram, nextNat, hpc, hs, h4]

set_option maxHeartbeats 1100000 in
/-- The real program for a constant input polynomial returns its failure or inverse
encoding in at most two charged field operations, with no additional field cells. -/
theorem constantInverseProgram_computes {F : Type*} [Field F] [DecidableEq F] (f : F[X]) (a : F) :
    let out : Output F := if f.natDegree = 0 then ⟨[1], [0]⟩ else
      if a = 0 then ⟨[0], []⟩ else ⟨[1], [a⁻¹]⟩
    ComputesWithWorkspace constantInverseProgram (polynomialInput [] [f,C a]) out 2 0 := by
  classical
  let input := polynomialInput [] [f,C a]
  let s := initial input
  obtain ⟨h0,h4,hcell,hlen⟩ := constantInverse_layout f a
  change s.naturals 0 = _ at h0
  change s.naturals 4 = _ at h4
  change s.fields _ = _ at hcell
  change input.fields.length = _ at hlen
  have hp : s.pc = 0 := rfl
  have hs : s.status = .running := rfl
  have hfield : s.fieldSpace = f.natDegree+2 := hlen
  have hcharge : s.fieldOps = 0 := rfl
  let T (n : ℕ) := (step constantInverseProgram)^[n] s
  let O : Output F := if f.natDegree = 0 then ⟨[1], [0]⟩ else
      if a = 0 then ⟨[0], []⟩ else ⟨[1], [a⁻¹]⟩
  change ComputesWithWorkspace constantInverseProgram input O 2 0
  have done (k : ℕ) (x : State F) (hk : T k = x) (pc : x.pc = 12)
      (st : x.status = .running) (r4 : x.naturals 4 = 0)
      (sz : max x.fieldSpace (x.naturals 3) ≤ input.fields.length) (ops : x.fieldOps ≤ 2)
      (val : (⟨[x.naturals 2], List.ofFn (fun i : Fin (x.naturals 3) => x.fields i)⟩ : Output F) = O) :
      ComputesWithWorkspace constantInverseProgram input O 2 0 := by
    have hrun : run constantInverseProgram input (k+3) = (step constantInverseProgram)^[3] x := by
      rw [inverse_steps_run, Nat.add_comm, Function.iterate_add_apply]
      exact congrArg _ hk
    let z := (step constantInverseProgram)^[3] x
    obtain ⟨hhalt,z0,z1,z2,zf,zo,zs⟩ := constantInverse_finish x pc st r4
    refine ⟨k+3, x.fieldOps, max x.fieldSpace (x.naturals 3), ?_, ops, by simpa using sz⟩
    change (run _ _ _).status = _ ∧ _
    rw [hrun]
    refine ⟨hhalt, ?_, zo, zs⟩
    change z.naturals 0 = _ at z0
    change z.naturals 1 = _ at z1
    change z.naturals 2 = _ at z2
    change z.fields = _ at zf
    change readOutput z = O
    unfold readOutput
    rw [z0,z1,zf]
    simpa [List.ofFn_succ,z2] using val
  by_cases hf : f.natDegree = 0
  · let x := T 6
    have hinfo : x.pc=12 ∧ x.status=.running ∧ x.naturals 4=0 ∧
        x.naturals 3=1 ∧ x.naturals 2=1 ∧ x.fields 0=0 ∧
        x.fieldSpace = f.natDegree+2 ∧ x.fieldOps=0 := by
      simp [x, T, Function.iterate_succ_apply,step,constantInverseProgram,nextNat,nextField,
        touch,hp,hs,h0,h4,hfield,hcharge,hf]
    obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8⟩ := hinfo
    exact done 6 x rfl a1 a2 a3 (by simp [a7,a4,hlen]) (by simp [a8])
      (by simp [O,hf,a4,a5,a6,List.ofFn_succ])
  · have hnot : f.natDegree+1 ≠ 1 := by omega
    by_cases ha : a = 0
    · let x := T 5
      have hinfo : x.pc=12 ∧ x.status=.running ∧ x.naturals 4=0 ∧
          x.naturals 3=0 ∧ x.naturals 2=0 ∧ x.fieldSpace = f.natDegree+2 ∧ x.fieldOps=1 := by
        simp [x,T,Function.iterate_succ_apply,step,constantInverseProgram,nextNat,touch,
          hp,hs,h0,h4,hfield,hcharge,hnot,hf,hcell,ha]
      obtain ⟨a1,a2,a3,a4,a5,a7,a8⟩ := hinfo
      exact done 5 x rfl a1 a2 a3 (by simp [a7,a4,hlen]) (by simp [a8])
        (by simp [O,hf,ha,a4,a5])
    · obtain ⟨x,hx8⟩ : ∃ x, T 8 = x := ⟨_,rfl⟩
      have hunit : IsUnit a := isUnit_iff_ne_zero.mpr ha
      let t := T 4
      have ht : t.pc = 4 ∧ t.status = .running ∧ t.naturals 0 = f.natDegree+1 ∧
          t.naturals 1 = 0 ∧ t.naturals 3 = 1 ∧ t.naturals 4 = 0 ∧
          t.fields (f.natDegree+1)=a ∧ t.fieldSpace=f.natDegree+2 ∧ t.fieldOps=1 := by
        simp [t,T,Function.iterate_succ_apply,step,constantInverseProgram,nextNat,touch,
          hp,hs,h0,h4,hfield,hcharge,hnot,hf,hcell,ha]
      obtain ⟨tp,ts,t0,t1,t3,t4,tv,tw,tc⟩ := ht
      have hx : x = (step constantInverseProgram)^[4] t := hx8.symm.trans (Function.iterate_add_apply _ 4 4 _)
      have hinfo : x.pc=12 ∧ x.status=.running ∧ x.naturals 4=0 ∧
          x.naturals 3=1 ∧ x.naturals 2=1 ∧ x.fields 0=a⁻¹ ∧
          x.fieldSpace = f.natDegree+2 ∧ x.fieldOps=2 := by
        rw [hx]
        simp [Function.iterate_succ_apply,step,constantInverseProgram,nextNat,nextField,touch,
          tp,ts,t0,t1,t3,t4,tv,tw,tc,hunit,ha]
      obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8⟩ := hinfo
      exact done 8 x hx8 a1 a2 a3 (by simp [a7,a4,hlen]) (by simp [a8])
        (by simp [O,hf,ha,a4,a5,a6,List.ofFn_succ])

/-- On constant representatives, the machine meets both output alternatives of
the source modular-inverse specification. The modulus can have any degree. -/
theorem constantInverseProgram_solves {F : Type*} [Field F] (f : F[X]) (a : F) (hf : f ≠ 0) :
    ∃ out : Output F,
      ((¬ IsCoprime (C a) f ∧ out.naturals = [0] ∧ out.fields = []) ∨
       (IsCoprime (C a) f ∧ out.naturals = [1] ∧
        (polynomialOfList out.fields).degree < f.degree ∧
        f ∣ C a * polynomialOfList out.fields - 1)) ∧
      ComputesWithWorkspace constantInverseProgram (polynomialInput [] [f,C a]) out 2 0 := by
  classical
  let out : Output F := if f.natDegree = 0 then ⟨[1], [0]⟩ else
    if a = 0 then ⟨[0], []⟩ else ⟨[1], [a⁻¹]⟩
  refine ⟨out,?_,constantInverseProgram_computes f a⟩
  have decode (c : F) : polynomialOfList [c] = C c := by
    simp [polynomialOfList]
  by_cases hdeg : f.natDegree = 0
  · have hunit : IsUnit f := isUnit_iff_degree_eq_zero.mpr (by simp [degree_eq_natDegree hf,hdeg])
    right
    simp only [out,if_pos hdeg,decode,C_0,mul_zero,zero_sub]
    exact ⟨isCoprime_one_right.of_isCoprime_of_dvd_right (hunit.dvd),trivial,by rw [degree_zero];exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hf),
      hunit.dvd⟩
  · by_cases ha : a=0
    · subst a
      left
      simp [out,hdeg,isCoprime_zero_left]
      exact fun hu => hdeg (natDegree_eq_zero_of_isUnit hu)
    · right
      simp only [out,if_neg hdeg,if_neg ha,decode]
      refine ⟨isCoprime_one_left.of_isCoprime_of_dvd_left ((isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha)).dvd),trivial,?_,?_⟩
      · rw [degree_C (inv_ne_zero ha), degree_eq_natDegree hf]
        exact_mod_cast Nat.pos_of_ne_zero hdeg
      · rw [← C_mul,mul_inv_cancel₀ ha,C_1,sub_self]
        exact dvd_zero _

/-- All admissible inputs of modulus degree at most one satisfy the original machine
contract with `C = 2`. In this case the degree condition forces a constant operand. -/
theorem modularInverse_low_degree_machine {F : Type*} [Field F] (f h : F[X])
    (hf : f ≠ 0) (hh : h.degree < f.degree) (hd : f.natDegree ≤ 1) :
    ∃ out : Output F,
      ((¬ IsCoprime h f ∧ out.naturals = [0] ∧ out.fields = []) ∨
       (IsCoprime h f ∧ out.naturals = [1] ∧
        (polynomialOfList out.fields).degree < f.degree ∧
        f ∣ h * polynomialOfList out.fields - 1)) ∧
      ComputesWithWorkspace constantInverseProgram (polynomialInput [] [f,h]) out
        (2*(f.natDegree+1)^2) (2*(f.natDegree+1)) := by
  have hz : h.natDegree=0 := by
    by_cases he : h=0
    · simp [he]
    · have hp := natDegree_lt_natDegree he hh
      omega
  have he : h=C (h.coeff 0) := eq_C_of_natDegree_eq_zero hz
  obtain ⟨out,hs,hexe⟩ := constantInverseProgram_solves f (h.coeff 0) hf
  rw [← he] at hs hexe
  obtain ⟨fuel,ops,space,run,hop,hspace⟩ := hexe
  refine ⟨out,hs,fuel,ops,space,run,?_,?_⟩
  · exact hop.trans (by nlinarith [Nat.zero_le f.natDegree, Nat.zero_le (f.natDegree^2)])
  · simp only [Nat.add_zero] at hspace
    exact hspace.trans (Nat.le_add_right _ _)


/-- Inner loop of dense polynomial long division. The input header is the dividend
length, divisor length, and shift. The field array holds the two coefficient arrays
followed by the multiplier. It replaces `A` by `A - q * X^shift * B` in place. -/
def shiftedSubtractProgram : Program :=
  [.natConst 3 0, .natConst 4 1, .natAdd 5 0 1, .natAdd 6 5 4,
   .branchNatLt 3 1 5 11, .natAdd 7 3 2, .natAdd 8 0 3, .fieldMul 6 5 8,
   .fieldSub 7 7 6, .natAdd 3 3 4, .jump 4, .natAdd 1 0 9, .natConst 0 0, .halt]

private noncomputable abbrev subTrace {F : Type*} [Field F] (s : State F) (k : ℕ) :=
  (step shiftedSubtractProgram)^[k] s

private def savedRegisters {F : Type*} (s : State F) (n m d i : ℕ) : Prop :=
  s.pc = 4 ∧ s.status = .running ∧ s.naturals 0 = n ∧ s.naturals 1 = m ∧
  s.naturals 2 = d ∧ s.naturals 3 = i ∧ s.naturals 4 = 1 ∧
  s.naturals 5 = n+m ∧ s.naturals 6 = n+m+1 ∧ s.naturals 9 = 0

private def partialCoefficient {F : Type*} [Field F] (A B : ℕ → F) (q : F)
    (d i j : ℕ) := if d ≤ j ∧ j < d+i then A j - q * B (j-d) else A j

private def validBuffers {F : Type*} [Field F] (s : State F) (A B : ℕ → F) (q : F)
    (n m d i : ℕ) : Prop :=
  (∀ j < n, s.fields j = partialCoefficient A B q d i j) ∧
    (∀ j < m, s.fields (n+j) = B j) ∧ s.fields (n+m) = q ∧
    s.fieldOps = 2*i ∧ s.fieldSpace ≤ n+m+2

set_option maxHeartbeats 2200000 in
private theorem sub_cycle {F : Type*} [Field F] (s : State F)
    (A B : ℕ → F) (q : F) (n m d i : ℕ) (hlim : d+m ≤ n) (hi : i < m)
    (h : savedRegisters s n m d i) (v : validBuffers s A B q n m d i) :
    savedRegisters (subTrace s 7) n m d (i+1) ∧
      validBuffers (subTrace s 7) A B q n m d (i+1) := by
  classical
  obtain ⟨pc,hs,r0,r1,r2,r3,r4,r5,r6,r9⟩ := h
  obtain ⟨va,vb,vq,ops,space⟩ := v
  let t := subTrace s 3
  have it : t.pc=7 ∧ t.status=.running ∧ t.naturals 0=n ∧ t.naturals 1=m ∧
      t.naturals 2=d ∧ t.naturals 3=i ∧ t.naturals 4=1 ∧ t.naturals 5=n+m ∧
      t.naturals 6=n+m+1 ∧ t.naturals 7=i+d ∧ t.naturals 8=n+i ∧ t.naturals 9=0 ∧
      t.fields=s.fields ∧ t.fieldOps=s.fieldOps ∧ t.fieldSpace=s.fieldSpace := by
    simp [t,subTrace,Function.iterate_succ_apply,step,shiftedSubtractProgram,nextNat,
      pc,hs,r0,r1,r2,r3,r4,r5,r6,r9,hi]
  obtain ⟨tp,ts,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,tf,to',tw⟩ := it
  have haddr : i+d<n := by omega
  have htmp : i+d ≠ n+m+1 := by omega
  have hnew : s.fields (i+d) = A (i+d) := by
    rw [va _ haddr]
    simp [partialCoefficient,Nat.add_comm]
  let fields := Function.update (Function.update s.fields (n+m+1) (q*B i)) (i+d) (A (i+d)-q*B i)
  let u := subTrace t 4
  have head : savedRegisters u n m d (i+1) ∧ u.fields=fields ∧ u.fieldOps=2*i+2 ∧
      u.fieldSpace ≤ n+m+2 := by
    simp [u,subTrace,Function.iterate_succ_apply,step,shiftedSubtractProgram,nextNat,nextField,touch,
      tp,ts,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,tf,to',tw,savedRegisters,fields,ops,
      vq,vb i hi,hnew,Function.update_of_ne htmp]
    omega
  obtain ⟨hh,hf,ho,hw⟩ := head
  have hu : subTrace s 7 = u := Function.iterate_add_apply _ 4 3 _
  rw [hu]
  refine ⟨hh,?_,?_,?_,?_,hw⟩
  · intro j hj
    rw [hf]
    by_cases hd : j = i+d
    · subst j
      simp [fields,partialCoefficient,Nat.add_comm]
    · have hn : j ≠ n+m+1 := by omega
      have he : (d≤j ∧ j<d+(i+1)) ↔ (d≤j ∧ j<d+i) := by omega
      simp only [fields,Function.update_of_ne hd,Function.update_of_ne hn,va _ hj,
        partialCoefficient,he]
  · intro j hj
    rw [hf]
    have he : n+j ≠ i+d := by omega
    have hne : n+j ≠ n+m+1 := by omega
    simp [fields,Function.update_of_ne he,Function.update_of_ne hne,vb j hj]
  · rw [hf]
    have he : n+m ≠ i+d := by omega
    simp [fields,Function.update_of_ne he,vq]
  · omega


set_option maxHeartbeats 2200000 in
private theorem sub_loop {F : Type*} [Field F] (A B : ℕ → F) (q : F) (n m d : ℕ)
    (hd : d+m ≤ n) (k : ℕ) (s : State F) (i : ℕ) (hk : i+k=m)
    (h : savedRegisters s n m d i) (v : validBuffers s A B q n m d i) :
    let z := subTrace s (7*k+4)
    z.status = .done ∧ z.naturals 0=0 ∧ z.naturals 1=n ∧
    (∀ j<n, z.fields j = partialCoefficient A B q d m j) ∧
    z.fieldOps=2*m ∧ z.fieldSpace ≤ n+m+2 := by
  classical
  induction k generalizing s i with
  | zero =>
    simp at hk
    subst i
    obtain ⟨pc,hs,r0,r1,_,r3,_,_,_,r9⟩ := h
    obtain ⟨va,_,_,vo,vs⟩ := v
    simp [subTrace,Function.iterate_succ_apply,step,shiftedSubtractProgram,nextNat,
      pc,hs,r0,r1,r3,r9,va,vo,vs]
    exact ⟨va,by omega⟩
  | succ k ih =>
    have hi : i<m := by omega
    obtain ⟨hn,vn⟩ := sub_cycle s A B q n m d i hd hi h v
    have rest := ih (subTrace s 7) (i+1) (by omega) hn vn
    have fuel : 7*(k+1)+4 = (7*k+4)+7 := by omega
    dsimp only
    rw [fuel]
    have eq : subTrace s (7*k+4+7) = subTrace (subTrace s 7) (7*k+4) :=
      Function.iterate_add_apply _ _ _ _
    rw [eq]
    exact rest

set_option maxHeartbeats 2200000 in
/-- A dense, shifted Euclidean row update on arbitrary coefficient buffers. The exact
run uses two field operations per divisor coefficient and at most one scratch field cell. -/
theorem shiftedSubtractProgram_executes {F : Type*} [Field F] (A B : ℕ → F) (q : F)
    (n m d : ℕ) (hd : d+m ≤ n) :
    let I : Input F := ⟨[n,m,d], (List.ofFn (fun i : Fin n => A i)) ++
        (List.ofFn (fun i : Fin m => B i)) ++ [q]⟩
    let O : Output F := ⟨[],List.ofFn (fun j : Fin n => (if d ≤ j.val ∧ j.val < d+m then A j - q*B (j.val-d) else A j))⟩
    ∃ space ≤ I.fields.length+1,
      Executes shiftedSubtractProgram I O (7*m+8) (2*m) space := by
  classical
  let xs := List.ofFn (fun i : Fin n => A i)
  let ys := List.ofFn (fun i : Fin m => B i)
  let I : Input F := ⟨[n,m,d],xs++ys++[q]⟩
  let s := initial I
  have xlen : xs.length = n := by simp [xs]
  have ylen : ys.length = m := by simp [ys]
  have hp : s.pc = 0 := rfl
  have hs : s.status = .running := rfl
  have r0 : s.naturals 0=n := rfl
  have r1 : s.naturals 1=m := rfl
  have r2 : s.naturals 2=d := rfl
  have r9 : s.naturals 9=0 := rfl
  let t := subTrace s 4
  have it : savedRegisters t n m d 0 ∧ t.fields=s.fields ∧ t.fieldOps=0 ∧ t.fieldSpace=n+m+1 := by
    simp [t,subTrace,Function.iterate_succ_apply,step,shiftedSubtractProgram,nextNat,
      hp,hs,r0,r1,r2,r9,savedRegisters]
    simp [s,I,initial,xlen,ylen,Nat.add_assoc]
  obtain ⟨sh,tf,to',tw⟩ := it
  have v : validBuffers t A B q n m d 0 := by
    refine ⟨?_,?_,?_,by simp [to'],by omega⟩
    · intro j hj
      have hx : j < xs.length := by rwa [xlen]
      have hxy : j < (xs++ys).length := by simp [xlen,ylen];omega
      simp [partialCoefficient,tf,s,I,initial,List.getElem?_append_left hxy,
        List.getElem?_append_left hx,xs,List.getElem?_ofFn,hj]
    · intro j hj
      have hx : xs.length ≤ n+j := by simp [xlen]
      have hxy : n+j < (xs++ys).length := by simp [xlen,ylen];omega
      simp [tf,s,I,initial,List.getElem?_append_left hxy,List.getElem?_append_right hx,
        xlen,ys,List.getElem?_append_left (show j < (List.ofFn (fun i : Fin m => B i)).length by simpa using hj),List.getElem?_ofFn,hj]
    · have hx : (xs++ys).length ≤ n+m := by simp [xlen,ylen]
      simp [tf,s,I,initial,List.getElem?_append_right hx,xlen,ylen]
  have out := sub_loop A B q n m d hd m t 0 (by simp) sh v
  obtain ⟨zst,z0,z1,zf,zo,zs⟩ := out
  have run_eq (k : ℕ) : run shiftedSubtractProgram I k = subTrace s k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [run,ih];exact (Function.iterate_succ_apply' ..).symm
  have hrun : run shiftedSubtractProgram I (7*m+8) = subTrace t (7*m+4) := by
    rw [run_eq,show 7*m+8 = (7*m+4)+4 by omega]
    exact Function.iterate_add_apply ..
  let z := subTrace t (7*m+4)
  refine ⟨z.fieldSpace,by simpa [I,xlen,ylen,Nat.add_assoc] using zs,?_⟩
  change (run _ I _).status = .done ∧ _
  rw [hrun]
  refine ⟨zst,?_,zo,rfl⟩
  change readOutput z = _
  change z.naturals 0=0 at z0
  change z.naturals 1=n at z1
  change ∀ j<n, z.fields j = _ at zf
  unfold readOutput
  rw [z0,z1]
  simp only [List.ofFn_zero, Output.mk.injEq, true_and]
  congr 1
  funext j
  exact zf _ j.isLt


set_option maxHeartbeats 2200000 in
/-- One Euclidean cancellation, with the shift and quotient coefficient chosen from
the two leading terms. Its output is the actual polynomial difference and its degree
strictly drops, including the case in which the remainder becomes zero. -/
theorem shiftedSubtractProgram_cancels {F : Type*} [Field F] (f g : F[X]) (hf : f ≠ 0)
    (hg : g ≠ 0) (hle : g.natDegree ≤ f.natDegree) :
    let n := f.natDegree+1
    let m := g.natDegree+1
    let d := f.natDegree-g.natDegree
    let c := f.leadingCoeff/g.leadingCoeff
    let input : Input F := ⟨[n,m,d], polynomialCoefficients f ++ polynomialCoefficients g ++ [c]⟩
    ∃ out : Output F, ∃ space ≤ input.fields.length+1,
      Executes shiftedSubtractProgram input out (7*m+8) (2*m) space ∧
      polynomialOfList out.fields = f - monomial d c * g ∧
      (polynomialOfList out.fields).degree < f.degree := by
  classical
  let n := f.natDegree+1
  let m := g.natDegree+1
  let d := f.natDegree-g.natDegree
  let c := f.leadingCoeff/g.leadingCoeff
  have hd : d+m ≤ n := by dsimp [d,m,n]; omega
  let coeff := partialCoefficient f.coeff g.coeff c d m
  let out : Output F := ⟨[],List.ofFn (fun i : Fin n => coeff i)⟩
  obtain ⟨space,hs,hex⟩ := shiftedSubtractProgram_executes f.coeff g.coeff c n m d hd
  have result : polynomialOfList out.fields = f - monomial d c * g := by
    ext j
    have hdecode : (polynomialOfList out.fields).coeff j = if j<n then coeff j else 0 := by
      unfold polynomialOfList
      simp only [out, List.length_ofFn, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq',
        Finset.mem_range, List.getElem?_ofFn]
      split_ifs <;> simp_all
    rw [hdecode,coeff_sub,← C_mul_X_pow_eq_monomial,mul_assoc,coeff_C_mul,coeff_X_pow_mul']
    dsimp only [coeff,partialCoefficient]
    by_cases hdn : d ≤ j
    · by_cases hwidth : j < d+m
      · simp [hdn,hwidth,show j<n by omega]
      · have hg0 : g.coeff (j-d) = 0 := coeff_eq_zero_of_natDegree_lt (by dsimp [m] at hwidth;omega)
        simp [hdn,hwidth,hg0]
        intro hn
        exact (coeff_eq_zero_of_natDegree_lt (by dsimp [n] at hn;omega)).symm
    · simp [hdn]
      intro hn
      exact (coeff_eq_zero_of_natDegree_lt (by dsimp [n] at hn;omega)).symm
  refine ⟨out,space,hs,hex,result,?_⟩
  rw [result]
  have hc : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr hf) (leadingCoeff_ne_zero.mpr hg)
  have eqdeg : f.degree = (monomial d c * g).degree := by
    rw [degree_mul,degree_monomial _ hc,degree_eq_natDegree hg,degree_eq_natDegree hf]
    exact_mod_cast (show f.natDegree = d+g.natDegree by dsimp [d];omega)
  have eqlc : f.leadingCoeff = (monomial d c * g).leadingCoeff := by
    rw [leadingCoeff_mul,leadingCoeff_monomial]
    exact (div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hg)).symm
  exact degree_sub_lt eqdeg hf eqlc

namespace DenseBezout

variable {F : Type*} [Field F]

/-- The number of active coefficients, with no active slot for the zero polynomial. -/
noncomputable def width (a : F[X]) : ℕ := by
  classical
  exact if a=0 then 0 else a.natDegree + 1
private theorem width_zero : width (0 : F[X]) = 0 := by simp [width]
private theorem width_eq {a : F[X]} (h : a ≠ 0) : width a = a.natDegree + 1 := by simp [width,h]
private theorem width_pos {a : F[X]} : 0 < width a ↔ a ≠ 0 := by
  classical
  by_cases h : a=0 <;> simp [width,h]
private theorem width_lt_iff {a b : F[X]} : width a < width b ↔ a.degree < b.degree := by
  classical
  by_cases ha : a=0 <;> by_cases hb : b=0 <;>
    simp [width,ha,hb,degree_eq_natDegree,ha,hb]
private theorem width_sub (a b : F[X]) : width (a-b) ≤ max (width a) (width b) := by
  by_contra! con
  have h₁ := width_lt_iff.mp (lt_of_le_of_lt (Nat.le_max_left ..) con)
  have h₂ := width_lt_iff.mp (lt_of_le_of_lt (Nat.le_max_right ..) con)
  exact (not_lt_of_ge (degree_sub_le a b)) (max_lt h₁ h₂)
private theorem width_shift (d : ℕ) (c : F) (b : F[X]) :
    width (monomial d c * b) ≤ d + width b := by
  classical
  by_cases hb : b=0
  · simp [hb,width_zero]
  by_cases hc : c=0
  · simp [hc,width_zero]
  have hmul : monomial d c * b ≠ 0 := mul_ne_zero (by simpa using hc) hb
  rw [width_eq hmul,width_eq hb,natDegree_mul (by simpa using hc) hb,natDegree_monomial,if_neg hc]
  omega
noncomputable def quotientTerm (a b : F[X]) : F[X] :=
  monomial (a.natDegree-b.natDegree) (a.leadingCoeff / b.leadingCoeff)
private theorem cancel_drops {a b : F[X]} (hb : b ≠ 0) (hle : width b ≤ width a) :
    width (a - quotientTerm a b * b) < width a := by
  classical
  have ha := width_pos.mp (lt_of_lt_of_le (width_pos.mpr hb) hle)
  rw [width_eq hb,width_eq ha] at hle
  have hd : b.natDegree ≤ a.natDegree := by omega
  have hc : a.leadingCoeff / b.leadingCoeff ≠ 0 :=
    div_ne_zero (leadingCoeff_ne_zero.mpr ha) (leadingCoeff_ne_zero.mpr hb)
  have hm : quotientTerm a b ≠ 0 := by simpa [quotientTerm] using hc
  apply width_lt_iff.mpr
  apply degree_sub_lt _ ha
  · rw [leadingCoeff_mul,quotientTerm,leadingCoeff_monomial,
      div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hb)]
  · rw [degree_eq_natDegree ha,degree_eq_natDegree (mul_ne_zero hm hb),natDegree_mul hm hb,
      quotientTerm,natDegree_monomial,if_neg hc,Nat.sub_add_cancel hd]
/-- The scalar and shift at every long-division iteration are computed from the
two current leading coefficients and degrees. The quotient is accumulated. -/
noncomputable def divide (b : F[X]) : ℕ → F[X] → F[X] → F[X] × F[X]
  | 0, a, q => (q,a)
  | k+1, a, q => if width b ≤ width a then
      let u := quotientTerm a b
      divide b k (a-u*b) (q+u)
    else (q,a)
private theorem divide_aux (b : F[X]) (hb : b ≠ 0) (k : ℕ) (a q : F[X])
    (hk : width a ≤ k) :
    let y := divide b k a q
    y.1*b+y.2=q*b+a ∧ width y.2 < width b := by
  classical
  induction k generalizing a q with
  | zero =>
    have ha : a=0 := by by_contra h;exact (Nat.not_lt_of_ge hk) (width_pos.mpr h)
    simp [divide,ha,width_zero,width_pos.mpr hb]
  | succ k ih =>
    rw [divide]
    split
    next h =>
      have hh := cancel_drops hb h
      obtain ⟨h₁,h₂⟩ := ih (a-quotientTerm a b*b) (q+quotientTerm a b) (by omega)
      exact ⟨h₁.trans (by ring),h₂⟩
    next h => exact ⟨rfl,lt_of_not_ge h⟩
/-- A complete quotient and remainder computed by successive leading cancellations. -/
theorem divide_eq_quotient_remainder (a b : F[X]) (hb : b ≠ 0) :
    divide b (width a) a 0 = (a / b, a % b) := by
  classical
  let y := divide b (width a) a 0
  obtain ⟨h,hr⟩ := divide_aux b hb (width a) a 0 le_rfl
  change y.1*b+y.2=0*b+a at h
  simp at h
  have deg := width_lt_iff.mp hr
  have hmod : y.2 = a % b := by
    rw [← (mod_eq_self_iff hb).mpr deg]
    apply mod_eq_of_dvd_sub
    refine ⟨-y.1,?_⟩
    linear_combination h
  apply Prod.ext
  · change y.1 = a/b
    apply mul_right_cancel₀ hb
    have ht := EuclideanDomain.mod_add_div a b
    linear_combination h - ht - hmod
  · exact hmod


structure Row (F : Type*) [Field F] where
  remainder : F[X]
  leftCoeff : F[X]
  rightCoeff : F[X]

structure Rows (F : Type*) [Field F] where
  first : Row F
  second : Row F

noncomputable def orderRows (a b : Row F) : Rows F :=
  if width b.remainder ≤ width a.remainder then ⟨a,b⟩ else ⟨b,a⟩

/-- Simultaneous elementary division step on the remainder and its two Bézout columns. -/
noncomputable def updateRow (a b : Row F) : Row F :=
  let u := quotientTerm a.remainder b.remainder
  ⟨a.remainder - u*b.remainder, a.leftCoeff - u*b.leftCoeff, a.rightCoeff - u*b.rightCoeff⟩

noncomputable def advance (z : Rows F) : Rows F :=
  orderRows (updateRow z.first z.second) z.second

/-- The executed row pairs are retained as a trace. Fuel limits the number of
leading-term cancellations, including cancellations that yield a zero remainder. -/
noncomputable def extendedRun : ℕ → Rows F → Rows F × List (Rows F)
  | 0, z => (z,[])
  | k+1, z => if width z.second.remainder = 0 then (z,[]) else
      let y := extendedRun k (advance z)
      (y.1,z::y.2)

def Represents (f h : F[X]) (a : Row F) : Prop :=
  f*a.leftCoeff+h*a.rightCoeff=a.remainder

private def IsOrdered (z : Rows F) : Prop :=
  width z.second.remainder ≤ width z.first.remainder

private def Common (f h : F[X]) (z : Rows F) : Prop :=
  ∀ d : F[X], (d∣f ∧ d∣h) ↔ (d∣z.first.remainder ∧ d∣z.second.remainder)

private noncomputable def sizeSum (z : Rows F) : ℕ := width z.first.remainder + width z.second.remainder

private def Cross (M : ℕ) (a b : Row F) : Prop :=
  width a.leftCoeff+width b.remainder ≤ M ∧ width a.rightCoeff+width b.remainder ≤ M

private structure Good (f h : F[X]) (M : ℕ) (z : Rows F) : Prop where
  first : Represents f h z.first
  second : Represents f h z.second
  common : Common f h z
  crossed : Cross M z.first z.second
  crossed' : Cross M z.second z.first
  ordered : IsOrdered z

private theorem order_sum (a b : Row F) : sizeSum (orderRows a b) = width a.remainder+width b.remainder := by
  unfold orderRows
  split <;> simp [sizeSum,add_comm]

private theorem make_good (f h : F[X]) (M : ℕ) (a b : Row F)
    (ha : Represents f h a) (hb : Represents f h b)
    (hc : ∀ d : F[X], (d∣f ∧ d∣h) ↔ (d∣a.remainder ∧ d∣b.remainder))
    (hab : Cross M a b) (hba : Cross M b a) : Good f h M (orderRows a b) := by
  unfold orderRows
  split
  next ho => exact ⟨ha,hb,hc,hab,hba,ho⟩
  next ho => exact ⟨hb,ha,fun d ↦ (hc d).trans and_comm,hba,hab,Nat.le_of_not_ge ho⟩

private theorem advance_good (f h : F[X]) (M : ℕ) (z : Rows F) (hz : Good f h M z)
    (hb : z.second.remainder ≠ 0) :
    Good f h M (advance z) ∧ sizeSum (advance z)<sizeSum z := by
  let a := z.first
  let b := z.second
  let u := quotientTerm a.remainder b.remainder
  let v := updateRow a b
  let d := a.remainder.natDegree-b.remainder.natDegree
  let c := a.remainder.leadingCoeff/b.remainder.leadingCoeff
  change b.remainder ≠ 0 at hb
  have ho : width b.remainder ≤ width a.remainder := hz.ordered
  have ha0 := width_pos.mp (lt_of_lt_of_le (width_pos.mpr hb) ho)
  have drop : width v.remainder < width a.remainder := cancel_drops hb ho
  have gap : d+width b.remainder = width a.remainder := by
    dsimp [d]
    rw [width_eq hb,width_eq ha0] at ho ⊢
    omega
  have cu (x y : F[X]) (hx : width x+width b.remainder ≤ M) (hy : width y+width a.remainder ≤ M) :
      width (x-u*y)+width b.remainder ≤ M := by
    have h₁ := width_sub x (u*y)
    have h₂ : width (u*y) ≤ d+width y := width_shift d c y
    omega
  have va : Represents f h v := by
    have aa := hz.first
    have bb := hz.second
    change f*a.leftCoeff+h*a.rightCoeff=a.remainder at aa
    change f*b.leftCoeff+h*b.rightCoeff=b.remainder at bb
    change f*(a.leftCoeff-u*b.leftCoeff)+h*(a.rightCoeff-u*b.rightCoeff)=a.remainder-u*b.remainder
    linear_combination aa - u*bb
  have vc (k : F[X]) : (k∣f ∧ k∣h) ↔ (k∣v.remainder ∧ k∣b.remainder) := by
    rw [hz.common]
    change (k∣a.remainder ∧ k∣b.remainder) ↔ (k∣a.remainder-u*b.remainder ∧ k∣b.remainder)
    constructor
    · rintro ⟨h₁,h₂⟩
      exact ⟨dvd_sub h₁ (dvd_mul_of_dvd_right h₂ u),h₂⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨(dvd_sub_left (dvd_mul_of_dvd_right h₂ u)).mp h₁,h₂⟩
  have cab : Cross M v b := ⟨cu _ _ hz.crossed.1 hz.crossed'.1,cu _ _ hz.crossed.2 hz.crossed'.2⟩
  have cb : Cross M b v := ⟨le_trans (Nat.add_le_add_left drop.le _) hz.crossed'.1,
    le_trans (Nat.add_le_add_left drop.le _) hz.crossed'.2⟩
  exact ⟨make_good f h M v b va hz.second vc cab cb,by
    change sizeSum (orderRows v b) < width a.remainder+width b.remainder
    rw [order_sum];omega⟩

private theorem extendedRun_correct (f h : F[X]) (M k : ℕ) (z : Rows F)
    (hz : Good f h M z) (hk : sizeSum z ≤ k) :
    let y := extendedRun k z
    Good f h M y.1 ∧ y.1.second.remainder=0 ∧ y.2.length ≤ k ∧
      ∀ t ∈ y.2, Good f h M t ∧ t.second.remainder ≠ 0 ∧ sizeSum t ≤ sizeSum z := by
  induction k generalizing z with
  | zero =>
    have hb : z.second.remainder=0 := by
      by_contra h
      have := width_pos.mpr h
      unfold sizeSum at hk
      omega
    simp [extendedRun,hz,hb]
  | succ k ih =>
    rw [extendedRun]
    split
    next h0 =>
      have hb : z.second.remainder=0 := by by_contra h;have := width_pos.mpr h;omega
      simp [hz,hb]
    next hn =>
      have hb := width_pos.mp (Nat.pos_of_ne_zero hn)
      obtain ⟨ga,dec⟩ := advance_good f h M z hz hb
      obtain ⟨gc,zc,len,prev⟩ := ih (advance z) ga (by omega)
      refine ⟨gc,zc,by simpa using len,?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨hz,hb,le_rfl⟩
      · obtain ⟨gt,nt,lt⟩ := prev _ ht
        exact ⟨gt,nt,lt.trans dec.le⟩

noncomputable def startRows (f h : F[X]) : Rows F := orderRows ⟨f,1,0⟩ ⟨h,0,1⟩

private theorem good_start (f h : F[X]) (N : ℕ) (hf : width f ≤ N) (hh : width h ≤ N) :
    Good f h (N+1) (startRows f h) := by
  apply make_good
  · simp [Represents]
  · simp [Represents]
  · intro d; rfl
  · simp [Cross,width,add_comm,add_left_comm] at hf hh ⊢ <;> omega
  · simp [Cross,width,add_comm,add_left_comm] at hf hh ⊢ <;> omega

noncomputable def bezoutRun (f h : F[X]) :=
  extendedRun (width f+width h) (startRows f h)

/-- The terminal, generally unnormalised gcd and its Bézout coefficients are obtained
from the actual sequence of leading-term cancellations, including initial zero inputs. -/
theorem bezoutRun_correct (f h : F[X]) :
    let y := bezoutRun f h
    let a := y.1.first
    f*a.leftCoeff+h*a.rightCoeff=a.remainder ∧ y.1.second.remainder=0 ∧
      (∀ d : F[X], d ∣ a.remainder ↔ d∣f ∧ d∣h) ∧ y.2.length ≤ width f+width h := by
  let N := max (width f) (width h)
  have hs := good_start f h N (Nat.le_max_left ..) (Nat.le_max_right ..)
  obtain ⟨hz,h0,hl,_⟩ := extendedRun_correct f h (N+1) _ _ hs (le_of_eq (order_sum ..))
  refine ⟨hz.first,h0,?_,hl⟩
  intro d
  exact (hz.common d |>.trans (by simp [h0,bezoutRun])).symm


/-- Recover the reduced inverse using the terminal right Bézout coefficient;
even its final reduction uses the leading-cancellation division runner above. -/
noncomputable def inverseOutput (f h : F[X]) : Output F :=
  let a := (bezoutRun f h).1.first
  if width a.remainder = 1 then
    let t := a.rightCoeff * C a.remainder.leadingCoeff⁻¹
    let r := (divide f (width t) t 0).2
    ⟨[1],polynomialCoefficients r⟩
  else ⟨[0],[]⟩

/-- General inverse or failure for every nonzero modulus. No gcd, precomputed
quotient or precomputed Bézout coefficient is supplied to the algorithm. -/
theorem inverseOutput_correct (f h : F[X]) (hf : f ≠ 0) :
    let out := inverseOutput f h
    (¬ IsCoprime h f ∧ out.naturals = [0] ∧ out.fields = []) ∨
      (IsCoprime h f ∧ out.naturals = [1] ∧
        (polynomialOfList out.fields).degree < f.degree ∧
        f ∣ h * polynomialOfList out.fields - 1) := by
  classical
  let a := (bezoutRun f h).1.first
  let d := a.remainder
  obtain ⟨hb,_,hdv,_⟩ := bezoutRun_correct f h
  change f*a.leftCoeff+h*a.rightCoeff=d at hb
  change ∀ k : F[X], k∣d ↔ k∣f ∧ k∣h at hdv
  obtain ⟨df,dh⟩ := (hdv d).mp dvd_rfl
  have hd : d≠0 := by intro e;exact hf (by simpa [e] using df)
  have ifCoprime (hc : IsCoprime h f) : width d=1 := by
    obtain ⟨x,y,hxy⟩ := hc
    have hd1 := dvd_add (dvd_mul_of_dvd_right dh x) (dvd_mul_of_dvd_right df y)
    rw [hxy] at hd1
    simp [width_eq hd,natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hd1)]
  dsimp only [inverseOutput]
  change (¬IsCoprime h f ∧ (if width d=1 then _ else _ : Output F).naturals=[0] ∧ _) ∨ _
  split_ifs with hw
  · right
    rw [width_eq hd] at hw
    have hdeg : d.natDegree=0 := by omega
    let c : F[X] := C d.leadingCoeff⁻¹
    let t := a.rightCoeff*c
    let s := a.leftCoeff*c
    have hn : d*c=1 := by
      have cterm : d=C d.leadingCoeff := by
        simpa [Polynomial.leadingCoeff,hdeg] using eq_C_of_natDegree_eq_zero hdeg
      calc d*c = C d.leadingCoeff * C d.leadingCoeff⁻¹ := congrArg (fun y : F[X] ↦ y*c) cterm
           _ = 1 := by rw [← C_mul,mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hd),C_1]
    have rel : t*h+s*f=1 := by dsimp [t,s];linear_combination c*hb + hn
    refine ⟨⟨t,s,rel⟩,rfl,?_,?_⟩
    · rw [decode_dense_coefficients,divide_eq_quotient_remainder _ _ hf]
      exact degree_mod_lt _ hf
    · rw [decode_dense_coefficients,divide_eq_quotient_remainder _ _ hf]
      change f∣h*(t%f)-1
      refine ⟨-s-h*(t/f),?_⟩
      linear_combination rel + h*EuclideanDomain.mod_add_div t f
  · exact Or.inl ⟨fun hc ↦ hw (ifCoprime hc),rfl,rfl⟩


/-- One invocation of a finite FieldRAM subroutine. Each invocation has a separate
input and output, so this trace records kernel costs and excludes orchestration. -/
structure Invocation (F : Type*) where
  code : Program
  input : Input F
  output : Output F
  fuel : ℕ
  operations : ℕ

def Invocation.Verified (call : Invocation F) (peakBound : ℕ) : Prop :=
  ∃ peak ≤ peakBound, Executes call.code call.input call.output call.fuel call.operations peak

def leadingRatioProgram : Program := [.fieldInv 1 1, .fieldMul 0 0 1, .halt]

noncomputable def ratioCall (a b : F) : Invocation F :=
  ⟨leadingRatioProgram,⟨[0,1],[a,b]⟩,⟨[],[a/b]⟩,3,2⟩

private theorem ratioCall_verified (a b : F) (hb : b ≠ 0) :
    (ratioCall a b).Verified 2 := by
  classical
  let I : Input F := ⟨[0,1],[a,b]⟩
  let s := initial I
  have hu : IsUnit b := isUnit_iff_ne_zero.mpr hb
  have hpc : s.pc=0 := rfl
  have hst : s.status=.running := rfl
  have h0 : s.naturals 0=0 := rfl
  have h1 : s.naturals 1=1 := rfl
  have f0 : s.fields 0=a := rfl
  have f1 : s.fields 1=b := rfl
  have hw : s.fieldSpace=2 := rfl
  have hc : s.fieldOps=0 := rfl
  let t := step leadingRatioProgram s
  have x : t.pc=1 ∧ t.status=.running ∧ t.naturals=s.naturals ∧
      t.fields 0=a ∧ t.fields 1=b⁻¹ ∧ t.fieldSpace=2 ∧ t.fieldOps=1 := by
    simp [t,step,leadingRatioProgram,nextField,touch,hpc,hst,h1,f0,f1,hw,hc,hb]
  obtain ⟨tp,tt,tn,ta,tb,tw,tc⟩ := x
  let u := step leadingRatioProgram t
  have y : u.pc=2 ∧ u.status=.running ∧ u.naturals=t.naturals ∧
      u.fields 0=a/b ∧ u.fieldSpace=2 ∧ u.fieldOps=2 := by
    simp [u,step,leadingRatioProgram,nextField,touch,tp,tt,tn,h0,h1,ta,tb,tw,tc,div_eq_mul_inv]
  obtain ⟨up,ut,un,uf,uw,uc⟩ := y
  refine ⟨2,le_rfl,?_⟩
  change (step leadingRatioProgram u).status=.done ∧ readOutput (step leadingRatioProgram u)=
    ⟨[],[a/b]⟩ ∧ (step leadingRatioProgram u).fieldOps=2 ∧ (step leadingRatioProgram u).fieldSpace=2
  simp [step,leadingRatioProgram,up,ut,un,tn,h0,h1,uc,uw,uf,readOutput,List.ofFn_succ]

noncomputable def shiftCall (a b : F[X]) (c : F) (d : ℕ) : Invocation F :=
  let m := width b
  let n := max (width a) (d+m)
  let x := List.ofFn (fun i : Fin n ↦ a.coeff i)
  let y := List.ofFn (fun i : Fin m ↦ b.coeff i)
  let r := a - monomial d c * b
  ⟨shiftedSubtractProgram,⟨[n,m,d], x++y++[c]⟩,
    ⟨[],List.ofFn (fun i : Fin n ↦ r.coeff i)⟩,7*m+8,2*m⟩

private theorem coeff_when_past (p : F[X]) (i : ℕ) (hi : width p ≤ i) : p.coeff i = 0 := by
  classical
  by_cases h : p=0
  · simp [h]
  · rw [width_eq h] at hi
    exact coeff_eq_zero_of_natDegree_lt (by omega)

private theorem shiftCall_verified (a b : F[X]) (c : F) (d : ℕ) :
    (shiftCall a b c d).Verified (max (width a) (d+width b) + width b + 2) := by
  classical
  let m := width b
  let n := max (width a) (d+m)
  have hd : d+m ≤ n := Nat.le_max_right ..
  obtain ⟨s,hs,hex⟩ := shiftedSubtractProgram_executes a.coeff b.coeff c n m d hd
  refine ⟨s,by simpa [n,m,Nat.add_assoc] using hs,?_⟩
  have he (j : Fin n) : (if d≤j.val ∧ j.val<d+m then a.coeff j-c*b.coeff (j.val-d) else a.coeff j) =
      (a-monomial d c * b).coeff j := by
    rw [coeff_sub,← C_mul_X_pow_eq_monomial,mul_assoc,coeff_C_mul,coeff_X_pow_mul']
    by_cases ht : d≤j.val
    · by_cases hw : j.val<d+m
      · simp [hw,ht]
      · have e : b.coeff (j.val-d)=0 := coeff_when_past b _ (by change m≤_;omega)
        simp [hw,ht,e]
    · simp [ht]
  simpa only [shiftCall,show (fun j : Fin n ↦ if d≤j.val ∧ j.val<d+m then a.coeff j -
    c*b.coeff (j.val-d) else a.coeff j) = _ from funext he] using hex



/-- Test successive high coefficients until reaching the leading nonzero coefficient
or the empty prefix. The single natural output is the active length. -/
def activeWidthProgram : Program :=
  [.natConst 2 0, .natConst 3 1, .branchNatEq 0 2 7 3, .natSub 4 0 3,
   .branchFieldZero 4 5 7, .natSub 0 0 3, .jump 2,
   .natAdd 2 0 2, .natConst 0 1, .natConst 1 0, .halt]

private noncomputable abbrev trimSteps (s : State F) (k : ℕ) :=
  (step activeWidthProgram)^[k] s

private def TrimPost (s : State F) (w ops space : ℕ) : Prop :=
  s.status=.done ∧ readOutput s = ⟨[w],[]⟩ ∧ s.fieldOps=ops ∧ s.fieldSpace=space

private theorem trim_finish (s : State F) (k : ℕ) (hp : s.pc=7) (ht : s.status=.running)
    (hr : s.naturals 0=k) (hz : s.naturals 2=0) :
    TrimPost (trimSteps s 4) k s.fieldOps s.fieldSpace := by
  classical
  simp [TrimPost,trimSteps,Function.iterate_succ_apply,step,activeWidthProgram,
    hp,ht,hr,hz,nextNat,readOutput,List.ofFn_succ]

private theorem trim_loop (p : F[X]) (k : ℕ) (s : State F)
    (hp : s.pc=2) (ht : s.status=.running) (hr : s.naturals 0=k)
    (hz : s.naturals 2=0) (ho : s.naturals 3=1) (hw : width p ≤ k)
    (hh : k ≤ s.fieldSpace) (hd : ∀ i<k, s.fields i = p.coeff i) :
    ∃ fuel ≤ 5*k+8, (fuel = 5*(k-width p)+(if width p=0 then 5 else 7)) ∧ TrimPost (trimSteps s fuel) (width p)
      (s.fieldOps+(k-width p)+(if width p=0 then 0 else 1)) s.fieldSpace := by
  classical
  induction k generalizing s with
  | zero =>
    have hzero := Nat.eq_zero_of_le_zero hw
    let t := trimSteps s 1
    have h : t.pc=7 ∧ t.status=.running ∧ t.naturals 0=0 ∧ t.naturals 2=0 ∧
        t.fieldOps=s.fieldOps ∧ t.fieldSpace=s.fieldSpace := by
      simp [t,trimSteps,step,activeWidthProgram,hp,ht,hr,hz]
    obtain ⟨tp,tt,tr,tz,tc,tw⟩ := h
    have fin := trim_finish t 0 tp tt tr tz
    refine ⟨5,by decide,by simp [hzero],?_⟩
    rw [hzero]
    change TrimPost (trimSteps s (4+1)) _ _ _
    rw [show trimSteps s (4+1) = trimSteps t 4 from Function.iterate_add_apply ..]
    simpa [tc,tw] using fin
  | succ k ih =>
    let t := trimSteps s 2
    have tprop : t.pc=4 ∧ t.status=.running ∧ t.naturals=Function.update s.naturals 4 k ∧
        t.fields=s.fields ∧ t.fieldSpace=s.fieldSpace ∧ t.fieldOps=s.fieldOps := by
      simp [t,trimSteps,Function.iterate_succ_apply,activeWidthProgram,step,
        nextNat,hp,ht,hr,hz,ho]
    obtain ⟨tp,tt,tr,tf,tw,tc⟩ := tprop
    have hk : k < k+1 := by omega
    have he := hd k hk
    by_cases eq : width p = k+1
    · have pn := width_pos.mp (show 0 < width p by omega)
      have pn' : p.natDegree=k := by rw [width_eq pn] at eq;omega
      have nz : p.coeff k ≠ 0 := by rw [← pn'];exact leadingCoeff_ne_zero.mpr pn
      let u := trimSteps t 1
      have uprop : u.pc=7 ∧ u.status=.running ∧ u.naturals 0=k+1 ∧ u.naturals 2=0 ∧
          u.fieldSpace=s.fieldSpace ∧ u.fieldOps=s.fieldOps+1 := by
        simp [u,trimSteps,step,activeWidthProgram,touch,tp,tt,tr,tf,tw,tc,he,nz,hr,hz,
          max_eq_left hh]
      obtain ⟨up,ut,ur,uz,uw,uc⟩ := uprop
      have fin := trim_finish u (k+1) up ut ur uz
      refine ⟨7,by omega,by simp [eq],?_⟩
      rw [show trimSteps s 7 = trimSteps u 4 by
        change trimSteps s ((4+1)+2) = _
        unfold trimSteps
        rw [Function.iterate_add_apply,Function.iterate_add_apply]]
      simpa [eq,uc,uw] using fin
    · have hw' : width p ≤ k := by omega
      have ez : p.coeff k = 0 := coeff_when_past p k hw'
      let u := trimSteps t 3
      have uprop : u.pc=2 ∧ u.status=.running ∧ u.naturals 0=k ∧ u.naturals 2=0 ∧ u.naturals 3=1 ∧
          u.fields=s.fields ∧ u.fieldSpace=s.fieldSpace ∧ u.fieldOps=s.fieldOps+1 := by
        simp [u,trimSteps,Function.iterate_succ_apply,step,activeWidthProgram,nextNat,
          touch,tp,tt,tr,tf,tw,tc,he,ez,hr,hz,ho,max_eq_left hh]
      obtain ⟨up,ut,ur,uz,uo,uf,uw,uc⟩ := uprop
      obtain ⟨fuel,hfuel,hcount,hfinal⟩ := ih u up ut ur uz uo hw' (by omega) (by
        intro i hi;rw [uf];exact hd _ (by omega))
      refine ⟨(fuel+3)+2,by omega,by omega,?_⟩
      rw [show trimSteps s ((fuel+3)+2) = trimSteps u fuel by
        unfold trimSteps
        rw [Function.iterate_add_apply,Function.iterate_add_apply]]
      rw [uw,uc] at hfinal
      have eqcost : s.fieldOps+(k+1-width p) = (s.fieldOps+1)+(k-width p) := by omega
      simpa only [eqcost] using hfinal

/-- Find the true logical length of any padded dense polynomial, charging one field
test for each inspected coefficient. The input cells are the whole field workspace. -/
theorem activeWidthProgram_verified (p : F[X]) (n : ℕ) (hw : width p ≤ n) :
    let I : Input F := ⟨[n],List.ofFn (fun i : Fin n ↦ p.coeff i)⟩
    Executes activeWidthProgram I ⟨[width p],[]⟩
      (5*(n-width p)+(if width p=0 then 7 else 9))
      (n-width p+(if width p=0 then 0 else 1)) n := by
  classical
  let I : Input F := ⟨[n],List.ofFn (fun i : Fin n ↦ p.coeff i)⟩
  let s := trimSteps (initial I) 2
  have h : s.pc=2 ∧ s.status=.running ∧ s.naturals 0=n ∧ s.naturals 2=0 ∧ s.naturals 3=1 ∧
      s.fields=(initial I).fields ∧ s.fieldSpace=n ∧ s.fieldOps=0 := by
    simp [s,trimSteps,Function.iterate_succ_apply,activeWidthProgram,step,initial,
      nextNat,I]
  obtain ⟨sp,st,sr,sz,so,sf,sw,sc⟩ := h
  obtain ⟨k,hk,hcount,hfin⟩ := trim_loop p n s sp st sr sz so hw sw.ge (by
    intro i hi
    simp [sf,initial,I,List.getElem?_ofFn,hi])
  have run_eq (k : ℕ) : run activeWidthProgram I k = trimSteps (initial I) k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [run,ih];exact (Function.iterate_succ_apply' ..).symm
  have hsteps : 5*(n-width p)+(if width p=0 then 7 else 9) = k+2 := by
    split_ifs at * <;> omega
  rw [hsteps]
  change TrimPost (run activeWidthProgram I (k+2)) _ _ n
  rw [run_eq,show trimSteps (initial I) (k+2) = trimSteps s k from Function.iterate_add_apply ..]
  simpa [TrimPost,sw,sc] using hfin


noncomputable def widthCall (p : F[X]) (n : ℕ) : Invocation F :=
  ⟨activeWidthProgram,⟨[n],List.ofFn (fun i : Fin n ↦ p.coeff i)⟩,⟨[width p],[]⟩,
    5*(n-width p)+(if width p=0 then 7 else 9),
    n-width p+(if width p=0 then 0 else 1)⟩

/-- The scanner consumes exactly the coefficient cells just produced by the subtraction. -/
noncomputable def subtractAndTrim (a b : F[X]) (c : F) (d : ℕ) : List (Invocation F) :=
  [shiftCall a b c d, widthCall (a-monomial d c*b) (max (width a) (d+width b))]

private theorem linked_kernel_limits (a b : F[X]) (c : F) (d : ℕ) :
    let n := max (width a) (d+width b)
    (∀ j ∈ subtractAndTrim a b c d, j.Verified (n+width b+2)) ∧
      ((subtractAndTrim a b c d).map Invocation.operations).sum ≤ 2*width b+n := by
  classical
  let n := max (width a) (d+width b)
  let r := a-monomial d c*b
  have hr : width r ≤ n := (width_sub _ _).trans (max_le_max_left _ (width_shift d c b))
  have hs := activeWidthProgram_verified r n hr
  constructor
  · intro jc hj
    simp [subtractAndTrim] at hj
    rcases hj with rfl | rfl
    · exact shiftCall_verified a b c d
    · exact ⟨n,by omega,hs⟩
  · change 2*width b+(n-width r+(if width r=0 then 0 else 1)+0) ≤ 2*width b+n
    split_ifs <;> omega

/-- First compute the true multiplier on the machine, then run a dense subtraction
for the remainder and each of the two Bézout columns. -/
noncomputable def rowCalls (z : Rows F) : List (Invocation F) :=
  let a := z.first
  let b := z.second
  let d := a.remainder.natDegree-b.remainder.natDegree
  let c := a.remainder.leadingCoeff/b.remainder.leadingCoeff
  ratioCall a.remainder.leadingCoeff b.remainder.leadingCoeff ::
    (subtractAndTrim a.remainder b.remainder c d ++
     subtractAndTrim a.leftCoeff b.leftCoeff c d ++ subtractAndTrim a.rightCoeff b.rightCoeff c d)


noncomputable def kernelTrace (f h : F[X]) : List (Invocation F) :=
  (bezoutRun f h).2.flatMap rowCalls

private theorem rowCall_bound (f h : F[X]) (N : ℕ) (z : Rows F)
    (hz : Good f h (N+1) z) (hb : z.second.remainder ≠ 0) (hs : sizeSum z ≤ 2*N) :
    (∀ call ∈ rowCalls z, call.Verified (6*(N+1))) ∧
      ((rowCalls z).map Invocation.operations).sum ≤ 12*(N+1) := by
  let a := z.first
  let b := z.second
  let d := a.remainder.natDegree-b.remainder.natDegree
  let c := a.remainder.leadingCoeff/b.remainder.leadingCoeff
  have ho : width b.remainder ≤ width a.remainder := hz.ordered
  have ha0 := width_pos.mp (lt_of_lt_of_le (width_pos.mpr hb) ho)
  change b.remainder ≠ 0 at hb
  have gap : d+width b.remainder=width a.remainder := by
    dsimp only [d]
    rw [width_eq hb,width_eq ha0] at ho ⊢
    omega
  change width a.remainder+width b.remainder ≤ 2*N at hs
  obtain ⟨al,ar⟩ := hz.crossed
  obtain ⟨bl,br⟩ := hz.crossed'
  change width a.leftCoeff+width b.remainder ≤ N+1 at al
  change width a.rightCoeff+width b.remainder ≤ N+1 at ar
  change width b.leftCoeff+width a.remainder ≤ N+1 at bl
  change width b.rightCoeff+width a.remainder ≤ N+1 at br
  have valid (call : Invocation F) (P : ℕ) (honest : call.Verified P) (ht : P≤6*(N+1)) :
      call.Verified (6*(N+1)) := by
    obtain ⟨peak,hp,he⟩ := honest
    exact ⟨peak,hp.trans ht,he⟩
  obtain ⟨rv,rc⟩ := linked_kernel_limits a.remainder b.remainder c d
  obtain ⟨lv,lc⟩ := linked_kernel_limits a.leftCoeff b.leftCoeff c d
  obtain ⟨tv,tc⟩ := linked_kernel_limits a.rightCoeff b.rightCoeff c d
  constructor
  · intro call hm
    simp only [rowCalls,List.mem_cons,List.mem_append] at hm
    rcases hm with rfl | ((h|h)|h)
    · exact valid _ _ (ratioCall_verified _ _ (leadingCoeff_ne_zero.mpr hb)) (by omega)
    · exact valid _ _ (rv _ h) (by omega)
    · exact valid _ _ (lv _ h) (by omega)
    · exact valid _ _ (tv _ h) (by omega)
  · simp only [rowCalls,List.map_cons,List.sum_cons,List.map_append,List.sum_append]
    change 2 + ((((subtractAndTrim a.remainder b.remainder c d).map Invocation.operations).sum +
      ((subtractAndTrim a.leftCoeff b.leftCoeff c d).map Invocation.operations).sum) +
      ((subtractAndTrim a.rightCoeff b.rightCoeff c d).map Invocation.operations).sum) ≤ _
    omega

/-- Every field-kernel invocation of the complete extended Euclidean trace runs actual
finite instructions. Their aggregate charged operations are quadratic; peak cells of
each invocation are linear, including both input buffers and its scratch cells. -/
theorem kernelTrace_verified (f h : F[X]) (hh : width h ≤ width f) :
    let n := width f
    (∀ call ∈ kernelTrace f h, call.Verified (6*(n+1))) ∧
      (((kernelTrace f h).map Invocation.operations).sum ≤ 24*(n+1)^2) := by
  let n := width f
  let stages := (bezoutRun f h).2
  have hs := good_start f h n le_rfl hh
  have hsize : sizeSum (startRows f h) = width f+width h := order_sum ..
  obtain ⟨_,_,hl,good⟩ := extendedRun_correct f h (n+1) _ _ hs hsize.le
  have bound (z) (hz : z∈stages) :
      (∀ call ∈ rowCalls z, call.Verified (6*(n+1))) ∧
        ((rowCalls z).map Invocation.operations).sum ≤ 12*(n+1) := by
    obtain ⟨g,nonz,sz⟩ := good z hz
    apply rowCall_bound f h n z g nonz
    rw [hsize] at sz
    dsimp only [n];omega
  constructor
  · intro call hc
    obtain ⟨z,hz,hc⟩ := List.mem_flatMap.mp hc
    exact (bound z hz).1 _ hc
  · have hh' : stages.length ≤ 2*n := by
      change (bezoutRun f h).2.length ≤ 2*width f
      rw [two_mul]
      exact hl.trans (Nat.add_le_add_left hh _)
    have sum (xs : List (Rows F)) (hx : ∀ z∈xs, z∈stages) :
        ((xs.flatMap rowCalls).map Invocation.operations).sum ≤ xs.length*(12*(n+1)) := by
      induction xs with
      | nil => simp
      | cons z zs ih =>
        simp only [List.flatMap_cons,List.map_append,List.sum_append,List.length_cons]
        rw [Nat.succ_mul zs.length (12*(n+1))]
        have ha := (bound z (hx _ (by simp))).2
        have hb := ih (fun y hy ↦ hx y (by simp [hy]))
        omega
    have total := sum stages (fun _ h ↦ h)
    change ((stages.flatMap rowCalls).map Invocation.operations).sum ≤ _
    apply total.trans
    apply (Nat.mul_le_mul_right (12*(n+1)) hh').trans
    nlinarith


/-- Dividend buffers actually visited by the remainder computation. The quotient is
irrelevant for this final use, so the machine trace need only update the remainder. -/
noncomputable def divisionStages (b : F[X]) : ℕ → F[X] → List F[X]
  | 0, _ => []
  | k+1, a => if width b ≤ width a then
      a :: divisionStages b k (a-quotientTerm a b*b) else []

private theorem division_stage_bounds {b : F[X]} (hb : b ≠ 0) (k : ℕ) (a : F[X]) :
    (divisionStages b k a).length ≤ width a+1-width b ∧
    ∀ x ∈ divisionStages b k a, width b ≤ width x ∧ width x ≤ width a := by
  induction k generalizing a with
  | zero => simp [divisionStages]
  | succ k ih =>
    rw [divisionStages]
    split
    next ha =>
      obtain ⟨hl,hm⟩ := ih (a-quotientTerm a b*b)
      have hd := cancel_drops hb ha
      refine ⟨by simp only [List.length_cons];omega,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨ha,le_rfl⟩
      · exact ⟨(hm x hx).1,(hm x hx).2.trans hd.le⟩
    next => simp

noncomputable def remainderCalls (a b : F[X]) : List (Invocation F) :=
  ratioCall a.leadingCoeff b.leadingCoeff ::
    subtractAndTrim a b (a.leadingCoeff / b.leadingCoeff) (a.natDegree-b.natDegree)

/-- The final scalar normalization uses the negative reciprocal since the dense row
kernel subtracts a scalar multiple. The remainder thereafter has at most two
leading-term cancellations because the terminal Bézout coefficients are bounded. -/
noncomputable def finishingTrace (f h : F[X]) : List (Invocation F) :=
  let a := (bezoutRun f h).1.first
  if width a.remainder=1 then
    let z := a.rightCoeff * C a.remainder.leadingCoeff⁻¹
    ratioCall (-1) a.remainder.leadingCoeff ::
      (subtractAndTrim 0 a.rightCoeff ((-1)/a.remainder.leadingCoeff) 0 ++
        (divisionStages f (width z) z).flatMap (fun p ↦ remainderCalls p f))
  else []

private theorem scale_identity (p : F[X]) (v : F) :
    0 - monomial 0 ((-1)/v) * p = p * C v⁻¹ := by
  simp [div_eq_mul_inv,monomial_zero_left,mul_comm]

private theorem scale_width (p : F[X]) (v : F) : width (p * C v⁻¹) ≤ width p := by
  simpa [monomial_zero_left,mul_comm] using width_shift 0 v⁻¹ p

private theorem finish_bounds (f h : F[X]) (hf : f≠0) (hh : width h ≤ width f) :
    let n := width f
    (∀ j ∈ finishingTrace f h, j.Verified (6*(n+1))) ∧
      ((finishingTrace f h).map Invocation.operations).sum ≤ 16*(n+1) := by
  let n := width f
  let a := (bezoutRun f h).1.first
  have hs := good_start f h n le_rfl hh
  have hz := (extendedRun_correct f h (n+1) _ _ hs (le_of_eq (order_sum ..))).1
  have ht : width a.rightCoeff ≤ n+1 :=
    le_trans (Nat.le_add_right _ _) hz.crossed.2
  by_cases wone : width a.remainder=1
  · have wb : width (bezoutRun f h).1.first.remainder=1 := wone
    simp only [finishingTrace,wb,if_true]
    have dn := width_pos.mp (show 0<width a.remainder by omega)
    let v := a.remainder.leadingCoeff
    let p := a.rightCoeff
    let z := p*C v⁻¹
    let ss := divisionStages f (width z) z
    have zw : width z ≤ n+1 := (scale_width p v).trans ht
    obtain ⟨hl,hmem⟩ := division_stage_bounds hf (width z) z
    have len : ss.length ≤ 2 := by change (divisionStages f (width z) z).length ≤ _;change width z ≤ width f+1 at zw;omega
    have each (x : F[X]) (hx : x∈ss) :
        (∀ j∈remainderCalls x f, j.Verified (6*(n+1))) ∧
          ((remainderCalls x f).map Invocation.operations).sum ≤ 5*(n+1) := by
      obtain ⟨mono,bound⟩ := hmem _ hx
      have xn := width_pos.mp (lt_of_lt_of_le (width_pos.mpr hf) mono)
      let d := x.natDegree-f.natDegree
      let c := x.leadingCoeff / f.leadingCoeff
      have gap : d+width f=width x := by
        dsimp only [d]
        rw [width_eq hf,width_eq xn] at mono ⊢
        omega
      obtain ⟨valid,cost⟩ := linked_kernel_limits x f c d
      constructor
      · intro j hj
        rcases List.mem_cons.mp hj with rfl|hm
        · obtain ⟨peak,le,ok⟩ := ratioCall_verified x.leadingCoeff f.leadingCoeff (leadingCoeff_ne_zero.mpr hf)
          exact ⟨peak,by omega,ok⟩
        · obtain ⟨peak,le,ok⟩ := valid _ hm
          exact ⟨peak,by dsimp only [n] at *;omega,ok⟩
      · change 2+((subtractAndTrim x f c d).map Invocation.operations).sum ≤ _
        dsimp only [n] at *
        omega
    have sum_calls (xs : List F[X]) (hm : ∀ x ∈ xs, x ∈ ss) :
        ((xs.flatMap (fun x ↦ remainderCalls x f)).map Invocation.operations).sum ≤ xs.length * (5*(n+1)) := by
      induction xs with
      | nil => simp
      | cons x xs ih =>
        simp only [List.flatMap_cons,List.map_append,List.sum_append,List.length_cons]
        rw [Nat.succ_mul xs.length (5*(n+1))]
        have hx := (each x (hm _ (by simp))).2
        have hy := ih (fun t ht ↦ hm t (by simp [ht]))
        omega
    obtain ⟨valid,cost⟩ := linked_kernel_limits 0 p ((-1)/v) 0
    simp only [width_zero,zero_add,Nat.zero_max] at valid cost
    constructor
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · obtain ⟨peak,hh,ok⟩ := ratioCall_verified (-1) v (leadingCoeff_ne_zero.mpr dn)
        exact ⟨peak,by omega,ok⟩
      · rcases List.mem_append.mp hj with sj|tj
        · obtain ⟨peak,hh,ok⟩ := valid _ sj
          change width p ≤ n+1 at ht
          exact ⟨peak,by omega,ok⟩
        · obtain ⟨t,ht,hj⟩ := List.mem_flatMap.mp tj
          exact (each t ht).1 _ hj
    · change 2+(((subtractAndTrim 0 p ((-1)/v) 0 ++ ss.flatMap (fun x ↦ remainderCalls x f)).map
       Invocation.operations).sum) ≤ _
      simp only [List.map_append,List.sum_append]
      have hsum := (sum_calls ss (fun _ h ↦ h)).trans (Nat.mul_le_mul_right (5*(n+1)) len)
      change width p ≤ n+1 at ht
      omega
  · have wb : width (bezoutRun f h).1.first.remainder≠1 := wone
    simp [finishingTrace,wb]

/-- The scalar, coefficient-update and active-length kernels for the general
inverse algorithm, through final normalization and reduction. The bound applies to
the sum of the actual field counters and the peak of an individual invocation. -/
theorem inverseKernels_verified (f h : F[X]) (hf : f≠0) (hh : width h ≤ width f) :
    let n := width f
    let allCalls := kernelTrace f h ++ finishingTrace f h
    (∀ j ∈ allCalls, j.Verified (6*(n+1))) ∧
      (allCalls.map Invocation.operations).sum ≤ 40*(n+1)^2 := by
  obtain ⟨kg,kc⟩ := kernelTrace_verified f h hh
  obtain ⟨fg,fc⟩ := finish_bounds f h hf hh
  constructor
  · intro j hj
    rcases List.mem_append.mp hj with u|u
    · exact kg _ u
    · exact fg _ u
  · simp only [List.map_append,List.sum_append]
    nlinarith


private theorem decode_padded (p : F[X]) (n : ℕ) (hw : width p ≤ n) :
    polynomialOfList (List.ofFn (fun i : Fin n ↦ p.coeff i)) = p := by
  ext i
  simp only [polynomialOfList,List.length_ofFn,finsetSum_coeff,
    coeff_monomial,Finset.sum_ite_eq',Finset.mem_range,List.getElem?_ofFn]
  split_ifs with hi
  · simp
  · exact (coeff_when_past p i (by omega)).symm

private theorem shift_decodes (a b : F[X]) (c : F) (d : ℕ) :
    polynomialOfList (shiftCall a b c d).output.fields = a-monomial d c*b := by
  apply decode_padded
  exact (width_sub _ _).trans (max_le_max_left _ (width_shift d c b))

private noncomputable def observe (j : Invocation F) : List ℕ × F[X] :=
  (j.output.naturals,polynomialOfList j.output.fields)

private theorem observe_cells (a b : F[X]) (c : F) (d : ℕ) :
    (subtractAndTrim a b c d).map observe =
      [([],a-monomial d c*b),([width (a-monomial d c*b)],0)] := by
  change ([],polynomialOfList (shiftCall a b c d).output.fields) ::
    [([width (a-monomial d c*b)],polynomialOfList [])] = _
  rw [shift_decodes]
  simp [polynomialOfList]

/-- The seven actual outputs of one extended Euclidean stage, in order. Each
dense subtraction decodes to the new row component; the very next instruction
sequence reads that result and supplies its logical length. -/
theorem rowCalls_decoded (z : Rows F) :
    let a := updateRow z.first z.second
    let c := z.first.remainder.leadingCoeff / z.second.remainder.leadingCoeff
    (rowCalls z).map (fun j ↦ (j.output.naturals,polynomialOfList j.output.fields)) =
      [([],C c),([],a.remainder),([width a.remainder],0),([],a.leftCoeff),
       ([width a.leftCoeff],0),([],a.rightCoeff),([width a.rightCoeff],0)] := by
  change (rowCalls z).map observe = _
  simp only [rowCalls,List.map_cons,List.map_append,observe_cells,List.cons_append,List.nil_append]
  unfold observe ratioCall
  simp [updateRow,quotientTerm,polynomialOfList,Finset.sum_range_succ]

/-- The division trace records the actual single-term quotient updates. Their sum
recovers both accumulated quotient and remainder, including a fuel-limited prefix. -/
theorem divide_trace_updates (b : F[X]) (k : ℕ) (a q : F[X]) :
    let coeffs := (divisionStages b k a).map (fun x ↦ quotientTerm x b)
    divide b k a q = (q+coeffs.sum,a-coeffs.sum*b) := by
  induction k generalizing a q with
  | zero => simp [divide,divisionStages]
  | succ k ih =>
    rw [divide,divisionStages]
    by_cases hc : width b ≤ width a
    · simp only [hc,if_true,List.map_cons,List.sum_cons]
      rw [ih]
      congr 1 <;> ring
    · simp [hc]


/-- Polynomials decoded from the actual dense-subtraction outputs, in execution order. -/
noncomputable def computedPolynomials (calls : List (Invocation F)) : List F[X] :=
  (calls.filter (fun j ↦ decide (j.code=shiftedSubtractProgram))).map
    (fun j ↦ polynomialOfList j.output.fields)

private theorem computed_append (xs ys : List (Invocation F)) :
    computedPolynomials (xs++ys) = computedPolynomials xs ++ computedPolynomials ys := by
  simp [computedPolynomials]

private theorem computed_ratio (a b : F) (xs : List (Invocation F)) :
    computedPolynomials (ratioCall a b :: xs) = computedPolynomials xs := by
  have h : leadingRatioProgram ≠ shiftedSubtractProgram := by decide
  simp [computedPolynomials,List.filter_cons,ratioCall,h]

private theorem computed_subtract (a b : F[X]) (c : F) (d : ℕ) :
    computedPolynomials (subtractAndTrim a b c d) = [a-monomial d c*b] := by
  have h : activeWidthProgram ≠ shiftedSubtractProgram := by decide
  change (List.map (fun j : Invocation F ↦ polynomialOfList j.output.fields)
    ([shiftCall a b c d,widthCall (a-monomial d c*b) (max (width a) (d+width b))].filter
      (fun j ↦ decide (j.code=shiftedSubtractProgram)))) = _
  rw [List.filter_cons_of_pos (by simp [shiftCall]),List.filter_cons_of_neg (by simp [widthCall,h])]
  simp [shift_decodes]

private theorem computed_divisions (b : F[X]) (xs : List F[X]) :
    computedPolynomials (xs.flatMap (fun x ↦ remainderCalls x b)) =
      xs.map (fun x ↦ x-quotientTerm x b*b) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,computed_append,remainderCalls,computed_ratio,computed_subtract,ih]
    rfl

private theorem last_division (b : F[X]) (k : ℕ) (a q : F[X]) :
    ((divisionStages b k a).map (fun x ↦ x-quotientTerm x b*b)).getLastD a = (divide b k a q).2 := by
  induction k generalizing a q with
  | zero => rfl
  | succ k ih =>
    rw [divide,divisionStages]
    by_cases h : width b≤width a
    · simpa only [h,if_true,List.map_cons,List.getLastD_cons] using
        (ih (a-quotientTerm a b*b) (q+quotientTerm a b))
    · simp [h]

/-- The last dense value actually returned by the finishing kernels is the reduced
inverse written to the successful output. A failed gcd test runs no finishing kernels. -/
theorem finishingTrace_decodes_result (f h : F[X]) :
    (computedPolynomials (finishingTrace f h)).getLast? =
      if (inverseOutput f h).naturals=[1] then
        some (polynomialOfList (inverseOutput f h).fields) else none := by
  let a := (bezoutRun f h).1.first
  by_cases hw : width a.remainder=1
  · have H : width (bezoutRun f h).1.first.remainder=1 := hw
    simp only [inverseOutput,finishingTrace,H,if_true,computed_ratio,computed_append,
      computed_subtract,computed_divisions,List.singleton_append,scale_identity,decode_dense_coefficients]
    rw [List.getLast?_cons,← List.getLastD_eq_getLast?]
    exact congrArg some (last_division f _ _ 0)
  · have H : width (bezoutRun f h).1.first.remainder≠1 := hw
    simp [inverseOutput,finishingTrace,H,computedPolynomials]

/-- Read the width of the terminal gcd, report failure if it is not a unit, and
otherwise scale the entire right Bézout column in place. Its last input cell
holds the unnormalised gcd's leading coefficient. -/
def inverseScaleProgram : Program :=
  [.natConst 2 0, .natConst 3 1, .natAdd 4 0 2, .branchNatEq 1 3 4 13,
   .fieldInv 4 4, .branchNatLt 2 0 6 9, .fieldMul 2 2 4, .natAdd 2 2 3, .jump 5,
   .natAdd 1 0 5, .natConst 0 1, .natConst 2 1, .halt, .natConst 0 1, .natConst 1 0, .halt]

private noncomputable abbrev scaleSteps {F : Type*} [Field F] (k : ℕ) (s : State F) :=
  (step inverseScaleProgram)^[k] s

private structure Scaling {F : Type*} [Field F] (s : State F)
    (A : ℕ → F) (v : F) (n i : ℕ) : Prop where
  pc : s.pc = 5
  running : s.status = .running
  zero : s.naturals 0 = n
  two : s.naturals 2 = i
  three : s.naturals 3 = 1
  four : s.naturals 4 = n
  five : s.naturals 5 = 0
  inv : s.fields n = v⁻¹
  data : ∀ j < n, s.fields j = if j < i then A j * v⁻¹ else A j
  ops : s.fieldOps = i+1
  space : s.fieldSpace = n+1

set_option maxHeartbeats 1800000 in
-- Expand the four physical instructions at all projections of the loop invariant.
private theorem scale_cycle {F : Type*} [Field F] {A : ℕ → F} {v : F} {n i : ℕ}
    {s : State F} (h : Scaling s A v n i) (hi : i<n) :
    Scaling (scaleSteps 4 s) A v n (i+1) := by
  obtain ⟨pc,st,r0,r2,r3,r4,r5,hv,hd,ho,hs⟩ := h
  have old : s.fields i = A i := by simpa using hd i hi
  have ne : n ≠ i := by omega
  have sp : max (n+1) (i+1) = n+1 := max_eq_left (by omega)
  constructor
  all_goals
    simp [Function.iterate_succ_apply,step,inverseScaleProgram,nextField,nextNat,
      touch,pc,st,r0,r2,r3,r4,r5,hv,old,hi,ne,ho,hs,sp]
  intro j hj
  by_cases he : j=i
  · subst j; simp
  · have equiv : (j ≤ i) = (j < i) := propext (by omega)
    simp [Function.update_of_ne he,hd _ hj,equiv]

private theorem scale_loop {F : Type*} [Field F] {A : ℕ → F} {v : F} {n : ℕ}
    (k i : ℕ) (s : State F) (hk : i+k=n) (h : Scaling s A v n i) :
    Scaling (scaleSteps (4*k) s) A v n n := by
  induction k generalizing s i with
  | zero => simpa [scaleSteps,show i=n by omega] using h
  | succ k ih =>
    simp only [scaleSteps]
    rw [show 4*(k+1) = 4*k+4 by omega,Function.iterate_add_apply]
    exact ih (i+1) _ (by omega) (scale_cycle h (by omega))

private theorem inverseScale_run {F : Type*} [Field F] (input : Input F) (k : ℕ) :
    run inverseScaleProgram input k = scaleSteps k (initial input) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [run,ih]; exact (Function.iterate_succ_apply' ..).symm

set_option maxHeartbeats 2200000 in
-- Unfold the straight-line exit sequence separately from the loop.
private theorem scale_finish {F : Type*} [Field F] {A : ℕ → F} {v : F} {n : ℕ}
    {z : State F} (h : Scaling z A v n n) :
    let s := scaleSteps 5 z
    s.status = .done ∧ readOutput s = ⟨[1],List.ofFn (fun i : Fin n ↦ A i*v⁻¹)⟩ ∧
      s.fieldOps = n+1 ∧ s.fieldSpace = n+1 := by
  obtain ⟨pc,st,r0,r2,r3,r4,r5,_,hn,ho,hs⟩ := h
  simp [Function.iterate_succ_apply,step,inverseScaleProgram,nextNat,readOutput,
    pc,st,r0,r2,r3,r4,r5,ho,hs,List.ofFn_succ, max_eq_left (Nat.le_succ n)]
  funext i
  simpa [i.isLt] using hn i i.isLt

private theorem scale_reject_tail {F : Type*} [Field F] (z : State F) (space : ℕ)
    (zpc : z.pc=13) (zst : z.status=.running) (z2 : z.naturals 2=0)
    (zc : z.fieldOps=0) (zs : z.fieldSpace=space) :
    let t := scaleSteps 3 z
    t.status=.done ∧ readOutput t=⟨[0],[]⟩ ∧ t.fieldOps=0 ∧ t.fieldSpace=space := by
  simp [Function.iterate_succ_apply,step,inverseScaleProgram,nextNat,readOutput,
    zpc,zst,z2,zc,zs,List.ofFn_succ]

set_option maxHeartbeats 1200000 in
-- Separate the common prefix from the short rejection sequence.
private theorem scale_reject {F : Type*} [Field F] (s : State F) (n d : ℕ)
    (hp : s.pc=0) (hst : s.status=.running) (h0 : s.naturals 0=n)
    (h1 : s.naturals 1=d) (hc : s.fieldOps=0) (hs : s.fieldSpace=n+1) (hd : d≠1) :
    let t := scaleSteps 7 s
    t.status=.done ∧ readOutput t=⟨[0],[]⟩ ∧ t.fieldOps=0 ∧ t.fieldSpace=n+1 := by
  let z := scaleSteps 4 s
  have hz : z.pc=13 ∧ z.status=.running ∧ z.naturals 2=0 ∧
      z.fieldOps=0 ∧ z.fieldSpace=n+1 := by
    simp [z,Function.iterate_succ_apply,step,inverseScaleProgram,nextNat,hp,hst,h0,h1,hc,hs,hd]
  have hrun : scaleSteps 7 s = scaleSteps 3 z := Function.iterate_add_apply _ 3 4 _
  dsimp only
  rw [hrun]
  obtain ⟨zpc,zst,z2,zc,zs⟩ := hz
  exact scale_reject_tail z (n+1) zpc zst z2 zc zs

set_option maxHeartbeats 2200000 in
/-- The terminal column machine performs the unit decision and actual normalization
on the same coefficient buffer. The rejection branch charges no field operations. -/
theorem inverseScaleProgram_executes {F : Type*} [Field F] (A : ℕ → F) (v : F) (n d : ℕ)
    (hv : d=1 → v≠0) :
    let input : Input F := ⟨[n,d], (List.ofFn fun i : Fin n ↦ A i) ++ [v]⟩
    let out : Output F := if d=1 then ⟨[1],List.ofFn (fun i : Fin n ↦ A i * v⁻¹)⟩
      else ⟨[0],[]⟩
    Executes inverseScaleProgram input out (if d=1 then 4*n+10 else 7)
      (if d=1 then n+1 else 0) (n+1) := by
  classical
  let xs := List.ofFn (fun i : Fin n ↦ A i)
  let input : Input F := ⟨[n,d],xs++[v]⟩
  let s := initial input
  have hp : s.pc=0 := rfl
  have hst : s.status=.running := rfl
  have h0 : s.naturals 0=n := rfl
  have h1 : s.naturals 1=d := rfl
  have h5 : s.naturals 5=0 := rfl
  have hc : s.fieldOps=0 := rfl
  have hs : s.fieldSpace=n+1 := by simp [s,initial,input,xs]
  have sn : s.fields n=v := by
    have hlen : xs.length=n := by simp [xs]
    simp [s,initial,input,List.getElem?_append_right hlen.le,hlen]
  have sj : ∀ j<n, s.fields j=A j := by
    intro j hj
    have hlen : j<xs.length := by simpa [xs] using hj
    simp [s,initial,input,List.getElem?_append_left hlen,xs,List.getElem?_ofFn,hj]
  dsimp only
  change Executes _ input _ _ _ _
  unfold Executes
  rw [inverseScale_run]
  by_cases hd : d=1
  · simp only [hd,if_true]
    have hnz : v ≠ 0 := hv hd
    have hw : Scaling (scaleSteps 5 s) A v n 0 := by
      constructor
      all_goals
        simp [Function.iterate_succ_apply,step,inverseScaleProgram,nextNat,nextField,touch,
          hp,hst,h0,h1,h5,hc,hs,sn,hd,hnz]
      intro j hj
      have hne : j ≠ n := by omega
      simpa [Function.update_of_ne hne] using sj j hj
    let z := scaleSteps (4*n) (scaleSteps 5 s)
    have hz : Scaling z A v n n := scale_loop n 0 _ (by simp) hw
    have hr : scaleSteps (4*n+10) s = scaleSteps 5 z := by
      simp only [z,scaleSteps]
      rw [show 4*n+10 = (5+4*n)+5 by omega,Function.iterate_add_apply,Function.iterate_add_apply]
    change (scaleSteps (4*n+10) s).status = _ ∧ _
    rw [hr]
    exact scale_finish hz
  · simp only [hd,if_false]
    change (scaleSteps 7 s).status = _ ∧ _
    exact scale_reject s n d hp hst h0 h1 hc hs hd

set_option maxHeartbeats 2200000 in
-- Align the dependent coefficient encodings of the two equal degrees.
/-- In the unit case the hardware output represents the algebraically scaled right
Bézout column. A succeeding remainder kernel can consume its canonical dense list. -/
theorem inverseScaleProgram_terminal (f h : F[X]) :
    let a := (bezoutRun f h).1.first
    let p := a.rightCoeff
    let d := width a.remainder
    let input : Input F := ⟨[p.natDegree+1,d],polynomialCoefficients p ++ [a.remainder.leadingCoeff]⟩
    let out : Output F := if d=1 then
      ⟨[1],polynomialCoefficients (p*C a.remainder.leadingCoeff⁻¹)⟩ else ⟨[0],[]⟩
    ComputesWithWorkspace inverseScaleProgram input out (p.natDegree+2) 0 := by
  classical
  dsimp only
  let a := (bezoutRun f h).1.first
  let d := width a.remainder
  let p := a.rightCoeff
  let v := a.remainder.leadingCoeff
  change ComputesWithWorkspace inverseScaleProgram
    ⟨[p.natDegree+1,d],polynomialCoefficients p ++ [v]⟩
    (if d=1 then ⟨[1],polynomialCoefficients (p*C v⁻¹)⟩ else ⟨[0],[]⟩) (p.natDegree+2) 0
  have hv (h : d=1) : v≠0 :=
    leadingCoeff_ne_zero.mpr (by
      intro hz
      have hd0 : d=0 := by simp [d,width,hz]
      omega)
  have hrun := inverseScaleProgram_executes p.coeff v (p.natDegree+1) d hv
  dsimp only at hrun
  by_cases hd : d=1
  · have hdegree : (p*C v⁻¹).natDegree = p.natDegree := natDegree_mul_C (p:=p) (inv_ne_zero (hv hd))
    have hl : (List.ofFn (fun i : Fin (p.natDegree+1) ↦ p.coeff i*v⁻¹)) =
        polynomialCoefficients (p*C v⁻¹) := by
      apply List.ext_getElem
      · simp [polynomialCoefficients,hdegree]
      · intro i _ _
        simp only [polynomialCoefficients,List.getElem_ofFn,coeff_mul_C]
    simp only [hd,if_true,hl] at hrun
    simp only [hd,if_true]
    refine ⟨4*(p.natDegree+1)+10,p.natDegree+2,p.natDegree+2,hrun,le_rfl,?_⟩
    simp [polynomialCoefficients]
  · simp only [hd,if_false] at hrun
    simp only [hd,if_false]
    refine ⟨7,0,p.natDegree+2,hrun,Nat.zero_le _,?_⟩
    simp [polynomialCoefficients]


end DenseBezout


namespace LongRemainder

open DenseBezout

private def loopStart : ℕ := 6
private def subtractStart : ℕ := 13
private def trimStart : ℕ := 20
private def outputStart : ℕ := 25

/-- Dense polynomial remainder. The two arrays are packed in the field input and
the prefix of the dividend array is overwritten with successive remainders. -/
def denseRemainderBody : Program :=
  [.natConst 2 0, .natConst 3 1, .natAdd 4 0 2, .natAdd 5 4 1, .natAdd 6 5 3,
   .jump 20, .branchNatLt 0 1 25 7, .natSub 8 0 1, .natSub 9 0 3, .natSub 10 5 3,
   .fieldInv 5 10, .fieldMul 5 9 5, .natConst 7 0,
   .branchNatLt 7 1 14 20, .natAdd 9 8 7, .natAdd 10 4 7,
   .fieldMul 6 5 10, .fieldSub 9 9 6, .natAdd 7 7 3, .jump 13,
   .branchNatEq 0 2 6 21, .natSub 9 0 3, .branchFieldZero 9 23 6,
   .natSub 0 0 3, .jump 20]

/-- Repeated shifted subtraction and width normalization followed by output. -/
def denseRemainderProgram : Program :=
  denseRemainderBody ++ [.natAdd 1 4 2, .natConst 0 0, .halt]

private abbrev remainderSuffix : Program := [.natAdd 1 4 2, .natConst 0 0, .halt]

private noncomputable abbrev runCore {F : Type*} [Field F] (suffix : Program) (k : ℕ) (s : State F) :=
  (step (denseRemainderBody ++ suffix))^[k] s

private theorem runCore_split {F : Type*} [Field F] (suffix : Program) (a b : ℕ) (s : State F) :
    runCore suffix (a+b) s = runCore suffix b (runCore suffix a s) := by
  rw [Nat.add_comm]
  exact Function.iterate_add_apply ..

private structure Layout {F : Type*} (s : State F) (n m peak : ℕ) : Prop where
  running : s.status = .running
  one : s.naturals 1 = m
  two : s.naturals 2 = 0
  three : s.naturals 3 = 1
  four : s.naturals 4 = n
  five : s.naturals 5 = n+m
  six : s.naturals 6 = n+m+1
  minSpace : n+m ≤ s.fieldSpace
  maxSpace : s.fieldSpace ≤ peak
  capacity : n+m+2 ≤ peak

private structure Starts {F : Type*} [Field F] (s : State F)
    (a b : F[X]) (n m peak : ℕ) : Prop where
  pc : s.pc = loopStart
  layout : Layout s n m peak
  active : s.naturals 0 = width a
  active_le : width a ≤ n
  divisor_width : width b = m
  dividend : ∀ i < n, s.fields i = a.coeff i
  divisor : ∀ i < m, s.fields (n+i) = b.coeff i

private def trimValue {F : Type*} [Field F] (a b : F[X]) (c : F) (d k i : ℕ) :=
  if d ≤ i ∧ i < d+k then a.coeff i - c*b.coeff (i-d) else a.coeff i

private structure Subtracts {F : Type*} [Field F] (s : State F)
    (a b : F[X]) (c : F) (n m peak w d k : ℕ) : Prop where
  pc : s.pc = subtractStart
  layout : Layout s n m peak
  active : s.naturals 0 = w
  index : s.naturals 7 = k
  shift : s.naturals 8 = d
  ratio : s.fields (n+m) = c
  dividend : ∀ i<n, s.fields i = trimValue a b c d k i
  divisor : ∀ i<m, s.fields (n+i) = b.coeff i

private theorem begin_subtraction {F : Type*} [Field F] {s : State F}
    {a b : F[X]} {n m peak : ℕ} {suffix : Program} (h : Starts s a b n m peak) (hb : b ≠ 0)
    (go : m ≤ width a) :
    Subtracts (runCore suffix 7 s) a b (a.leadingCoeff / b.leadingCoeff)
      n m peak (width a) (width a-m) 0 ∧ (runCore suffix 7 s).fieldOps = s.fieldOps+2 := by
  classical
  let w := width a
  have hm : m = b.natDegree+1 := h.divisor_width.symm.trans (width_eq hb)
  have hw : 0 < w := by omega
  have ha : a ≠ 0 := width_pos.mp hw
  have wan : w = a.natDegree+1 := width_eq ha
  let u := runCore suffix 4 s
  have head : u.pc=10 ∧ u.naturals=Function.update (Function.update
    (Function.update s.naturals 8 (w-m)) 9 (w-1)) 10 (n+m-1) ∧
    u.status=s.status ∧ u.fields=s.fields ∧ u.fieldOps=s.fieldOps ∧
    u.fieldSpace=s.fieldSpace := by
    simp [u,runCore,Function.iterate_succ_apply,step,denseRemainderBody,loopStart,
      nextNat,h.pc,h.layout.running,h.active,h.layout.one,h.layout.three,h.layout.five,not_lt.mpr go,w]
  obtain ⟨up,un,us,uf,uo,uw⟩ := head
  have leadA : s.fields (w-1) = a.leadingCoeff := by
    rw [h.dividend _ (by have := h.active_le; omega)]
    rw [show w-1=a.natDegree by omega,coeff_natDegree]
  have leadB : s.fields (n+m-1) = b.leadingCoeff := by
    rw [show n+m-1=n+(m-1) by omega,h.divisor _ (by omega)]
    rw [show m-1=b.natDegree by omega,coeff_natDegree]
  have nonzero : b.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hb
  have noAlias1 : w-1 ≠ n+m := by have := h.active_le; omega
  have comp : runCore suffix 7 s = runCore suffix 3 u := runCore_split suffix 4 3 _
  rw [comp]
  have tail : (runCore suffix 3 u).pc = subtractStart ∧
      (runCore suffix 3 u).status = .running ∧
      (runCore suffix 3 u).naturals = Function.update u.naturals 7 0 ∧
      (runCore suffix 3 u).fields = Function.update s.fields (n+m) (a.leadingCoeff / b.leadingCoeff) ∧
      (runCore suffix 3 u).fieldOps=s.fieldOps+2 ∧
      (runCore suffix 3 u).fieldSpace = max s.fieldSpace (n+m+1) := by
    simp [runCore,Function.iterate_succ_apply,step,denseRemainderBody,subtractStart,nextNat,
      nextField,touch,up,un,us,uf,uo,uw,h.layout.running,h.layout.five,
      leadA,leadB,nonzero,Function.update_of_ne noAlias1,div_eq_mul_inv,Nat.add_assoc]
    have := h.active_le
    omega
  obtain ⟨tp,ts,tn,tf,to',tw⟩ := tail
  refine ⟨⟨tp,⟨ts,?_,?_,?_,?_,?_,?_,?_,?_,h.layout.capacity⟩,?_,?_,?_,?_,?_,?_⟩,to'⟩
  · simp [tn,un,h.layout.one]
  · simp [tn,un,h.layout.two]
  · simp [tn,un,h.layout.three]
  · simp [tn,un,h.layout.four]
  · simp [tn,un,h.layout.five]
  · simp [tn,un,h.layout.six]
  · rw [tw]; omega
  · have space := h.layout.maxSpace; have capacity := h.layout.capacity; rw [tw]; omega
  · simp [tn,un,h.active]
  · simp [tn]
  · simp [tn,un,w]
  · simp [tf]
  · intro j hj
    simp [tf,Function.update_of_ne (show j ≠ n+m by omega),h.dividend j hj,trimValue]
  · intro j hj
    simp [tf,Function.update_of_ne (show n+j ≠ n+m by omega),h.divisor j hj]

private theorem subtract_step {F : Type*} [Field F] {s : State F}
    {a b : F[X]} {c : F} {n m peak w d i : ℕ} {suffix : Program}
    (h : Subtracts s a b c n m peak w d i) (bounds : d+m ≤ n) (hi : i<m) :
    Subtracts (runCore suffix 7 s) a b c n m peak w d (i+1) ∧
      (runCore suffix 7 s).fieldOps = s.fieldOps+2 := by
  classical
  let t := runCore suffix 3 s
  have head : t.pc=16 ∧
      t.naturals=Function.update (Function.update s.naturals 9 (d+i)) 10 (n+i) ∧
      t.status=s.status ∧ t.fields=s.fields ∧ t.fieldOps=s.fieldOps ∧ t.fieldSpace=s.fieldSpace := by
    simp [t,runCore,Function.iterate_succ_apply,step,denseRemainderBody,subtractStart,
      nextNat,h.pc,h.layout.running,h.index,h.layout.one,h.shift,h.layout.four,hi]
  obtain ⟨tp,tn,ts,tf,to',tw⟩ := head
  let result := Function.update (Function.update s.fields (n+m+1) (c*b.coeff i))
      (d+i) (a.coeff (d+i)-c*b.coeff i)
  have he : s.fields (d+i) = a.coeff (d+i) := by
    rw [h.dividend _ (by omega)]
    simp [trimValue]
  have hiTmp : d+i ≠ n+m+1 := by omega
  have hs₁ : d+i+1 ≤ n+m+2 := by omega
  have hs₂ : n+i+1 ≤ n+m+2 := by omega
  have comp : runCore suffix 7 s = runCore suffix 4 t := runCore_split suffix 3 4 _
  rw [comp]
  have tail : (runCore suffix 4 t).pc = subtractStart ∧ (runCore suffix 4 t).status = .running ∧
      (runCore suffix 4 t).naturals = Function.update t.naturals 7 (i+1) ∧
      (runCore suffix 4 t).fields = result ∧ (runCore suffix 4 t).fieldOps = s.fieldOps+2 ∧
      (runCore suffix 4 t).fieldSpace = max s.fieldSpace (n+m+2) := by
    simp [runCore,Function.iterate_succ_apply,step,denseRemainderBody,subtractStart,nextNat,
      nextField,touch,tp,tn,ts,tf,to',tw,h.layout.running,h.layout.five,h.layout.six,h.layout.three,
      h.index,h.ratio,h.divisor i hi,result,he,Function.update_of_ne hiTmp,
      Nat.add_assoc]
    constructor
    · rw [Function.update_of_ne (show d+i ≠ n+(m+1) by omega),he]
    · rw [Nat.max_eq_left (show i+1 ≤ m+2 by omega),
        Nat.max_eq_left (show d+(i+1) ≤ n+(m+2) by omega)]
  obtain ⟨up,us,un,uf,uo,uw⟩ := tail
  refine ⟨⟨up,⟨us,?_,?_,?_,?_,?_,?_,?_,?_,h.layout.capacity⟩,?_,?_,?_,?_,?_,?_⟩,uo⟩
  · simp [un,tn,h.layout.one]
  · simp [un,tn,h.layout.two]
  · simp [un,tn,h.layout.three]
  · simp [un,tn,h.layout.four]
  · simp [un,tn,h.layout.five]
  · simp [un,tn,h.layout.six]
  · rw [uw]; omega
  · have space := h.layout.maxSpace; have capacity := h.layout.capacity; rw [uw]; omega
  · simp [un,tn,h.active]
  · simp [un]
  · simp [un,tn,h.shift]
  · simp [uf,result,Function.update_of_ne (show n+m ≠ d+i by omega),h.ratio]
  · intro j hj
    by_cases hd : j = d+i
    · subst j
      simp [uf,result,trimValue]
    · have htmp : j ≠ n+m+1 := by omega
      have he : (d≤j ∧ j<d+(i+1)) ↔ (d≤j ∧ j<d+i) := by omega
      simp only [uf,result,Function.update_of_ne hd,Function.update_of_ne htmp,h.dividend j hj,
        trimValue,he]
  · intro j hj
    simp [uf,result,Function.update_of_ne (show n+j ≠ d+i by omega),
      Function.update_of_ne (show n+j ≠ n+m+1 by omega),h.divisor j hj]

private theorem subtract_complete {F : Type*} [Field F] {a b : F[X]} {c : F}
    {n m peak w d : ℕ} {suffix : Program} (bounds : d+m ≤ n) (k : ℕ) (s : State F) (i : ℕ)
    (rest : i+k=m) (h : Subtracts s a b c n m peak w d i) :
    Subtracts (runCore suffix (7*k) s) a b c n m peak w d m ∧
      (runCore suffix (7*k) s).fieldOps = s.fieldOps+2*k := by
  induction k generalizing s i with
  | zero =>
    have eq : i=m := by omega
    subst i
    change Subtracts s a b c n m peak w d m ∧ s.fieldOps=s.fieldOps
    exact ⟨h,rfl⟩
  | succ k ih =>
    have hi : i<m := by omega
    obtain ⟨u,cost⟩ := subtract_step h bounds hi
    rw [show 7*(k+1) = 7+7*k by omega,runCore_split suffix]
    obtain ⟨v,cost'⟩ := ih (runCore suffix 7 s) (i+1) (by omega) u
    exact ⟨v,by omega⟩

private theorem trimValue_coeff {F : Type*} [Field F] (a b : F[X])
    (c : F) (d j : ℕ) :
    trimValue a b c d (width b) j = (a-monomial d c*b).coeff j := by
  rw [coeff_sub,← C_mul_X_pow_eq_monomial,mul_assoc,coeff_C_mul,coeff_X_pow_mul']
  by_cases hd : d≤j
  · by_cases hj : j<d+width b
    · simp [hd,hj,trimValue]
    · have z : b.coeff (j-d) = 0 := coeff_when_past b _ (by omega)
      simp [hd,hj,z,trimValue]
  · simp [hd,trimValue]

private theorem to_trim {F : Type*} [Field F] {s : State F}
    {a b : F[X]} {c : F} {n m peak w d : ℕ} {suffix : Program}
    (h : Subtracts s a b c n m peak w d m) (hm : width b = m) :
    (runCore suffix 1 s).pc = trimStart ∧ Layout (runCore suffix 1 s) n m peak ∧
      (runCore suffix 1 s).naturals 0 = w ∧
      (∀ i<n, (runCore suffix 1 s).fields i = (a-monomial d c*b).coeff i) ∧
      (∀ i<m, (runCore suffix 1 s).fields (n+i) = b.coeff i) ∧
      (runCore suffix 1 s).fieldOps=s.fieldOps := by
  simp only [runCore,Function.iterate_one,step,h.pc,subtractStart,trimStart,denseRemainderBody,List.cons_append,List.nil_append,
    h.layout.running,List.getElem?_cons_succ,List.getElem?_cons_zero,h.index,h.layout.one,lt_self_iff_false,
    if_false,show ¬ Status.running ≠ Status.running by simp]
  exact ⟨True.intro,⟨rfl,h.layout.one,h.layout.two,h.layout.three,h.layout.four,
      h.layout.five,h.layout.six,h.layout.minSpace,h.layout.maxSpace,h.layout.capacity⟩,h.active,
    fun i hi => (h.dividend i hi).trans (by rw [← hm];exact trimValue_coeff a b c d i),
    h.divisor,by trivial⟩


private theorem trim_width {F : Type*} [Field F] {a b : F[X]} {n m peak : ℕ} {suffix : Program}
    (k : ℕ) (s : State F) (pc : s.pc=trimStart) (layout : Layout s n m peak)
    (active : s.naturals 0 = k) (hw : width a ≤ k) (hn : k ≤ n)
    (hm : width b=m) (dividend : ∀ i<n, s.fields i=a.coeff i)
    (divisor : ∀ i<m, s.fields (n+i)=b.coeff i) :
    ∃ fuel, Starts (runCore suffix fuel s) a b n m peak ∧
      (runCore suffix fuel s).fieldOps ≤ s.fieldOps+(k-width a)+1 := by
  classical
  induction k generalizing s with
  | zero =>
    have wzero : width a=0 := Nat.eq_zero_of_le_zero hw
    let u := runCore suffix 1 s
    have h : u.pc=loopStart ∧ u.status=s.status ∧ u.naturals=s.naturals ∧
        u.fields=s.fields ∧ u.fieldSpace=s.fieldSpace ∧ u.fieldOps=s.fieldOps := by
      simp [u,runCore,step,denseRemainderBody,trimStart,loopStart,pc,layout.running,active,layout.two]
    obtain ⟨up,us,ur,uf,uw,uo⟩ := h
    refine ⟨1,?_⟩
    change Starts u a b n m peak ∧ u.fieldOps ≤ _
    refine ⟨⟨up,⟨us.trans layout.running,?_,?_,?_,?_,?_,?_,?_,?_,layout.capacity⟩,?_,?_,hm,?_,?_⟩,?_⟩
    · simpa [ur] using layout.one
    · simpa [ur] using layout.two
    · simpa [ur] using layout.three
    · simpa [ur] using layout.four
    · simpa [ur] using layout.five
    · simpa [ur] using layout.six
    · simpa [uw] using layout.minSpace
    · simpa [uw] using layout.maxSpace
    · rw [ur,active,wzero]
    · omega
    · simpa [uf] using dividend
    · simpa [uf] using divisor
    · rw [uo];omega
  | succ k ih =>
    let t := runCore suffix 2 s
    have small : k < n := by omega
    have hs : k+1 ≤ s.fieldSpace := by have := layout.minSpace;omega
    have h : t.pc=22 ∧ t.status=s.status ∧ t.naturals=Function.update s.naturals 9 k ∧
        t.fields=s.fields ∧ t.fieldSpace=s.fieldSpace ∧ t.fieldOps=s.fieldOps := by
      simp [t,runCore,Function.iterate_succ_apply,step,denseRemainderBody,trimStart,
        nextNat,pc,layout.running,active,layout.two,layout.three]
    obtain ⟨tp,ts,tr,tf,tw,to'⟩ := h
    have eqcoeff := dividend k small
    by_cases hw' : width a = k+1
    · have ha : a ≠ 0 := width_pos.mp (by omega)
      have hdeg : a.natDegree=k := by rw [width_eq ha] at hw';omega
      have nz : a.coeff k ≠ 0 := by rw [← hdeg]; exact leadingCoeff_ne_zero.mpr ha
      let u := runCore suffix 1 t
      have hu : u.pc=loopStart ∧ u.status=.running ∧ u.naturals=t.naturals ∧
          u.fields=s.fields ∧ u.fieldSpace=s.fieldSpace ∧ u.fieldOps=s.fieldOps+1 := by
        simp [u,runCore,step,denseRemainderBody,touch,loopStart,tp,ts,tr,tf,tw,to',
          layout.running,eqcoeff,nz,Nat.max_eq_left hs]
      obtain ⟨up,us,ur,uf,uw,uo⟩ := hu
      refine ⟨2+1,?_⟩
      rw [runCore_split suffix]
      change Starts u a b n m peak ∧ u.fieldOps ≤ _
      refine ⟨⟨up,⟨us,?_,?_,?_,?_,?_,?_,?_,?_,layout.capacity⟩,?_,?_,hm,?_,?_⟩,?_⟩
      · simpa [ur,tr] using layout.one
      · simpa [ur,tr] using layout.two
      · simpa [ur,tr] using layout.three
      · simpa [ur,tr] using layout.four
      · simpa [ur,tr] using layout.five
      · simpa [ur,tr] using layout.six
      · simpa [uw] using layout.minSpace
      · simpa [uw] using layout.maxSpace
      · simp [ur,tr,active,hw']
      · omega
      · simpa [uf] using dividend
      · simpa [uf] using divisor
      · rw [uo];omega
    · have hbelow : width a ≤ k := by omega
      have zero := coeff_when_past a k hbelow
      let u := runCore suffix 3 t
      have hu : u.pc=trimStart ∧ u.status=.running ∧
          u.naturals=Function.update t.naturals 0 k ∧
          u.fields=s.fields ∧ u.fieldSpace=s.fieldSpace ∧ u.fieldOps=s.fieldOps+1 := by
        simp [u,runCore,Function.iterate_succ_apply,step,denseRemainderBody,nextNat,touch,trimStart,
          tp,ts,tr,tf,tw,to',layout.running,eqcoeff,zero,Nat.max_eq_left hs,active,layout.three]
      obtain ⟨up,us,ur,uf,uw,uo⟩ := hu
      have lu : Layout u n m peak := ⟨us,
        by simpa [ur,tr] using layout.one,
        by simpa [ur,tr] using layout.two,
        by simpa [ur,tr] using layout.three,
        by simpa [ur,tr] using layout.four,
        by simpa [ur,tr] using layout.five,
        by simpa [ur,tr] using layout.six,
        by simpa [uw] using layout.minSpace,
        by simpa [uw] using layout.maxSpace,layout.capacity⟩
      obtain ⟨fuel,post,ops⟩ := ih u up lu (by simp [ur]) hbelow (by omega)
        (by simpa [uf] using dividend) (by simpa [uf] using divisor)
      refine ⟨(2+3)+fuel,?_⟩
      rw [runCore_split suffix,runCore_split suffix 2 3]
      change Starts (runCore suffix fuel u) a b n m peak ∧
        (runCore suffix fuel u).fieldOps ≤ s.fieldOps+(k+1-width a)+1
      exact ⟨post,by rw [uo] at ops; omega⟩


private theorem pass {F : Type*} [Field F] {s : State F}
    {a b : F[X]} {n m peak : ℕ} {suffix : Program} (h : Starts s a b n m peak) (hb : b ≠ 0)
    (go : m ≤ width a) :
    let r := a-quotientTerm a b*b
    ∃ fuel, Starts (runCore suffix fuel s) r b n m peak ∧ width r<width a ∧
      (runCore suffix fuel s).fieldOps ≤ s.fieldOps+(2*m+3)+(width a-width r) := by
  have ha : a ≠ 0 := width_pos.mp ((width_pos.mpr hb : 0<width b).trans_le (by rwa [h.divisor_width]))
  let d := width a-m
  let c := a.leadingCoeff/b.leadingCoeff
  let r := a-quotientTerm a b*b
  have shift : d=a.natDegree-b.natDegree := by
    dsimp [d]; rw [width_eq ha,← h.divisor_width,width_eq hb];omega
  have coeffs : a-monomial d c*b=r := by simp [r,quotientTerm,shift,c]
  have drops : width r < width a := cancel_drops hb (by rwa [h.divisor_width])
  have bound : d+m ≤ n := by dsimp [d]; have := h.active_le; omega
  let u := runCore suffix 7 s
  obtain ⟨sub,ops₁⟩ := begin_subtraction h hb go
  let v := runCore suffix (7*m) u
  obtain ⟨finished,ops₂⟩ := subtract_complete bound m u 0 (by simp) sub
  let t := runCore suffix 1 v
  obtain ⟨pc,lay,w,A,B,ops₃⟩ := to_trim finished h.divisor_width
  rw [coeffs] at A
  obtain ⟨fuel,post,ops₄⟩ := trim_width (width a) t pc lay w drops.le
    h.active_le h.divisor_width A B
  refine ⟨7+(7*m+(1+fuel)),?_⟩
  rw [runCore_split suffix 7,runCore_split suffix (7*m),runCore_split suffix 1]
  change Starts (runCore suffix fuel t) r b n m peak ∧ width r<width a ∧
    (runCore suffix fuel t).fieldOps ≤ s.fieldOps+(2*m+3)+(width a-width r)
  change u.fieldOps=s.fieldOps+2 at ops₁
  change v.fieldOps=u.fieldOps+2*m at ops₂
  change t.fieldOps=v.fieldOps at ops₃
  exact ⟨post,drops,by omega⟩

private theorem remainder_width_le {F : Type*} [Field F] (a b : F[X]) (hb : b ≠ 0) :
    width (a % b) ≤ width a := by
  by_cases small : width a < width b
  · rw [(mod_eq_self_iff hb).mpr (width_lt_iff.mp small)]
  · exact (width_lt_iff.mpr (degree_mod_lt a hb)).le.trans (not_lt.mp small)

private theorem remainder_loop {F : Type*} [Field F] (w : ℕ)
    {s : State F} {a b : F[X]} {n m peak : ℕ} {suffix : Program}
    (h : Starts s a b n m peak) (hb : b ≠ 0) (hw : width a = w) :
    ∃ fuel, Starts (runCore suffix fuel s) (a%b) b n m peak ∧ width (a%b)<m ∧
      (runCore suffix fuel s).fieldOps ≤ s.fieldOps+(2*m+3)*(w+1-m)+(w-width (a%b)) := by
  induction w using Nat.strong_induction_on generalizing s a with
  | h w ih =>
    by_cases small : w<m
    · have rem : a%b=a := (mod_eq_self_iff hb).mpr (width_lt_iff.mp (by rwa [hw,h.divisor_width]))
      rw [rem]
      refine ⟨0,?_,by omega,?_⟩
      · exact h
      · change s.fieldOps ≤ s.fieldOps+_+_
        omega
    · have large : m≤width a := by omega
      let r := a - quotientTerm a b*b
      obtain ⟨k,hs,lt,upper⟩ := pass h hb large
      have lt' : width r < w := by rwa [← hw]
      have eqMod : a%b=r%b := mod_eq_of_dvd_sub (show b∣a-r from
        ⟨quotientTerm a b,by dsimp [r]; ring⟩)
      obtain ⟨j,run,hr,limit⟩ := ih (width r) lt' hs rfl
      refine ⟨k+j,?_⟩
      rw [runCore_split suffix,eqMod]
      refine ⟨run,hr,?_⟩
      have slots : (width r+1-m)+1 ≤ w+1-m := by omega
      have space := Nat.mul_le_mul_left (2*m+3) slots
      rw [Nat.mul_add,Nat.mul_one] at space
      change (runCore suffix j (runCore suffix k s)).fieldOps ≤ s.fieldOps+(2*m+3)*(w+1-m)+(w-width (r%b))
      change (runCore suffix k s).fieldOps ≤ s.fieldOps+(2*m+3)+(width a-width r) at upper
      change (runCore suffix j (runCore suffix k s)).fieldOps ≤ (runCore suffix k s).fieldOps+
        (2*m+3)*(width r+1-m)+(width r-width (r%b)) at limit
      have := remainder_width_le r b hb
      omega

private noncomputable abbrev runStep {F : Type*} [Field F] (k : ℕ) (s : State F) :=
  runCore remainderSuffix k s

private theorem runStep_split {F : Type*} [Field F] (a b : ℕ) (s : State F) :
    runStep (a+b) s = runStep b (runStep a s) := runCore_split remainderSuffix a b s

private theorem halt_remainder {F : Type*} [Field F] {s : State F}
    {a b : F[X]} {n m peak : ℕ} (h : Starts s a b n m peak)
    (small : width a<m) :
    let t := runStep 4 s
    t.status=.done ∧ readOutput t = ⟨[],List.ofFn (fun i : Fin n ↦ a.coeff i)⟩ ∧
      t.fieldOps=s.fieldOps ∧ t.fieldSpace=s.fieldSpace := by
  classical
  let t := runStep 4 s
  have ht : t.status=.done ∧ t.naturals 0=0 ∧ t.naturals 1=n ∧
      t.fields=s.fields ∧ t.fieldOps=s.fieldOps ∧ t.fieldSpace=s.fieldSpace := by
    simp [t,runStep,runCore,remainderSuffix,denseRemainderBody,Function.iterate_succ_apply,step,denseRemainderProgram,loopStart,outputStart,
      nextNat,h.pc,h.layout.running,h.active,h.layout.one,h.layout.two,h.layout.four,small,
      Nat.max_eq_left (h.layout.minSpace.trans' (Nat.le_add_right n m))]
  obtain ⟨hs,h0,h1,hf,ho,hw⟩ := ht
  refine ⟨hs,?_,ho,hw⟩
  unfold readOutput
  rw [h0,h1]
  simp only [List.ofFn_zero,Output.mk.injEq,true_and]
  congr 1
  funext i
  rw [hf,h.dividend _ i.isLt]

private theorem run_from_initial {F : Type*} [Field F] (I : Input F) (fuel : ℕ) :
    run denseRemainderProgram I fuel = runStep fuel (initial I) := by
  induction fuel with
  | zero => rfl
  | succ k ih => rw [run,ih];exact (Function.iterate_succ_apply' ..).symm

/-- The dense arrays are in one real FieldRAM state for the entire remainder
calculation. The result is padded to the input dividend length; padding of
the dividend is allowed. With divisor width m, every leading cancellation
charges two scalar operations, a subtraction per coefficient, and width tests. -/
theorem denseRemainderProgram_executes {F : Type*} [Field F]
    (a b : F[X]) (hb : b ≠ 0) (n : ℕ) (hn : width a ≤ n) :
    let m := width b
    let input : Input F := ⟨[n,m],(List.ofFn (fun i : Fin n ↦ a.coeff i)) ++
      List.ofFn (fun i : Fin m ↦ b.coeff i)⟩
    let output : Output F := ⟨[],List.ofFn (fun i : Fin n ↦ (a%b).coeff i)⟩
    ComputesWithWorkspace denseRemainderProgram input output
      ((2*m+3)*(width a+1-m)+n+1) 2 := by
  classical
  let m := width b
  let A := List.ofFn (fun i : Fin n ↦ a.coeff i)
  let B := List.ofFn (fun i : Fin m ↦ b.coeff i)
  let I : Input F := ⟨[n,m], A++B⟩
  let s := initial I
  let t := runStep 6 s
  have fields : I.fields.length=n+m := by simp [I,A,B]
  have head : t.pc=trimStart ∧ Layout t n m (n+m+2) ∧ t.naturals 0=n ∧
      t.fields=s.fields ∧ t.fieldOps=0 := by
    simp [t,runStep,runCore,remainderSuffix,denseRemainderBody,Function.iterate_succ_apply,step,denseRemainderProgram,trimStart,
      nextNat,s,initial,I,A,B,runCore,remainderSuffix,denseRemainderBody]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,le_rfl,by change n+m ≤ n+m+2; omega,le_rfl⟩
  obtain ⟨pc,layout,active,unchanged,cost⟩ := head
  have ad (i : ℕ) (hi : i<n) : t.fields i=a.coeff i := by
    rw [unchanged]
    have a_len : i<A.length := by simpa [A] using hi
    simp [s,initial,I,List.getElem?_append_left a_len,A,List.getElem?_ofFn,hi]
  have bd (i : ℕ) (hi : i<m) : t.fields (n+i)=b.coeff i := by
    rw [unchanged]
    have a_end : A.length ≤ n+i := by simp [A]
    simp [s,initial,I,List.getElem?_append_right a_end,A,B,List.getElem?_ofFn,hi]
  obtain ⟨k,starts,scanCost⟩  := trim_width (suffix:=remainderSuffix) n t pc layout active hn le_rfl rfl ad bd
  obtain ⟨j,rem,small,budget⟩ := remainder_loop (suffix:=remainderSuffix) (width a) starts hb rfl
  obtain ⟨hs,hout,hops,hspace⟩ := halt_remainder rem small
  let z := runStep j (runStep k t)
  let u := runStep 4 z
  refine ⟨6+(k+(j+4)),u.fieldOps,u.fieldSpace,?_,?_,?_⟩
  · change Executes _ I _ _ _ _
    unfold Executes
    rw [run_from_initial,runStep_split 6,runStep_split k,runStep_split j]
    exact ⟨hs,hout,rfl,rfl⟩
  · change u.fieldOps ≤ (2*m+3)*(width a+1-m)+n+1
    rw [show u.fieldOps=z.fieldOps from hops]
    change z.fieldOps ≤ (runStep k t).fieldOps+(2*m+3)*(width a+1-m)+(width a-width (a%b)) at budget
    change (runStep k t).fieldOps ≤ t.fieldOps+(n-width a)+1 at scanCost
    change t.fieldOps=0 at cost
    omega
  · change u.fieldSpace ≤ I.fields.length+2
    rw [show u.fieldSpace=z.fieldSpace from hspace,fields]
    exact rem.layout.maxSpace

private theorem decode_prefix {F : Type*} [Field F] (p : F[X]) (n : ℕ)
    (h : width p ≤ n) :
    polynomialOfList (List.ofFn (fun i : Fin n ↦ p.coeff i)) = p := by
  ext j
  unfold polynomialOfList
  simp only [List.length_ofFn, finsetSum_coeff, coeff_monomial,Finset.sum_ite_eq',
    Finset.mem_range,List.getElem?_ofFn]
  split_ifs with hj
  · simp
  · exact (coeff_when_past p j (by omega)).symm

/-- The standard two-polynomial encoding computes the actual remainder in
linear space, using the usual rectangle of long-division coefficient updates. -/
theorem denseRemainderProgram_computes {F : Type*} [Field F]
    (a b : F[X]) (hb : b ≠ 0) :
    ∃ out : Output F, polynomialOfList out.fields = a%b ∧ out.naturals = [] ∧
      ComputesWithWorkspace denseRemainderProgram (polynomialInput [] [a,b]) out
        ((2*(b.natDegree+1)+3)*(a.natDegree+1+1-(b.natDegree+1))+a.natDegree+1+1) 2 := by
  classical
  let n := a.natDegree+1
  have ha : width a ≤ n := by by_cases h : a=0 <;> simp_all [width,n]
  have remWidth : width (a%b) ≤ n := by
    by_cases c : width a<width b
    · rw [(mod_eq_self_iff hb).mpr (width_lt_iff.mp c)]; exact ha
    · exact (width_lt_iff.mpr (degree_mod_lt a hb)).le.trans ((not_lt.mp c).trans ha)
  let out : Output F := ⟨[],List.ofFn (fun i : Fin n ↦ (a%b).coeff i)⟩
  refine ⟨out,decode_prefix _ _ remWidth,rfl,?_⟩
  obtain ⟨fuel,ops,space,run,budget,workspace⟩ := denseRemainderProgram_executes a b hb n ha
  refine ⟨fuel,ops,space,?_,?_,?_⟩
  · simpa [polynomialInput,polynomialCoefficients,width_eq hb,n,out] using run
  · rw [width_eq hb] at budget
    change ops ≤ (2*(b.natDegree+1)+3)*(n+1-(b.natDegree+1))+n+1
    apply budget.trans
    have J : width a+1-(b.natDegree+1) ≤ n+1-(b.natDegree+1) := by omega
    have K := Nat.mul_le_mul_left (2*(b.natDegree+1)+3) J
    omega
  · simpa [polynomialInput,polynomialCoefficients,width_eq hb,n] using workspace


/-- The Euclidean driver uses this suffix after a complete remainder
calculation. It exchanges the dense rows, including explicit padding on the
new dividend, and loops until the new divisor has no active coefficients. -/
def gcdSuffix : Program :=
  [.natConst 7 0, .natAdd 11 4 4,
   .branchNatLt 7 4 28 38, .natAdd 10 4 7, .fieldMove 11 7,
   .branchNatLt 7 1 31 33, .fieldMove 7 10, .jump 35, .fieldConst 7 0, .jump 35,
   .fieldMove 10 11, .natAdd 7 7 3, .jump 27,
   .natAdd 12 0 2, .natAdd 0 1 2, .natAdd 1 12 2, .natAdd 5 4 1, .natAdd 6 5 3,
   .branchNatEq 1 2 44 6, .natAdd 1 4 2, .natConst 0 0, .halt]

/-- A single finite dense Euclidean program with two banks of equal capacity.
The divisor starts as a nonzero polynomial; later zero divisors signal exit. -/
def denseGcdProgram : Program := denseRemainderBody ++ gcdSuffix

private noncomputable abbrev gcdStep {F : Type*} [Field F] (k : ℕ) (s : State F) :=
  runCore gcdSuffix k s

private theorem gcdStep_split {F : Type*} [Field F] (a b : ℕ) (s : State F) :
    gcdStep (a+b) s = gcdStep b (gcdStep a s) := runCore_split gcdSuffix a b s

private structure SwapState {F : Type*} [Field F] (s : State F)
    (a b : F[X]) (n i : ℕ) : Prop where
  pc : s.pc = 27
  layout : Layout s n (width b) (2*n+2)
  active : s.naturals 0 = width a
  index : s.naturals 7 = i
  scratch : s.naturals 11 = 2*n
  left : ∀ j < n, s.fields j = if j < i then b.coeff j else a.coeff j
  rightBefore : ∀ j < i, s.fields (n+j) = a.coeff j
  rightAfter : ∀ j, i≤j → j < width b → s.fields (n+j) = b.coeff j

set_option maxHeartbeats 2200000 in
private theorem swap_section {F : Type*} [Field F] {s : State F}
    {a b : F[X]} {n i : ℕ}
    (h : SwapState s a b n i) (hb : width b ≤ n) (hi : i<n) :
    SwapState (gcdStep 9 s) a b n (i+1) ∧ (gcdStep 9 s).fieldOps = s.fieldOps := by
  classical
  let t := gcdStep 3 s
  let f := Function.update s.fields (2*n) (a.coeff i)
  have ha := h.left i hi
  simp only [lt_irrefl,if_false] at ha
  have loc : s.naturals 4+s.naturals 4 = 2*n := by rw [h.layout.four]; omega
  have first : t.pc=30 ∧ t.status=.running ∧
      t.naturals=Function.update s.naturals 10 (n+i) ∧ t.fields=f ∧
      t.fieldOps=s.fieldOps ∧ t.fieldSpace = max s.fieldSpace (2*n+1) := by
    simp [t,gcdStep,runCore,Function.iterate_succ_apply,step,denseRemainderBody,gcdSuffix,
      nextNat,nextField,touch,h.pc,h.layout.running,h.layout.four,h.index,h.scratch,hi,f,ha]
    omega
  obtain ⟨tp,ts,tr,tf,tc,tm⟩ := first
  let u := gcdStep 3 t
  let g := Function.update f i (b.coeff i)
  have mid : u.pc=35 ∧ u.status=.running ∧ u.naturals=t.naturals ∧ u.fields=g ∧
      u.fieldSpace=t.fieldSpace ∧ u.fieldOps=t.fieldOps := by
    by_cases c : i<width b
    · have live : f (n+i) = b.coeff i := by
        dsimp [f]
        rw [Function.update_of_ne (by omega : n+i ≠ 2*n)]
        exact h.rightAfter i le_rfl c
      have bound : max (i+1) (n+i+1) ≤ t.fieldSpace := by
        rw [tm]
        omega
      simp [u,gcdStep,runCore,Function.iterate_succ_apply,step,denseRemainderBody,gcdSuffix,
        nextField,touch,tp,ts,tr,tf,h.index,h.layout.one,c,g,live,Nat.max_eq_left bound]
      omega
    · have zero : b.coeff i = 0 := coeff_when_past b i (by omega)
      have bound : i+1 ≤ t.fieldSpace := by rw [tm];omega
      simp [u,gcdStep,runCore,Function.iterate_succ_apply,step,denseRemainderBody,gcdSuffix,
        nextField,touch,tp,ts,tr,tf,h.index,h.layout.one,c,g,zero,Nat.max_eq_left bound]
  obtain ⟨up,us,ur,uf,um,uc⟩ := mid
  let v := gcdStep 3 u
  let y := Function.update g (n+i) (a.coeff i)
  have scratch : g (2*n) = a.coeff i := by
    simp [g,f,Function.update_of_ne (by omega : 2*n ≠ i)]
  have bounds : max (n+i+1) (2*n+1) ≤ u.fieldSpace := by
    rw [um,tm]
    omega
  have last : v.pc=27 ∧ v.status=.running ∧
      v.naturals = Function.update u.naturals 7 (i+1) ∧ v.fields=y ∧
      v.fieldSpace=u.fieldSpace ∧ v.fieldOps=u.fieldOps := by
    simp [v,gcdStep,runCore,Function.iterate_succ_apply,step,denseRemainderBody,gcdSuffix,
      nextNat,nextField,touch,up,us,ur,tr,uf,h.index,h.scratch,h.layout.three,scratch,
      y,Nat.max_eq_left bounds]
    simp [max_le_iff] at bounds
    omega
  obtain ⟨vp,vs,vr,vf,vm,vc⟩ := last
  rw [show gcdStep 9 s = v from by
    change runCore gcdSuffix ((3+3)+3) s = v
    rw [runCore_split gcdSuffix (3+3) 3,runCore_split gcdSuffix 3 3]]
  refine ⟨⟨vp,⟨vs,?_,?_,?_,?_,?_,?_,?_,?_,h.layout.capacity⟩,?_,?_,?_,?_,?_,?_⟩,vc.trans (uc.trans tc)⟩
  · simp [vr,ur,tr,h.layout.one]
  · simp [vr,ur,tr,h.layout.two]
  · simp [vr,ur,tr,h.layout.three]
  · simp [vr,ur,tr,h.layout.four]
  · simp [vr,ur,tr,h.layout.five]
  · simp [vr,ur,tr,h.layout.six]
  · rw [vm,um,tm]; have := h.layout.minSpace;omega
  · rw [vm,um,tm]; have := h.layout.maxSpace;omega
  · simp [vr,ur,tr,h.active]
  · simp [vr]
  · simp [vr,ur,tr,h.scratch]
  · intro j hj
    have hOne : j ≠ n+i := by omega
    have hTwo : j ≠ 2*n := by omega
    by_cases e : j=i
    · subst j; simp [vf,y,g,Function.update_of_ne hOne]
    · have c : j < i+1 ↔ j < i := by omega
      simp [vf,y,g,f,Function.update_of_ne hOne,Function.update_of_ne hTwo,
        Function.update_of_ne e,h.left j hj,c]
  · intro j hj
    by_cases e : j=i
    · subst j; simp [vf,y]
    · have hOne : n+j ≠ n+i := by omega
      have hTwo : n+j ≠ 2*n := by omega
      have hThree : n+j ≠ i := by omega
      simp [vf,y,g,f,Function.update_of_ne hOne,Function.update_of_ne hTwo,
        Function.update_of_ne hThree,h.rightBefore j (by omega)]
  · intro j low high
    have hOne : n+j ≠ n+i := by omega
    have hTwo : n+j ≠ 2*n := by omega
    have hThree : n+j ≠ i := by omega
    simp [vf,y,g,f,Function.update_of_ne hOne,Function.update_of_ne hTwo,
      Function.update_of_ne hThree,h.rightAfter j (by omega) high]

private theorem swap_full {F : Type*} [Field F] {a b : F[X]} {n : ℕ}
    (left : ℕ) (s : State F) (i : ℕ) (eq : i+left=n)
    (h : SwapState s a b n i) (hb : width b ≤ n) :
    SwapState (gcdStep (9*left) s) a b n n ∧
      (gcdStep (9*left) s).fieldOps=s.fieldOps := by
  induction left generalizing s i with
  | zero =>
    have e : i=n := by omega
    subst i
    change SwapState s a b n n ∧ s.fieldOps=s.fieldOps
    exact ⟨h,rfl⟩
  | succ l ih =>
    have hi : i<n := by omega
    obtain ⟨u,cost⟩ := swap_section h hb hi
    rw [show 9*(l+1)=9+9*l by omega,gcdStep_split]
    obtain ⟨out,ops⟩ := ih (gcdStep 9 s) (i+1) (by omega) u
    exact ⟨out,ops.trans cost⟩

private structure Exchanged {F : Type*} [Field F] (s : State F)
    (a b : F[X]) (n : ℕ) : Prop where
  pc : s.pc = if width a=0 then 44 else loopStart
  layout : Layout s n (width a) (2*n+2)
  active : s.naturals 0 = width b
  left : ∀ j<n, s.fields j = b.coeff j
  right : ∀ j<n, s.fields (n+j) = a.coeff j

set_option maxHeartbeats 2200000 in
private theorem exchange {F : Type*} [Field F] {s : State F}
    {a b : F[X]} {n : ℕ} (h : Starts s a b n (width b) (2*n+2))
    (small : width a<width b) (hb : width b ≤ n) :
    Exchanged (gcdStep (3+(9*n+7)) s) a b n ∧
      (gcdStep (3+(9*n+7)) s).fieldOps=s.fieldOps := by
  classical
  let t := gcdStep 3 s
  have sum : n+n=2*n := by omega
  have head : t.pc=27 ∧ t.naturals=Function.update (Function.update s.naturals 7 0) 11 (2*n) ∧
      t.status=.running ∧ t.fields=s.fields ∧ t.fieldOps=s.fieldOps ∧
      t.fieldSpace=s.fieldSpace := by
    simp [t,gcdStep,runCore,Function.iterate_succ_apply,step,denseRemainderBody,gcdSuffix,
      loopStart,nextNat,h.pc,h.layout.running,h.active,h.layout.one,h.layout.four,small,sum]
  obtain ⟨tp,tr,ts,tf,tc,tw⟩ := head
  have first : SwapState t a b n 0 := by
    refine ⟨tp,⟨ts,?_,?_,?_,?_,?_,?_,?_,?_,h.layout.capacity⟩,?_,?_,?_,?_,?_,?_⟩
    · simp [tr,h.layout.one]
    · simp [tr,h.layout.two]
    · simp [tr,h.layout.three]
    · simp [tr,h.layout.four]
    · simp [tr,h.layout.five]
    · simp [tr,h.layout.six]
    · simpa [tw] using h.layout.minSpace
    · simpa [tw] using h.layout.maxSpace
    · simp [tr,h.active]
    · simp [tr]
    · simp [tr]
    · intro j hj; simp [tf,h.dividend j hj]
    · omega
    · intro j _ less; exact (congrFun tf (n+j)).trans (h.divisor j less)
  let u := gcdStep (9*n) t
  obtain ⟨out,ops⟩ := swap_full n t 0 (by simp) first hb
  change SwapState u a b n n at out
  change u.fieldOps=t.fieldOps at ops
  let v := gcdStep 7 u
  have tail : v.pc=(if width a=0 then 44 else loopStart) ∧ v.status=.running ∧
      v.naturals 0=width b ∧ v.naturals 1=width a ∧ v.naturals 2=0 ∧
      v.naturals 3=1 ∧ v.naturals 4=n ∧ v.naturals 5=n+width a ∧
      v.naturals 6=n+width a+1 ∧ v.fields=u.fields ∧ v.fieldOps=u.fieldOps ∧
      v.fieldSpace=u.fieldSpace := by
    simp [v,gcdStep,runCore,Function.iterate_succ_apply,step,denseRemainderBody,gcdSuffix,
      nextNat,loopStart,out.pc,out.index,out.active,out.layout.running,out.layout.one,
      out.layout.two,out.layout.three,out.layout.four]
  obtain ⟨vp,vs,v0,v1,v2,v3,v4,v5,v6,vf,vo,vw⟩ := tail
  rw [gcdStep_split 3,gcdStep_split (9*n)]
  change Exchanged v a b n ∧ v.fieldOps=s.fieldOps
  refine ⟨⟨vp,⟨vs,v1,v2,v3,v4,v5,v6,?_,?_,?_⟩,v0,?_,?_⟩,vo.trans (ops.trans tc)⟩
  · rw [vw];have := out.layout.minSpace;omega
  · exact vw.le.trans out.layout.maxSpace
  · omega
  · intro j hj
    rw [vf,out.left j hj,if_pos hj]
  · intro j hj; rw [vf,out.rightBefore j hj]

/-- This orientation of the Euclidean recursion repeatedly replaces
the first argument by a remainder modulo the second. -/
noncomputable def packedGcd {F : Type*} [Field F] (a b : F[X]) : F[X] := by
  classical
  exact EuclideanDomain.gcd b a

private theorem packedGcd_rec {F : Type*} [Field F] (a b : F[X]) (hb : b ≠ 0) :
    packedGcd a b = packedGcd b (a%b) := by
  classical
  unfold packedGcd
  rw [EuclideanDomain.gcd]
  exact dif_neg hb

private theorem packedGcd_terminal {F : Type*} [Field F] (b : F[X]) :
    packedGcd b 0 = b := by
  classical
  exact EuclideanDomain.gcd_zero_left b

set_option maxHeartbeats 2200000 in
private theorem gcd_preoutput_loop_rectangular {F : Type*} [Field F] (m : ℕ)
    {n : ℕ} {a b : F[X]} {s : State F} (h : Starts s a b n (width b) (2*n+2))
    (hb : b ≠ 0) (hbn : width b ≤ n) (hm : width b=m) :
    ∃ fuel, (gcdStep fuel s).pc=44 ∧
      Layout (gcdStep fuel s) n 0 (2*n+2) ∧
      (gcdStep fuel s).naturals 0=width (packedGcd a b) ∧
      (∀ j<n, (gcdStep fuel s).fields j=(packedGcd a b).coeff j) ∧
      width (packedGcd a b) ≤ n ∧
      (gcdStep fuel s).fieldOps ≤ s.fieldOps+(2*width b+4)*(width a+width b) := by
  induction m using Nat.strong_induction_on generalizing a b s with
  | h m ih =>
    let r := a%b
    let w := width a
    obtain ⟨fuel,rem,small,cost⟩ :=
      remainder_loop (suffix:=gcdSuffix) w h hb rfl
    let t := gcdStep fuel s
    change width r < width b at small
    change Starts t r b n (width b) (2*n+2) at rem
    change t.fieldOps ≤ s.fieldOps+(2*width b+3)*(w+1-width b)+(w-width r) at cost
    have wr : width r ≤ w := remainder_width_le a b hb
    have remCharge : t.fieldOps ≤ s.fieldOps+(2*width b+4)*(w-width r) := by
      have steps : w+1-width b ≤ w-width r := by omega
      have B := Nat.mul_le_mul_left (2*width b+3) steps
      have C : (2*width b+4)*(w-width r) =
          (2*width b+3)*(w-width r)+(w-width r) := by
        rw [show 2*width b+4=2*width b+3+1 by omega,Nat.add_mul,Nat.one_mul]
      rw [C]
      omega
    let swapFuel := 3+(9*n+7)
    let u := gcdStep swapFuel t
    obtain ⟨swap,swapCost⟩ := exchange rem small hbn
    change Exchanged u r b n at swap
    change u.fieldOps=t.fieldOps at swapCost
    rw [packedGcd_rec a b hb]
    by_cases hz : r=0
    · have width0 : width r=0 := by simp [hz,width]
      have answer : packedGcd b r=b := by rw [hz,packedGcd_terminal]
      rw [answer]
      have pc : u.pc=44 := by simpa [width0] using swap.pc
      refine ⟨fuel+swapFuel,?_⟩
      rw [gcdStep_split fuel swapFuel]
      change u.pc=44 ∧ Layout u n 0 (2*n+2) ∧ u.naturals 0=width b ∧
        (∀ j<n, u.fields j=b.coeff j) ∧ width b≤n ∧
        u.fieldOps ≤ s.fieldOps+(2*width b+4)*(width a+width b)
      refine ⟨pc,?_,swap.active,swap.left,hbn,?_⟩
      · simpa only [width0] using swap.layout
      · rw [swapCost]
        exact remCharge.trans (Nat.add_le_add_left
          (Nat.mul_le_mul_left _ (by change w-width r ≤ width a+width b; dsimp [w];omega)) _)
    · have widthNZ : width r≠0 := (width_pos.mpr hz).ne'
      have pc : u.pc=loopStart := by simpa [widthNZ] using swap.pc
      have rlim : width r≤n := small.le.trans hbn
      have start : Starts u b r n (width r) (2*n+2) :=
        ⟨pc,swap.layout,swap.active,hbn,rfl,swap.left,fun j hj => swap.right j (by omega)⟩
      obtain ⟨k,pc,layout,active,cells,hsize,hcost⟩ :=
        ih (width r) (by rwa [← hm]) start hz rlim rfl
      refine ⟨fuel+(swapFuel+k),?_⟩
      rw [gcdStep_split fuel,gcdStep_split swapFuel]
      change (gcdStep k u).pc=44 ∧ _ ∧ _ ∧ _ ∧ _ ∧
        (gcdStep k u).fieldOps ≤ s.fieldOps+(2*width b+4)*(width a+width b)
      refine ⟨pc,layout,active,cells,hsize,?_⟩
      rw [swapCost] at hcost
      have telescopes : (w-width r)+(width b+width r)=width a+width b := by
        dsimp [w] at *;omega
      have budget : (2*width b+4)*(w-width r)+(2*width b+4)*(width b+width r)=
          (2*width b+4)*(width a+width b) := by rw [← Nat.mul_add,telescopes]
      have relax : (gcdStep k u).fieldOps ≤ t.fieldOps+(2*width b+4)*(width b+width r) :=
        hcost.trans (Nat.add_le_add_left
          (Nat.mul_le_mul_right (width b+width r) (by omega)) _)
      omega

private theorem gcd_preoutput_loop {F : Type*} [Field F] (m : ℕ)
    {n : ℕ} {a b : F[X]} {s : State F} (h : Starts s a b n (width b) (2*n+2))
    (hb : b ≠ 0) (hbn : width b ≤ n) (hm : width b=m) :
    ∃ fuel, (gcdStep fuel s).pc=44 ∧
      Layout (gcdStep fuel s) n 0 (2*n+2) ∧
      (gcdStep fuel s).naturals 0=width (packedGcd a b) ∧
      (∀ j<n, (gcdStep fuel s).fields j=(packedGcd a b).coeff j) ∧
      width (packedGcd a b) ≤ n ∧
      (gcdStep fuel s).fieldOps ≤ s.fieldOps+(2*n+4)*(width a+width b) := by
  obtain ⟨fuel,pc,layout,active,coeffs,size,cost⟩ :=
    gcd_preoutput_loop_rectangular m h hb hbn hm
  exact ⟨fuel,pc,layout,active,coeffs,size,cost.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (by omega)) _)⟩

private theorem gcd_from_initial {F : Type*} [Field F] (I : Input F) (fuel : ℕ) :
    run denseGcdProgram I fuel = gcdStep fuel (initial I) := by
  induction fuel with
  | zero => rfl
  | succ k ih => rw [run,ih];exact (Function.iterate_succ_apply' ..).symm

set_option maxHeartbeats 2200000 in
-- Verify entry layout and charge before the dense Euclidean loop.
/-- The assembly reaches the output continuation with the active gcd width and
the entire gcd still in the first bank. -/
theorem denseGcdProgram_preoutput {F : Type*} [Field F] (a b : F[X])
    (hb : b ≠ 0) (capacity : ℕ) (ha : width a ≤ capacity) (hbn : width b ≤ capacity) :
    let input : Input F := ⟨[capacity,width b],
      (List.ofFn fun i : Fin capacity ↦ a.coeff i)++
      List.ofFn (fun i : Fin (width b) ↦ b.coeff i)⟩
    ∃ fuel, let s := run denseGcdProgram input fuel
      s.pc=44 ∧ s.status=.running ∧ s.naturals 0=width (packedGcd a b) ∧
      s.naturals 3=1 ∧ s.naturals 4=capacity ∧ s.naturals 2=0 ∧
      (∀ i<capacity, s.fields i=(packedGcd a b).coeff i) ∧
      s.fieldOps ≤ (2*capacity+4)*(2*capacity)+capacity+1 ∧ s.fieldSpace ≤ 2*capacity+2 ∧
      width (packedGcd a b) ≤ capacity := by
  classical
  let n := capacity
  let m := width b
  let A := List.ofFn (fun i : Fin n ↦ a.coeff i)
  let B := List.ofFn (fun i : Fin m ↦ b.coeff i)
  let I : Input F := ⟨[n,m], A++B⟩
  let s := initial I
  let t := gcdStep 6 s
  have head : t.pc=trimStart ∧ Layout t n m (2*n+2) ∧ t.naturals 0=n ∧
      t.fields=s.fields ∧ t.fieldOps=0 := by
    simp [t,gcdStep,runCore,Function.iterate_succ_apply,step,denseRemainderBody,trimStart,
      nextNat,s,initial,I,A,B]
    refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,le_rfl,?_,?_⟩
    · change n+m≤2*n+2
      omega
    · change n+m+2≤2*n+2
      omega
  obtain ⟨pc,layout,active,unchanged,cost⟩ := head
  have ad (i : ℕ) (hi : i<n) : t.fields i=a.coeff i := by
    rw [unchanged]
    have a_len : i<A.length := by simpa [A] using hi
    simp [s,initial,I,List.getElem?_append_left a_len,A,hi]
  have bd (i : ℕ) (hi : i<m) : t.fields (n+i)=b.coeff i := by
    rw [unchanged]
    have a_end : A.length ≤ n+i := by simp [A]
    simp [s,initial,I,List.getElem?_append_right a_end,A,B,hi]
  obtain ⟨k,starts,scanCost⟩ := trim_width (suffix:=gcdSuffix) n t pc layout active ha le_rfl rfl ad bd
  let u := gcdStep k t
  obtain ⟨j,pc,layout,active,coeffs,gcdWidth,budget⟩ := gcd_preoutput_loop m starts hb hbn rfl
  let z := gcdStep j u
  refine ⟨6+(k+j),?_,?_,?_,?_,?_,?_,?_,?_,?_,gcdWidth⟩
  all_goals
    have eq : run denseGcdProgram I (6+(k+j)) = z := by
      rw [gcd_from_initial,gcdStep_split 6,gcdStep_split k]
  all_goals try rw [eq]
  · exact pc
  · exact layout.running
  · exact active
  · exact layout.three
  · exact layout.four
  · exact layout.two
  · exact coeffs
  · have charge := Nat.mul_le_mul_left (2*n+4) (show width a+width b ≤ 2*n by omega)
    change u.fieldOps ≤ t.fieldOps+(n-width a)+1 at scanCost
    change z.fieldOps ≤ u.fieldOps+(2*n+4)*(width a+width b) at budget
    change t.fieldOps=0 at cost
    change z.fieldOps ≤ (2*n+4)*(2*n)+n+1
    omega
  · exact layout.maxSpace

set_option maxHeartbeats 2200000 in
/-- The real Euclidean machine runs all remainder iterations on the same pair of
coefficient buffers. Bank exchange uses only uncharged moves and zero padding.
The operation bound telescopes across divisors, and fieldSpace counts all touched
cells, including the exchange scratch cell. -/
theorem denseGcdProgram_executes {F : Type*} [Field F] (a b : F[X])
    (hb : b ≠ 0) (capacity : ℕ) (ha : width a ≤ capacity) (hbn : width b ≤ capacity) :
    let input : Input F := ⟨[capacity,width b],
      (List.ofFn fun i : Fin capacity ↦ a.coeff i)++
      List.ofFn (fun i : Fin (width b) ↦ b.coeff i)⟩
    ∃ out, out.naturals=[] ∧ polynomialOfList out.fields=packedGcd a b ∧
      ComputesWithin denseGcdProgram input out
        ((2*capacity+4)*(2*capacity)+capacity+1) (2*capacity+2) := by
  classical
  let n := capacity
  let m := width b
  let I : Input F := ⟨[n,m],(List.ofFn (fun i : Fin n ↦ a.coeff i))++
    List.ofFn (fun i : Fin m ↦ b.coeff i)⟩
  obtain ⟨k,pc,rs,_,_,n4,n2,coeffs,ops,space,gwidth⟩ := denseGcdProgram_preoutput a b hb n ha hbn
  let s := run denseGcdProgram I k
  let out : Output F := ⟨[],List.ofFn (fun i : Fin n ↦ (packedGcd a b).coeff i)⟩
  let v := (step denseGcdProgram)^[3] s
  have hpc : s.pc=44 := pc
  have hst : s.status=.running := rs
  change s.naturals 4=n at n4
  change s.naturals 2=0 at n2
  have fin : v.status=.done ∧ v.naturals 0=0 ∧ v.naturals 1=n ∧ v.fields=s.fields ∧
      v.fieldOps=s.fieldOps ∧ v.fieldSpace=max s.fieldSpace n := by
    simp [v,Function.iterate_succ_apply,step,denseGcdProgram,denseRemainderBody,gcdSuffix,
      nextNat,hpc,hst,n4,n2]
  obtain ⟨vs,v0,v1,vf,vo,vw⟩ := fin
  refine ⟨out,rfl,decode_prefix _ _ gwidth,k+3,v.fieldOps,v.fieldSpace,?_,?_,?_⟩
  · have hrun : run denseGcdProgram I (k+3)=v := by
      rw [gcd_from_initial,gcdStep_split k,← gcd_from_initial I k]
      rfl
    change Executes _ I _ _ _ _
    unfold Executes
    rw [hrun]
    refine ⟨vs,?_,rfl,rfl⟩
    unfold readOutput
    rw [v0,v1]
    simp only [out,List.ofFn_zero,Output.mk.injEq,true_and]
    rw [List.ofFn_inj]
    funext i
    exact congrFun vf i |>.trans (coeffs i i.isLt)
  · exact vo.le.trans ops
  · rw [vw]
    exact max_le space (by omega)


/-- The GCD driver stops at the active width comparison. The verdict is emitted
directly in the same machine run, without outputting and scanning a fresh gcd list. -/
def denseGcdUnitProgram : Program :=
  denseGcdProgram.take 44 ++
    [.branchNatEq 0 3 45 47, .natConst 2 1, .jump 48, .natConst 2 0,
      .natConst 0 1, .natConst 1 0, .halt]

private theorem denseGcd_length : denseGcdProgram.length=47 := rfl

private theorem denseGcdUnit_get_prefix (pc : ℕ) (lt : pc<44) :
    denseGcdUnitProgram[pc]?=denseGcdProgram[pc]? := by
  unfold denseGcdUnitProgram
  rw [List.getElem?_append_left (by simp [denseGcd_length,lt]),List.getElem?_take_of_lt lt]

private theorem running_step_before {F : Type*} [Field F] (code : Program) (s : State F)
    (h : (step code s).status=.running) : s.status=.running := by
  by_contra hs
  simpa [step,hs] using h

private theorem denseGcd_step_before {F : Type*} [Field F] (s : State F)
    (rs : s.status=.running) (bound : (step denseGcdProgram s).pc≤44) : s.pc<44 := by
  by_contra! hl
  by_cases e44 : s.pc=44
  · simp [step,rs,e44,denseGcdProgram,denseRemainderBody,gcdSuffix,nextNat] at bound
  by_cases e45 : s.pc=45
  · simp [step,rs,e45,denseGcdProgram,denseRemainderBody,gcdSuffix,nextNat] at bound
  by_cases e46 : s.pc=46
  · simp [step,rs,e46,denseGcdProgram,denseRemainderBody,gcdSuffix] at bound
  have none : denseGcdProgram[s.pc]?=none := List.getElem?_eq_none (by rw [denseGcd_length];omega)
  have hle : s.pc≤44 := by simpa [step,rs,none] using bound
  omega

private theorem denseGcdUnit_same_prefix {F : Type*} [Field F] (input : Input F) (time : ℕ)
    (running : (run denseGcdProgram input time).status=.running)
    (bound : (run denseGcdProgram input time).pc≤44) :
    run denseGcdUnitProgram input time = run denseGcdProgram input time := by
  induction time with
  | zero => rfl
  | succ k ih =>
    let s := run denseGcdProgram input k
    have rs : s.status=.running := running_step_before denseGcdProgram s running
    have hp : s.pc<44 := denseGcd_step_before s rs bound
    have line := denseGcdUnit_get_prefix s.pc hp
    rw [run,run,ih rs hp.le]
    change step denseGcdUnitProgram s = step denseGcdProgram s
    simp only [step,line]

private noncomputable abbrev gcdUnitSteps {F : Type*} [Field F] (k : ℕ) (s : State F) :=
  (step denseGcdUnitProgram)^[k] s

set_option maxHeartbeats 1000000 in
-- Open the final three concrete interpreter instructions.
private theorem gcdUnit_finish {F : Type*} [Field F] (s : State F) (v : ℕ)
    (pc : s.pc=48) (rs : s.status=.running) (r2 : s.naturals 2=v) :
    let z := gcdUnitSteps 3 s
    z.status=.done ∧ readOutput z=⟨[v],[]⟩ ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace := by
  simp [Function.iterate_succ_apply,step,denseGcdUnitProgram,denseGcdProgram,denseRemainderBody,
    gcdSuffix,nextNat,readOutput,pc,rs,r2,List.ofFn_succ]

set_option maxHeartbeats 1600000 in
-- Open the short unit branch and preserve the original field data.
private theorem gcdUnit_branch {F : Type*} [Field F] (s : State F) (w : ℕ)
    (pc : s.pc=44) (rs : s.status=.running) (r0 : s.naturals 0=w) (r3 : s.naturals 3=1) :
    let t := gcdUnitSteps (if w=1 then 3 else 2) s
    t.pc=48 ∧ t.status=.running ∧ t.naturals 2=(if w=1 then 1 else 0) ∧
      t.fieldOps=s.fieldOps ∧ t.fieldSpace=s.fieldSpace := by
  by_cases eq : w=1 <;>
    simp [Function.iterate_succ_apply,step,denseGcdUnitProgram,denseGcdProgram,denseRemainderBody,
      gcdSuffix,nextNat,pc,rs,r0,r3,eq]

private theorem width_unit {F : Type*} [Field F] (a : F[X]) : width a=1 ↔ IsUnit a := by
  classical
  by_cases h : a=0
  · simp [h,width]
  · rw [width_eq h,Polynomial.isUnit_iff_degree_eq_zero,degree_eq_natDegree h]
    simp

private theorem gcdUnit_run_add {F : Type*} [Field F] (input : Input F) (k fuel : ℕ) :
    run denseGcdUnitProgram input (k+fuel) =
      gcdUnitSteps fuel (run denseGcdUnitProgram input k) := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    rw [Nat.add_succ,run,ih]
    exact (Function.iterate_succ_apply' ..).symm

set_option maxHeartbeats 1500000 in
-- Link the two public computation specifications before unfolding the output.
theorem denseGcdUnitProgram_computes {F : Type*} [Field F] (a b : F[X])
    (hb : b≠0) (capacity : ℕ) (ha : width a≤capacity) (hbn : width b≤capacity) :
    let input : Input F := ⟨[capacity,width b],
      (List.ofFn fun i : Fin capacity ↦ a.coeff i)++
      List.ofFn (fun i : Fin (width b) ↦ b.coeff i)⟩
    ∃ verdict : Bool, (verdict=true ↔ IsCoprime a b) ∧
      ComputesWithin denseGcdUnitProgram input ⟨[verdict.toNat],[]⟩
        ((2*capacity+4)*(2*capacity)+capacity+1) (2*capacity+2) := by
  classical
  let n := capacity
  let I : Input F := ⟨[n,width b],(List.ofFn fun i : Fin n ↦ a.coeff i)++
    List.ofFn (fun i : Fin (width b) ↦ b.coeff i)⟩
  obtain ⟨fuel,pc,rs,active,one,_,_,_,cost,space,_⟩ :=
    denseGcdProgram_preoutput a b hb n ha hbn
  let s := run denseGcdProgram I fuel
  let widthGcd := width (packedGcd a b)
  let v := decide (widthGcd=1)
  have bound : (run denseGcdProgram I fuel).pc≤44 := pc.le
  have eq := denseGcdUnit_same_prefix I fuel rs bound
  let count := if widthGcd=1 then 3 else 2
  let t := gcdUnitSteps count s
  obtain ⟨pcT,rsT,flagT,opsT,spaceT⟩ := gcdUnit_branch s widthGcd pc rs active one
  have flag : t.naturals 2=v.toNat := by
    change t.naturals 2 = _
    have h : t.naturals 2=(if widthGcd=1 then 1 else 0) := flagT
    rw [h]
    by_cases hw : widthGcd=1 <;> simp [v,hw]
  obtain ⟨done,out,ops,mem⟩ := gcdUnit_finish t v.toNat pcT rsT flag
  let z := gcdUnitSteps 3 t
  refine ⟨v,?_,fuel+count+3,z.fieldOps,z.fieldSpace,?_,?_,?_⟩
  · change decide (widthGcd=1)=true ↔ IsCoprime a b
    rw [decide_eq_true_eq,width_unit]
    exact EuclideanDomain.gcd_isUnit_iff.trans isCoprime_comm
  · unfold Executes
    rw [gcdUnit_run_add I (fuel+count) 3,gcdUnit_run_add I fuel count,eq]
    exact ⟨done,out,rfl,rfl⟩
  · change z.fieldOps≤_
    rw [show z.fieldOps=t.fieldOps from ops,show t.fieldOps=s.fieldOps from opsT]
    exact cost
  · change z.fieldSpace≤_
    rw [show z.fieldSpace=t.fieldSpace from mem,show t.fieldSpace=s.fieldSpace from spaceT]
    exact space


private theorem denseGcdUnit_same_prefix_steps {F : Type*} [Field F] (s : State F) (fuel : ℕ)
    (running : (gcdStep fuel s).status=.running) (bound : (gcdStep fuel s).pc≤44) :
    gcdUnitSteps fuel s = gcdStep fuel s := by
  induction fuel with
  | zero => rfl
  | succ k ih =>
    let t := gcdStep k s
    have hr : gcdStep (k+1) s = step denseGcdProgram t := by
      exact Function.iterate_succ_apply' _ _ _
    have rs : t.status=.running := running_step_before denseGcdProgram t (hr ▸ running)
    have hp : t.pc<44 := denseGcd_step_before t rs (hr ▸ bound)
    have line := denseGcdUnit_get_prefix t.pc hp
    change (step denseGcdUnitProgram)^[k+1] s = _
    rw [Function.iterate_succ_apply',hr]
    change step denseGcdUnitProgram (gcdUnitSteps k s) = _
    rw [ih rs hp.le]
    change step denseGcdUnitProgram t = step denseGcdProgram t
    simp only [step,line]

set_option maxHeartbeats 2200000 in
-- Read the two packed input banks from the current state and run the existing loop.
/-- Run the packed Euclidean unit test from an existing state. Neither the high
control registers nor any field cells outside the two banks are prescribed.
The verdict is ready in natural register 2 at the output continuation. -/
theorem denseGcdUnitProgram_preexit_from_state {F : Type*} [Field F]
    (s : State F) (n : ℕ) (a b : F[X]) (hb : b≠0)
    (ha : width a≤n) (hbn : width b≤n) (sp : s.pc=0) (rs : s.status=.running)
    (r0 : s.naturals 0=n) (r1 : s.naturals 1=width b)
    (memLow : n+width b≤s.fieldSpace) (memHigh : s.fieldSpace≤2*n+2)
    (left : ∀ j<n, s.fields j=a.coeff j)
    (right : ∀ j<width b, s.fields (n+j)=b.coeff j) :
    ∃ fuel : ℕ, ∃ v : Bool,
      let t := (step denseGcdUnitProgram)^[fuel] s
      t.pc=48 ∧ t.status=.running ∧ t.naturals 2=v.toNat ∧
      (v=true ↔ IsCoprime a b) ∧
      t.fieldOps≤s.fieldOps+((2*n+4)*(2*n)+n+1) ∧ t.fieldSpace≤2*n+2 := by
  classical
  let m := width b
  let t := gcdStep 6 s
  have head : t.pc=trimStart ∧ Layout t n m (2*n+2) ∧ t.naturals 0=n ∧
      t.fields=s.fields ∧ t.fieldOps=s.fieldOps := by
    simp [t,gcdStep,runCore,Function.iterate_succ_apply,step,denseRemainderBody,trimStart,
      nextNat,sp,rs,r0,r1,m]
    exact ⟨rfl,by simpa using r1,rfl,rfl,rfl,rfl,rfl,memLow,memHigh,by omega⟩
  obtain ⟨pc,layout,active,unchanged,cost⟩ := head
  have ad : ∀ i<n, t.fields i=a.coeff i := fun i hi ↦ (congrFun unchanged i).trans (left i hi)
  have bd : ∀ i<m, t.fields (n+i)=b.coeff i :=
    fun i hi ↦ (congrFun unchanged (n+i)).trans (right i hi)
  obtain ⟨k,starts,scanCost⟩ := trim_width (suffix:=gcdSuffix) n t pc layout active ha le_rfl rfl ad bd
  let u := gcdStep k t
  obtain ⟨j,endPC,endLayout,endActive,_,_,endCost⟩ := gcd_preoutput_loop m starts hb hbn rfl
  let z := gcdStep j u
  let len := 6+(k+j)
  have hRun : gcdStep len s=z := by
    dsimp only [len]
    rw [gcdStep_split 6,gcdStep_split k]
  have zPC : z.pc=44 := endPC
  have zRS : z.status=.running := endLayout.running
  have first : gcdUnitSteps len s=z := by
    rw [denseGcdUnit_same_prefix_steps s len (by rwa [hRun]) (by rw [hRun,zPC]),hRun]
  let w := width (packedGcd a b)
  let v := decide (w=1)
  let count := if w=1 then 3 else 2
  let q := gcdUnitSteps count z
  obtain ⟨qpc,qrs,qflag,qops,qspace⟩ := gcdUnit_branch z w zPC zRS endActive endLayout.three
  have qFlag : q.naturals 2=v.toNat := by
    change q.naturals 2 = _
    have fl : q.naturals 2=(if w=1 then 1 else 0) := qflag
    by_cases eq : w=1 <;> simp [v,eq,fl]
  have est : z.fieldOps≤s.fieldOps+((2*n+4)*(2*n)+n+1) := by
    have charge := Nat.mul_le_mul_left (2*n+4) (show width a+width b ≤ 2*n by omega)
    change u.fieldOps ≤ t.fieldOps+(n-width a)+1 at scanCost
    change z.fieldOps ≤ u.fieldOps+(2*n+4)*(width a+width b) at endCost
    change t.fieldOps=s.fieldOps at cost
    omega
  refine ⟨len+count,v,?_⟩
  dsimp only
  have eq : (step denseGcdUnitProgram)^[len+count] s=q := by
    rw [Nat.add_comm]
    exact (Function.iterate_add_apply _ _ _ _).trans (congrArg _ first)
  rw [eq]
  refine ⟨qpc,qrs,qFlag,?_,?_,?_⟩
  · change decide (w=1)=true ↔ IsCoprime a b
    rw [decide_eq_true_eq,width_unit]
    exact EuclideanDomain.gcd_isUnit_iff.trans isCoprime_comm
  · exact qops.le.trans est
  · exact qspace.le.trans endLayout.maxSpace


end LongRemainder

end ANTLocal.Ch17

@[expose] public section
namespace ANTLocal.Ch17.BezoutColumn

open Polynomial ANTLocal.Computation FieldRAM

/-- Update a dense Bézout coefficient bank by the quotient monomial already
computed by long division. Its shift and scalar are read from the original
remainder kernel's registers. The only new natural registers are 15–17. -/
def block (entry ret : ℕ) : FieldRAM.Program :=
  [.natConst 15 0, .branchNatLt 15 14 (entry+2) ret,
    .natAdd 16 13 15, .natAdd 17 8 15, .natAdd 17 12 17,
    .fieldMul 6 5 16, .fieldSub 17 17 6,
    .natAdd 15 15 3, .jump (entry+1)]

structure Layout {F : Type*} (s : FieldRAM.State F)
    (a b m d ratio scratch : ℕ) : Prop where
  live : s.status = .running
  one : s.naturals 3 = 1
  scalar : s.naturals 5 = ratio
  work : s.naturals 6 = scratch
  shift : s.naturals 8 = d
  destination : s.naturals 12 = a
  source : s.naturals 13 = b
  width : s.naturals 14 = m

structure Bounds (a b n m d ratio scratch peak : ℕ) : Prop where
  room : d+m ≤ n
  scalar : ratio < scratch
  work : scratch < min a b
  separate : a+n ≤ b ∨ b+m ≤ a
  left : a+n ≤ peak
  right : b+m ≤ peak

private noncomputable abbrev exec {F : Type*} [Field F] (code : FieldRAM.Program)
    (k : ℕ) (s : FieldRAM.State F) := (FieldRAM.step code)^[k] s

private theorem exec_add {F : Type*} [Field F] (code : FieldRAM.Program)
    (k l : ℕ) (s : FieldRAM.State F) :
    exec code (k+l) s = exec code l (exec code k s) := by
  rw [Nat.add_comm]
  exact Function.iterate_add_apply ..

private theorem exec_step {F : Type*} [Field F] (code : FieldRAM.Program)
    (k : ℕ) (s : FieldRAM.State F) :
    exec code (k+1) s = FieldRAM.step code (exec code k s) :=
  Function.iterate_succ_apply' _ _ _

variable {F : Type*} [Field F]
variable {code : FieldRAM.Program} {entry ret a b n m d ratio scratch peak : ℕ}

private theorem layout_frame {s z : FieldRAM.State F}
    (h : Layout s a b m d ratio scratch) (live : z.status = s.status)
    (regs : ∀ i < 15, z.naturals i = s.naturals i) :
    Layout z a b m d ratio scratch :=
  ⟨live.trans h.live,(regs 3 (by decide)).trans h.one,
    (regs 5 (by decide)).trans h.scalar,(regs 6 (by decide)).trans h.work,
    (regs 8 (by decide)).trans h.shift,(regs 12 (by decide)).trans h.destination,
    (regs 13 (by decide)).trans h.source,(regs 14 (by decide)).trans h.width⟩

set_option maxHeartbeats 2200000 in
private theorem cycle {s : FieldRAM.State F} {i : ℕ}
    (fetch : ∀ j < (block entry ret).length, code[entry+j]?=(block entry ret)[j]?)
    (layout : Layout s a b m d ratio scratch) (bound : Bounds a b n m d ratio scratch peak)
    (pc : s.pc=entry+1) (index : s.naturals 15=i) (hi : i<m) (space : s.fieldSpace≤peak) :
    let z := exec code 8 s
    z.pc=entry+1 ∧ z.status=s.status ∧ z.naturals 15=i+1 ∧
      (∀ j, j<15 ∨ 17<j → z.naturals j=s.naturals j) ∧
      z.fields=Function.update (Function.update s.fields scratch
        (s.fields ratio*s.fields (b+i))) (a+(d+i))
        (s.fields (a+(d+i))-s.fields ratio*s.fields (b+i)) ∧
      z.fieldOps=s.fieldOps+2 ∧ z.fieldSpace≤peak := by
  classical
  have f1 : code[entry+1]? = some (.branchNatLt 15 14 (entry+2) ret) := fetch 1 (by change 1<9; decide)
  have f2 : code[entry+2]? = some (.natAdd 16 13 15) := fetch 2 (by change 2<9; decide)
  have f3 : code[entry+3]? = some (.natAdd 17 8 15) := fetch 3 (by change 3<9; decide)
  have f4 : code[entry+4]? = some (.natAdd 17 12 17) := fetch 4 (by change 4<9; decide)
  have f5 : code[entry+5]? = some (.fieldMul 6 5 16) := fetch 5 (by change 5<9; decide)
  have f6 : code[entry+6]? = some (.fieldSub 17 17 6) := fetch 6 (by change 6<9; decide)
  have f7 : code[entry+7]? = some (.natAdd 15 15 3) := fetch 7 (by change 7<9; decide)
  have f8 : code[entry+8]? = some (.jump (entry+1)) := fetch 8 (by change 8<9; decide)
  let t := exec code 4 s
  have head : t.pc=entry+5 ∧ t.status=s.status ∧
      t.naturals=Function.update (Function.update s.naturals 16 (b+i)) 17 (a+(d+i)) ∧
      t.fields=s.fields ∧ t.fieldOps=s.fieldOps ∧ t.fieldSpace=s.fieldSpace := by
    simp [t,Function.iterate_succ_apply,step,pc,layout.live,index,layout.width,hi,
      nextNat,f1,f2,f3,f4,layout.destination,layout.source,layout.shift,Nat.add_assoc]
  obtain ⟨tp,tl,tn,tf,tOps,tw⟩ := head
  have away : a+(d+i) ≠ scratch := by have := bound.work; omega
  have rb : ratio+1 ≤ peak := by have := bound.scalar; have := bound.work; have := bound.left; omega
  have wb : scratch+1 ≤ peak := by have := bound.work; have := bound.left; omega
  have bb : b+i+1 ≤ peak := by have := bound.right; omega
  have ab : a+(d+i)+1 ≤ peak := by have := bound.left; have := bound.room; omega
  have tail : let z := exec code 4 t
      z.pc=entry+1 ∧ z.status=s.status ∧ z.naturals 15=i+1 ∧
        (∀ j, j<15 ∨ 17<j → z.naturals j=s.naturals j) ∧
        z.fields=Function.update (Function.update s.fields scratch
          (s.fields ratio*s.fields (b+i))) (a+(d+i))
          (s.fields (a+(d+i))-s.fields ratio*s.fields (b+i)) ∧
        z.fieldOps=s.fieldOps+2 ∧ z.fieldSpace≤peak := by
    simp [Function.iterate_succ_apply,step,tp,tl,layout.live,tn,tf,tOps,tw,
      f5,f6,f7,f8,nextNat,nextField,touch,layout.work,layout.scalar,layout.one,index,
      Function.update_of_ne away,max_le_iff,space,rb,wb,bb,ab,Nat.add_assoc]
    refine ⟨?_,by omega⟩
    intro j hj
    simp [Function.update_of_ne (show j≠15 by omega),
      Function.update_of_ne (show j≠16 by omega),Function.update_of_ne (show j≠17 by omega)]
  have ticks : exec code 8 s = exec code 4 t := exec_add code 4 4 s
  dsimp only
  rw [ticks]
  exact tail


private def partialCoeff (p q : F[X]) (c : F) (d i j : ℕ) : F :=
  if d ≤ j ∧ j < d+i then p.coeff j-c*q.coeff (j-d) else p.coeff j

private structure Loop (original s : FieldRAM.State F) (p q : F[X]) (c : F)
    (entry a b n m d ratio scratch peak i : ℕ) : Prop where
  pc : s.pc = entry+1
  regs : Layout s a b m d ratio scratch
  index : s.naturals 15=i
  low : ∀ j, j<15 ∨ 17<j → s.naturals j=original.naturals j
  dest : ∀ j<n, s.fields (a+j)=partialCoeff p q c d i j
  src : ∀ j<m, s.fields (b+j)=q.coeff j
  coeff : s.fields ratio=c
  frame : ∀ j, j≠scratch → (j<a ∨ a+n≤j) → s.fields j=original.fields j
  cost : s.fieldOps=original.fieldOps+2*i
  space : s.fieldSpace≤peak

private theorem advanceLoop {original s : FieldRAM.State F} {p q : F[X]} {c : F} {i : ℕ}
    (fetch : ∀ j < (block entry ret).length, code[entry+j]?=(block entry ret)[j]?)
    (bound : Bounds a b n m d ratio scratch peak)
    (h : Loop original s p q c entry a b n m d ratio scratch peak i)
    (hi : i<m) : Loop original (exec code 8 s) p q c entry a b n m d ratio scratch peak (i+1) := by
  classical
  have room := bound.room
  have work := bound.work
  have scalar := bound.scalar
  obtain ⟨pc,live,index,regs,fields,ops,space⟩ :=
    cycle fetch h.regs bound h.pc h.index hi h.space
  have dst : s.fields (a+(d+i))=p.coeff (d+i) := by
    rw [h.dest _ (by omega)]
    simp [partialCoeff]
  refine ⟨pc,layout_frame h.regs live (fun j h ↦ regs j (Or.inl h)),index,fun j hj ↦ (regs j hj).trans (h.low j hj),
    ?_,?_,?_,?_,by rw [ops,h.cost]; omega,space⟩
  · intro j hj
    have notWork : a+j≠scratch := by omega
    by_cases target : j=d+i
    · subst j
      simp [fields,dst,h.coeff,h.src i hi,partialCoeff,show d≤d+i by omega,
        show d+i<d+(i+1) by omega,show d+i-d=i by omega]
    · have notTarget : a+j≠a+(d+i) := by omega
      have same : (d≤j ∧ j<d+(i+1)) ↔ (d≤j ∧ j<d+i) := by omega
      simp only [fields,Function.update_of_ne notTarget,Function.update_of_ne notWork,
        h.dest j hj,partialCoeff,same]
  · intro j hj
    have notTarget : b+j≠a+(d+i) := by rcases bound.separate with h₁|h₂ <;> omega
    simp [fields,Function.update_of_ne notTarget,Function.update_of_ne (show b+j≠scratch by omega),
      h.src j hj]
  · simp [fields,Function.update_of_ne (show ratio≠a+(d+i) by omega),
      Function.update_of_ne (show ratio≠scratch by omega),h.coeff]
  · intro j no outside
    have unchanged : j≠a+(d+i) := by omega
    simp [fields,Function.update_of_ne unchanged,Function.update_of_ne no,h.frame j no outside]

private theorem loop {original : FieldRAM.State F} {p q : F[X]} {c : F}
    (fetch : ∀ j < (block entry ret).length, code[entry+j]?=(block entry ret)[j]?)
    (bound : Bounds a b n m d ratio scratch peak)
    (k : ℕ) (s : FieldRAM.State F) (i : ℕ)
    (h : Loop original s p q c entry a b n m d ratio scratch peak i) (rest : i+k=m) :
    Loop original (exec code (8*k) s) p q c entry a b n m d ratio scratch peak m := by
  induction k generalizing s i with
  | zero =>
    change Loop original s p q c entry a b n m d ratio scratch peak m
    rwa [show i=m by omega] at h
  | succ k ih =>
    rw [show 8*(k+1)=8+8*k by omega,exec_add]
    exact ih _ (i+1) (advanceLoop fetch bound h (by omega)) (by omega)

private theorem subtract_coeff_done (p q : F[X]) (c : F) {d m : ℕ}
    (source : ∀ j, m≤j → q.coeff j=0) (j : ℕ) :
    partialCoeff p q c d m j = (p-monomial d c*q).coeff j := by
  classical
  rw [coeff_sub,← C_mul_X_pow_eq_monomial,mul_assoc,coeff_C_mul,coeff_X_pow_mul']
  by_cases h : d≤j
  · by_cases more : j<d+m
    · simp [partialCoeff,h,more]
    · simp [partialCoeff,h,more,source _ (by omega : m≤j-d)]
  · simp [partialCoeff,h]

/-- Run a real continuation at an arbitrary code location, using the
remainder step's saved quotient scalar and shift. Both coefficient banks
and unrelated cells share the same field memory as that remainder step. -/
theorem block_executes {s : FieldRAM.State F} {p q : F[X]} {c : F}
    (fetch : ∀ j < (block entry ret).length, code[entry+j]?=(block entry ret)[j]?)
    (layout : Layout s a b m d ratio scratch) (bound : Bounds a b n m d ratio scratch peak)
    (pc : s.pc=entry) (space : s.fieldSpace≤peak) (coeff : s.fields ratio=c)
    (dest : ∀ j<n, s.fields (a+j)=p.coeff j)
    (src : ∀ j<m, s.fields (b+j)=q.coeff j)
    (source : ∀ j, m≤j → q.coeff j=0) :
    let z := (FieldRAM.step code)^[2+8*m] s
    z.pc=ret ∧ z.status=.running ∧
      (∀ j, j<15 ∨ 17<j → z.naturals j=s.naturals j) ∧
      (∀ j<n, z.fields (a+j)=(p-monomial d c*q).coeff j) ∧
      (∀ j<m, z.fields (b+j)=q.coeff j) ∧ z.fields ratio=c ∧
      (∀ j, j≠scratch → (j<a ∨ a+n≤j) → z.fields j=s.fields j) ∧
      z.fieldOps=s.fieldOps+2*m ∧ z.fieldSpace≤peak := by
  classical
  have f0 : code[entry]? = some (.natConst 15 0) := by
    have q : code[entry+0]?=some (.natConst 15 0) := fetch 0 (by change 0<9; decide)
    rwa [Nat.add_zero] at q
  let start := FieldRAM.nextNat s 15 0
  have step0 : exec code 1 s=start := by
    change FieldRAM.step code s = start
    simp [FieldRAM.step,layout.live,pc,f0,start]
  have frame : ∀ j, j<15 ∨ 17<j → start.naturals j=s.naturals j := fun j hj ↦ by
    simp [start,FieldRAM.nextNat,Function.update_of_ne (show j≠15 by omega)]
  have hstart : Loop s start p q c entry a b n m d ratio scratch peak 0 :=
    ⟨by simp [start,FieldRAM.nextNat,pc],layout_frame layout rfl (fun j h ↦ frame j (Or.inl h)),
      by simp [start,FieldRAM.nextNat],frame,fun j hj ↦ by
        have no : ¬ (d≤j ∧ j<d) := by omega
        simpa [start,FieldRAM.nextNat,partialCoeff,no] using dest j hj,
      src,coeff,fun _ _ _ ↦ rfl,by simp [start,FieldRAM.nextNat],space⟩
  let t := exec code (8*m) start
  have final : Loop s t p q c entry a b n m d ratio scratch peak m :=
    loop fetch bound m start 0 hstart (Nat.zero_add m)
  have f1 : code[entry+1]?=some (.branchNatLt 15 14 (entry+2) ret) :=
    fetch 1 (by change 1<9; decide)
  have step1 : exec code 1 t={t with pc := ret} := by
    change FieldRAM.step code t = {t with pc := ret}
    simp [FieldRAM.step,final.regs.live,final.pc,f1,final.index,final.regs.width]
  have joined : exec code (2+8*m) s = {t with pc := ret} := by
    calc
      exec code (2+8*m) s = exec code (1+(8*m+1)) s := congrArg (fun k ↦ exec code k s) (by omega)
      _ = exec code (8*m+1) (exec code 1 s) := exec_add code 1 (8*m+1) s
      _ = exec code (8*m+1) start := congrArg (exec code (8*m+1)) step0
      _ = exec code 1 t := exec_add code (8*m) 1 start
      _ = _ := step1
  have joined' : (FieldRAM.step code)^[2+8*m] s = {t with pc := ret} := joined
  dsimp only
  rw [joined']
  exact ⟨rfl,final.regs.live,final.low,
    fun j hj ↦ (final.dest j hj).trans (subtract_coeff_done p q c source j),
    final.src,final.coeff,final.frame,final.cost,final.space⟩


/-- Once LongRemainder has cancelled a leading term, redirect its exit
branch at instruction 13 through the same-quotient Bézout update before
returning to the width-trimming loop at instruction 20. The extra clocks
do not rewrite either remainder bank. -/
theorem after_remainder_subtract {s : FieldRAM.State F} {p q : F[X]} {c : F}
    (branch : code[13]? = some (.branchNatLt 7 1 14 entry))
    (fetch : ∀ j < (block entry 20).length, code[entry+j]?=(block entry 20)[j]?)
    (layout : Layout s a b m d ratio scratch) (bound : Bounds a b n m d ratio scratch peak)
    (pc : s.pc=13) (finished : s.naturals 7=s.naturals 1)
    (space : s.fieldSpace≤peak) (coeff : s.fields ratio=c)
    (dest : ∀ j<n, s.fields (a+j)=p.coeff j)
    (src : ∀ j<m, s.fields (b+j)=q.coeff j)
    (source : ∀ j, m≤j → q.coeff j=0) :
    let z := (FieldRAM.step code)^[3+8*m] s
    z.pc=20 ∧ z.status=.running ∧
      (∀ j, j<15 ∨ 17<j → z.naturals j=s.naturals j) ∧
      (∀ j<n, z.fields (a+j)=(p-monomial d c*q).coeff j) ∧
      (∀ j<m, z.fields (b+j)=q.coeff j) ∧ z.fields ratio=c ∧
      (∀ j, j≠scratch → (j<a ∨ a+n≤j) → z.fields j=s.fields j) ∧
      z.fieldOps=s.fieldOps+2*m ∧ z.fieldSpace≤peak := by
  classical
  let next := {s with pc := entry}
  have moved : exec code 1 s=next := by
    change FieldRAM.step code s = next
    simp [FieldRAM.step,layout.live,pc,branch,finished,next]
  have lay : Layout next a b m d ratio scratch :=
    layout_frame layout rfl (fun _ _ ↦ rfl)
  have done := block_executes fetch lay bound (s:=next) (p:=p) (q:=q) (c:=c)
    rfl space coeff dest src source
  have joined : exec code (3+8*m) s = exec code (2+8*m) next := by
    calc
      exec code (3+8*m) s = exec code (1+(2+8*m)) s := congrArg (fun k ↦ exec code k s) (by omega)
      _ = exec code (2+8*m) (exec code 1 s) := exec_add code 1 (2+8*m) s
      _ = _ := congrArg (exec code (2+8*m)) moved
  have joined' : (FieldRAM.step code)^[3+8*m] s = (FieldRAM.step code)^[2+8*m] next := joined
  dsimp only
  rw [joined']
  exact done

end ANTLocal.Ch17.BezoutColumn
end

@[expose] public section
namespace ANTLocal.Ch17.BezoutColumn

open Polynomial ANTLocal.Computation
open LongRemainder

/-- Extend a long-remainder tape with the right Bézout column update. The
caller retains its original suffix at instruction 25 and prepares the window
addresses; the added branch uses the existing quotient without recomputing it. -/
def linkedTape (suffix : FieldRAM.Program) : FieldRAM.Program :=
  let entry := 25+suffix.length
  (denseRemainderBody.set 13 (.branchNatLt 7 1 14 entry) ++ suffix) ++ block entry 20

theorem linkedTape_branch (suffix : FieldRAM.Program) :
    (linkedTape suffix)[13]?=some (.branchNatLt 7 1 14 (25+suffix.length)) := by
  unfold linkedTape
  dsimp only
  rw [List.getElem?_append_left (by simp [show denseRemainderBody.length=25 from rfl] <;> omega),
    List.getElem?_append_left (by simp [show denseRemainderBody.length=25 from rfl] <;> omega),
    List.getElem?_set_self (by decide)]

/-- The new quotient update occupies exactly the instructions after the
original remainder body and caller suffix. -/
theorem linkedTape_block (suffix : FieldRAM.Program) (i : ℕ)
    (h : i < (block (25+suffix.length) 20).length) :
    (linkedTape suffix)[25+suffix.length+i]?=(block (25+suffix.length) 20)[i]? := by
  unfold linkedTape
  dsimp only
  rw [List.getElem?_append_right (by simp [show denseRemainderBody.length=25 from rfl]),
    List.length_append,List.length_set,show denseRemainderBody.length=25 from rfl,Nat.add_sub_cancel_left]

/-- The LongRemainder instructions other than the one redirected branch use
their original instruction words and absolute addresses. -/
theorem linkedTape_body (suffix : FieldRAM.Program) (i : ℕ) (hi : i<25) (other : i≠13) :
    (linkedTape suffix)[i]?=denseRemainderBody[i]? := by
  unfold linkedTape
  dsimp only
  rw [List.getElem?_append_left (by simp [show denseRemainderBody.length=25 from rfl];omega),
    List.getElem?_append_left (by simpa [show denseRemainderBody.length=25 from rfl] using hi),
    List.getElem?_set_ne other.symm]

/-- The concrete patched tape updates the coefficient bank and returns to
the ordinary long-remainder trim program on the same physical state. -/
theorem linkedTape_after_remainder_subtract {F : Type*} [Field F]
    {a b n m d ratio scratch peak : ℕ} {s : FieldRAM.State F} {p q : F[X]} {c : F}
    (suffix : FieldRAM.Program)
    (layout : Layout s a b m d ratio scratch) (bound : Bounds a b n m d ratio scratch peak)
    (pc : s.pc=13) (finished : s.naturals 7=s.naturals 1)
    (space : s.fieldSpace≤peak) (coeff : s.fields ratio=c)
    (dest : ∀ j<n, s.fields (a+j)=p.coeff j)
    (src : ∀ j<m, s.fields (b+j)=q.coeff j)
    (source : ∀ j, m≤j → q.coeff j=0) :
    let z := (FieldRAM.step (linkedTape suffix))^[3+8*m] s
    z.pc=20 ∧ z.status=.running ∧
      (∀ j, j<15 ∨ 17<j → z.naturals j=s.naturals j) ∧
      (∀ j<n, z.fields (a+j)=(p-monomial d c*q).coeff j) ∧
      (∀ j<m, z.fields (b+j)=q.coeff j) ∧ z.fields ratio=c ∧
      (∀ j, j≠scratch → (j<a ∨ a+n≤j) → z.fields j=s.fields j) ∧
      z.fieldOps=s.fieldOps+2*m ∧ z.fieldSpace≤peak :=
  after_remainder_subtract (linkedTape_branch suffix) (linkedTape_block suffix)
    layout bound pc finished space coeff dest src source

end ANTLocal.Ch17.BezoutColumn
end



@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM
namespace ANTLocal.Ch17.LongRemainder

open ANTLocal.Ch17.DenseBezout

set_option maxHeartbeats 2600000 in
-- Keep the Euclidean recurrence symbolic while transporting the packed coefficients.
/-- The existing Euclidean comparator reaches its continuation with the active
gcd width and the actual gcd coefficients still present in its first bank. -/
theorem denseGcdUnitProgram_packed_rectangular_from_state {F : Type*} [Field F]
    (s : State F) (n : ℕ) (a b : F[X]) (hb : b≠0)
    (ha : width a≤n) (hbn : width b≤n) (sp : s.pc=0) (rs : s.status=.running)
    (r0 : s.naturals 0=n) (r1 : s.naturals 1=width b)
    (memLow : n+width b≤s.fieldSpace) (memHigh : s.fieldSpace≤2*n+2)
    (left : ∀ j<n, s.fields j=a.coeff j)
    (right : ∀ j<width b, s.fields (n+j)=b.coeff j) :
    ∃ fuel : ℕ, ∃ v : Bool,
      let t := (step denseGcdUnitProgram)^[fuel] s
      t.pc=48 ∧ t.status=.running ∧ t.naturals 2=v.toNat ∧
      (v=true ↔ IsCoprime a b) ∧
      t.fieldOps≤s.fieldOps+((2*width b+4)*(width a+width b)+n+1) ∧ t.fieldSpace≤2*n+2 ∧
      t.naturals 0=width (packedGcd a b) ∧
      (∀ j<n, t.fields j=(packedGcd a b).coeff j) ∧ width (packedGcd a b)≤n := by
  classical
  let m := width b
  let t := gcdStep 6 s
  have head : t.pc=trimStart ∧ Layout t n m (2*n+2) ∧ t.naturals 0=n ∧
      t.fields=s.fields ∧ t.fieldOps=s.fieldOps := by
    simp [t,gcdStep,runCore,Function.iterate_succ_apply,step,denseRemainderBody,trimStart,
      nextNat,sp,rs,r0,r1,m]
    exact ⟨rfl,by simpa using r1,rfl,rfl,rfl,rfl,rfl,memLow,memHigh,by omega⟩
  obtain ⟨pc,layout,active,unchanged,cost⟩ := head
  have ad : ∀ i<n, t.fields i=a.coeff i := fun i hi ↦ (congrFun unchanged i).trans (left i hi)
  have bd : ∀ i<m, t.fields (n+i)=b.coeff i :=
    fun i hi ↦ (congrFun unchanged (n+i)).trans (right i hi)
  obtain ⟨k,starts,scanCost⟩ := trim_width (suffix:=gcdSuffix) n t pc layout active ha le_rfl rfl ad bd
  let u := gcdStep k t
  obtain ⟨j,endPC,endLayout,endActive,endFields,endWidth,endCost⟩ := gcd_preoutput_loop_rectangular m starts hb hbn rfl
  let z := gcdStep j u
  let len := 6+(k+j)
  have hRun : gcdStep len s=z := by
    dsimp only [len]
    rw [gcdStep_split 6,gcdStep_split k]
  have zPC : z.pc=44 := endPC
  have zRS : z.status=.running := endLayout.running
  have first : gcdUnitSteps len s=z := by
    rw [denseGcdUnit_same_prefix_steps s len (by rwa [hRun]) (by rw [hRun,zPC]),hRun]
  let w := width (packedGcd a b)
  let v := decide (w=1)
  let count := if w=1 then 3 else 2
  let q := gcdUnitSteps count z
  obtain ⟨qpc,qrs,qflag,qops,qspace⟩ := gcdUnit_branch z w zPC zRS endActive endLayout.three
  have qFlag : q.naturals 2=v.toNat := by
    change q.naturals 2 = _
    have fl : q.naturals 2=(if w=1 then 1 else 0) := qflag
    by_cases eq : w=1 <;> simp [v,eq,fl]
  have est : z.fieldOps≤s.fieldOps+((2*width b+4)*(width a+width b)+n+1) := by
    change u.fieldOps ≤ t.fieldOps+(n-width a)+1 at scanCost
    change z.fieldOps ≤ u.fieldOps+(2*width b+4)*(width a+width b) at endCost
    change t.fieldOps=s.fieldOps at cost
    omega
  refine ⟨len+count,v,?_⟩
  dsimp only
  have eq : (step denseGcdUnitProgram)^[len+count] s=q := by
    rw [Nat.add_comm]
    exact (Function.iterate_add_apply _ _ _ _).trans (congrArg _ first)
  rw [eq]
  refine ⟨qpc,qrs,qFlag,?_,?_,?_,?_,?_,endWidth⟩
  · change decide (w=1)=true ↔ IsCoprime a b
    rw [decide_eq_true_eq,width_unit]
    exact EuclideanDomain.gcd_isUnit_iff.trans isCoprime_comm
  · exact qops.le.trans est
  · exact qspace.le.trans endLayout.maxSpace
  · change (gcdUnitSteps count z).naturals 0=width (packedGcd a b)
    have w0 : z.naturals 0=w := endActive
    have n3 : z.naturals 3=1 := endLayout.three
    by_cases eq : w=1 <;>
      simp [count,Function.iterate_succ_apply,step,denseGcdUnitProgram,denseGcdProgram,
        denseRemainderBody,gcdSuffix,nextNat,zPC,zRS,w0,n3,eq,w]
  · intro i hi
    have same : (gcdUnitSteps count z).fields=z.fields := by
      have w0 : z.naturals 0=w := endActive
      have n3 : z.naturals 3=1 := endLayout.three
      by_cases eq : w=1 <;>
        simp [count,Function.iterate_succ_apply,step,denseGcdUnitProgram,denseGcdProgram,
          denseRemainderBody,gcdSuffix,nextNat,zPC,zRS,w0,n3,eq]
    exact (congrFun same i).trans (endFields i hi)

/-- The existing Euclidean comparator reaches its continuation with the active
gcd width and the actual gcd coefficients still present in its first bank. -/
theorem denseGcdUnitProgram_packed_from_state {F : Type*} [Field F]
    (s : State F) (n : ℕ) (a b : F[X]) (hb : b≠0)
    (ha : width a≤n) (hbn : width b≤n) (sp : s.pc=0) (rs : s.status=.running)
    (r0 : s.naturals 0=n) (r1 : s.naturals 1=width b)
    (memLow : n+width b≤s.fieldSpace) (memHigh : s.fieldSpace≤2*n+2)
    (left : ∀ j<n, s.fields j=a.coeff j)
    (right : ∀ j<width b, s.fields (n+j)=b.coeff j) :
    ∃ fuel : ℕ, ∃ v : Bool,
      let t := (step denseGcdUnitProgram)^[fuel] s
      t.pc=48 ∧ t.status=.running ∧ t.naturals 2=v.toNat ∧
      (v=true ↔ IsCoprime a b) ∧
      t.fieldOps≤s.fieldOps+((2*n+4)*(2*n)+n+1) ∧ t.fieldSpace≤2*n+2 ∧
      t.naturals 0=width (packedGcd a b) ∧
      (∀ j<n, t.fields j=(packedGcd a b).coeff j) ∧ width (packedGcd a b)≤n := by
  obtain ⟨fuel,v,pc,status,flag,correct,cost,space,active,coeffs,size⟩ :=
    denseGcdUnitProgram_packed_rectangular_from_state s n a b hb ha hbn sp rs r0 r1
      memLow memHigh left right
  have bound : (2 * width b + 4) * (width a + width b) ≤ (2 * n + 4) * (2 * n) :=
    Nat.mul_le_mul (by omega) (by omega)
  refine ⟨fuel,v,pc,status,flag,correct,cost.trans ?_,space,active,coeffs,size⟩
  omega

end ANTLocal.Ch17.LongRemainder
end


@[expose] public section
namespace ANTLocal.Ch17.BezoutColumn

open Polynomial ANTLocal.Computation.FieldRAM
open LongRemainder DenseBezout

/-- The dividend and its coefficient window have independent addresses. The
source window is scanned only as far as the current leading-term shift fits. -/
def windowTape (setup : ℕ) (suffix : Program) : Program :=
  let entry := 25+suffix.length
  (((denseRemainderBody.set 5 (.jump setup)).set 13 (.branchNatLt 7 1 14 entry) ++ suffix) ++
    [.natSub 14 18 8]) ++ block (entry+1) 20

theorem windowTape_branch (setup : ℕ) (suffix : Program) :
    (windowTape setup suffix)[13]?=some (.branchNatLt 7 1 14 (25+suffix.length)) := by
  simp [windowTape,denseRemainderBody]

theorem windowTape_width (setup : ℕ) (suffix : Program) :
    (windowTape setup suffix)[25+suffix.length]?=some (.natSub 14 18 8) := by
  let u := (denseRemainderBody.set 5 (.jump setup)).set 13 (.branchNatLt 7 1 14 (25+suffix.length)) ++ suffix
  have ul : u.length=25+suffix.length := by simp [u,show denseRemainderBody.length=25 from rfl,Nat.add_assoc]
  change ((u++[.natSub 14 18 8])++block (25+suffix.length+1) 20)[25+suffix.length]? = _
  rw [List.getElem?_append_left (by simp [ul]),List.getElem?_append_right (by omega),ul,Nat.sub_self]
  rfl

theorem windowTape_block (setup : ℕ) (suffix : Program) (i : ℕ)
    (h : i < (block (25+suffix.length+1) 20).length) :
    (windowTape setup suffix)[25+suffix.length+1+i]?=(block (25+suffix.length+1) 20)[i]? := by
  let u := ((denseRemainderBody.set 5 (.jump setup)).set 13 (.branchNatLt 7 1 14 (25+suffix.length)) ++ suffix) ++
    [.natSub 14 18 8]
  have ul : u.length=25+suffix.length+1 := by simp [u,show denseRemainderBody.length=25 from rfl,Nat.add_assoc]
  change (u++block (25+suffix.length+1) 20)[25+suffix.length+1+i]? = _
  rw [List.getElem?_append_right (by omega),ul,Nat.add_sub_cancel_left]

theorem windowTape_body (setup : ℕ) (suffix : Program) (i : ℕ) (hi : i < 25) (setupSlot : i≠5) (other : i≠13) :
    (windowTape setup suffix)[i]?=denseRemainderBody[i]? := by
  unfold windowTape
  dsimp only
  rw [List.getElem?_append_left (by simp [show denseRemainderBody.length=25 from rfl];omega),
    List.getElem?_append_left (by simp [show denseRemainderBody.length=25 from rfl];omega),
    List.getElem?_append_left (by simp [show denseRemainderBody.length=25 from rfl];omega),
    List.getElem?_set_ne other.symm,List.getElem?_set_ne setupSlot.symm]

theorem windowTape_suffix (setup : ℕ) (suffix : Program) (i : ℕ) (hi : i < suffix.length) :
    (windowTape setup suffix)[25+i]?=suffix[i]? := by
  unfold windowTape
  dsimp only
  rw [List.getElem?_append_left (by simp [show denseRemainderBody.length=25 from rfl];omega),
    List.getElem?_append_left (by simp [show denseRemainderBody.length=25 from rfl];omega),
    List.getElem?_append_right (by simp [show denseRemainderBody.length=25 from rfl]),
    List.length_set,List.length_set,show denseRemainderBody.length=25 from rfl,Nat.add_sub_cancel_left]

theorem windowTape_setup (setup : ℕ) (suffix : Program) :
    (windowTape setup suffix)[5]?=some (.jump setup) := by
  simp [windowTape,denseRemainderBody]

end ANTLocal.Ch17.BezoutColumn
end


@[expose] public section
namespace ANTLocal.Ch17.LongRemainder
open Polynomial ANTLocal.Computation.FieldRAM DenseBezout BezoutColumn

set_option maxHeartbeats 1600000

private noncomputable abbrev runWindow {F : Type*} [Field F]
    (setup : ℕ) (suffix : Program) (t : ℕ) (s : State F) := (step (windowTape setup suffix))^[t] s

private theorem runWindow_split {F : Type*} [Field F] (setup : ℕ) (suffix : Program) (i j : ℕ) (s : State F) :
    runWindow setup suffix (i+j) s=runWindow setup suffix j (runWindow setup suffix i s) := by
  rw [Nat.add_comm]; exact Function.iterate_add_apply ..

private theorem window_begin {F : Type*} [Field F] {s : State F}
    {a b : F[X]} {n m peak : ℕ} {setup : ℕ} {suffix : Program} (h : Starts s a b n m peak) (hb : b ≠ 0)
    (go : m ≤ width a) :
    Subtracts (runWindow setup suffix 7 s) a b (a.leadingCoeff / b.leadingCoeff)
      n m peak (width a) (width a-m) 0 ∧ (runWindow setup suffix 7 s).fieldOps = s.fieldOps+2 ∧
      (∀ j, 11≤j → (runWindow setup suffix 7 s).naturals j=s.naturals j) ∧
      (∀ j, n+m+2≤j → (runWindow setup suffix 7 s).fields j=s.fields j) := by
  classical
  let w := width a
  have hm : m = b.natDegree+1 := h.divisor_width.symm.trans (width_eq hb)
  have hw : 0 < w := by omega
  have ha : a ≠ 0 := width_pos.mp hw
  have wan : w = a.natDegree+1 := width_eq ha
  let u := runWindow setup suffix 4 s
  have head : u.pc=10 ∧ u.naturals=Function.update (Function.update
    (Function.update s.naturals 8 (w-m)) 9 (w-1)) 10 (n+m-1) ∧
    u.status=s.status ∧ u.fields=s.fields ∧ u.fieldOps=s.fieldOps ∧
    u.fieldSpace=s.fieldSpace := by
    simp [u,runWindow,Function.iterate_succ_apply,step,windowTape,denseRemainderBody,loopStart,
      nextNat,h.pc,h.layout.running,h.active,h.layout.one,h.layout.three,h.layout.five,not_lt.mpr go,w]
  obtain ⟨up,un,us,uf,uo,uw⟩ := head
  have leadA : s.fields (w-1) = a.leadingCoeff := by
    rw [h.dividend _ (by have := h.active_le; omega)]
    rw [show w-1=a.natDegree by omega,coeff_natDegree]
  have leadB : s.fields (n+m-1) = b.leadingCoeff := by
    rw [show n+m-1=n+(m-1) by omega,h.divisor _ (by omega)]
    rw [show m-1=b.natDegree by omega,coeff_natDegree]
  have nonzero : b.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hb
  have noAlias1 : w-1 ≠ n+m := by have := h.active_le; omega
  have comp : runWindow setup suffix 7 s = runWindow setup suffix 3 u := runWindow_split setup suffix 4 3 _
  rw [comp]
  have tail : (runWindow setup suffix 3 u).pc = subtractStart ∧
      (runWindow setup suffix 3 u).status = .running ∧
      (runWindow setup suffix 3 u).naturals = Function.update u.naturals 7 0 ∧
      (runWindow setup suffix 3 u).fields = Function.update s.fields (n+m) (a.leadingCoeff / b.leadingCoeff) ∧
      (runWindow setup suffix 3 u).fieldOps=s.fieldOps+2 ∧
      (runWindow setup suffix 3 u).fieldSpace = max s.fieldSpace (n+m+1) := by
    simp [runWindow,Function.iterate_succ_apply,step,windowTape,denseRemainderBody,subtractStart,nextNat,
      nextField,touch,up,un,us,uf,uo,uw,h.layout.running,h.layout.five,
      leadA,leadB,nonzero,Function.update_of_ne noAlias1,div_eq_mul_inv,Nat.add_assoc]
    have := h.active_le
    omega
  obtain ⟨tp,ts,tn,tf,to',tw⟩ := tail
  refine ⟨⟨tp,⟨ts,?_,?_,?_,?_,?_,?_,?_,?_,h.layout.capacity⟩,?_,?_,?_,?_,?_,?_⟩,to',?_,?_⟩
  · simp [tn,un,h.layout.one]
  · simp [tn,un,h.layout.two]
  · simp [tn,un,h.layout.three]
  · simp [tn,un,h.layout.four]
  · simp [tn,un,h.layout.five]
  · simp [tn,un,h.layout.six]
  · rw [tw]; omega
  · have space := h.layout.maxSpace; have capacity := h.layout.capacity; rw [tw]; omega
  · simp [tn,un,h.active]
  · simp [tn]
  · simp [tn,un,w]
  · simp [tf]
  · intro j hj
    simp [tf,Function.update_of_ne (show j ≠ n+m by omega),h.dividend j hj,trimValue]
  · intro j hj
    simp [tf,Function.update_of_ne (show n+j ≠ n+m by omega),h.divisor j hj]
  · intro i hi
    simp only [tn,un,Function.update_of_ne (show i≠7 by omega),
      Function.update_of_ne (show i≠10 by omega),Function.update_of_ne (show i≠9 by omega),
      Function.update_of_ne (show i≠8 by omega)]
  · intro i hi
    rw [tf,Function.update_of_ne (show i≠n+m by omega)]


private theorem window_subtract {F : Type*} [Field F] {s : State F}
    {a b : F[X]} {c : F} {n m peak w d i : ℕ} {setup : ℕ} {suffix : Program}
    (h : Subtracts s a b c n m peak w d i) (bounds : d+m ≤ n) (hi : i<m) :
    Subtracts (runWindow setup suffix 7 s) a b c n m peak w d (i+1) ∧
      (runWindow setup suffix 7 s).fieldOps = s.fieldOps+2 ∧
      (∀ j, 11≤j → (runWindow setup suffix 7 s).naturals j=s.naturals j) ∧
      (∀ j, n+m+2≤j → (runWindow setup suffix 7 s).fields j=s.fields j) := by
  classical
  let t := runWindow setup suffix 3 s
  have head : t.pc=16 ∧
      t.naturals=Function.update (Function.update s.naturals 9 (d+i)) 10 (n+i) ∧
      t.status=s.status ∧ t.fields=s.fields ∧ t.fieldOps=s.fieldOps ∧ t.fieldSpace=s.fieldSpace := by
    simp [t,runWindow,Function.iterate_succ_apply,step,windowTape,denseRemainderBody,subtractStart,
      nextNat,h.pc,h.layout.running,h.index,h.layout.one,h.shift,h.layout.four,hi]
  obtain ⟨tp,tn,ts,tf,to',tw⟩ := head
  let result := Function.update (Function.update s.fields (n+m+1) (c*b.coeff i))
      (d+i) (a.coeff (d+i)-c*b.coeff i)
  have he : s.fields (d+i) = a.coeff (d+i) := by
    rw [h.dividend _ (by omega)]
    simp [trimValue]
  have hiTmp : d+i ≠ n+m+1 := by omega
  have hs₁ : d+i+1 ≤ n+m+2 := by omega
  have hs₂ : n+i+1 ≤ n+m+2 := by omega
  have comp : runWindow setup suffix 7 s = runWindow setup suffix 4 t := runWindow_split setup suffix 3 4 _
  rw [comp]
  have tail : (runWindow setup suffix 4 t).pc = subtractStart ∧ (runWindow setup suffix 4 t).status = .running ∧
      (runWindow setup suffix 4 t).naturals = Function.update t.naturals 7 (i+1) ∧
      (runWindow setup suffix 4 t).fields = result ∧ (runWindow setup suffix 4 t).fieldOps = s.fieldOps+2 ∧
      (runWindow setup suffix 4 t).fieldSpace = max s.fieldSpace (n+m+2) := by
    simp [runWindow,Function.iterate_succ_apply,step,windowTape,denseRemainderBody,subtractStart,nextNat,
      nextField,touch,tp,tn,ts,tf,to',tw,h.layout.running,h.layout.five,h.layout.six,h.layout.three,
      h.index,h.ratio,h.divisor i hi,result,he,Function.update_of_ne hiTmp,
      Nat.add_assoc]
    constructor
    · rw [Function.update_of_ne (show d+i ≠ n+(m+1) by omega),he]
    · rw [Nat.max_eq_left (show i+1 ≤ m+2 by omega),
        Nat.max_eq_left (show d+(i+1) ≤ n+(m+2) by omega)]
  obtain ⟨up,us,un,uf,uo,uw⟩ := tail
  refine ⟨⟨up,⟨us,?_,?_,?_,?_,?_,?_,?_,?_,h.layout.capacity⟩,?_,?_,?_,?_,?_,?_⟩,uo,?_,?_⟩
  · simp [un,tn,h.layout.one]
  · simp [un,tn,h.layout.two]
  · simp [un,tn,h.layout.three]
  · simp [un,tn,h.layout.four]
  · simp [un,tn,h.layout.five]
  · simp [un,tn,h.layout.six]
  · rw [uw]; omega
  · have space := h.layout.maxSpace; have capacity := h.layout.capacity; rw [uw]; omega
  · simp [un,tn,h.active]
  · simp [un]
  · simp [un,tn,h.shift]
  · simp [uf,result,Function.update_of_ne (show n+m ≠ d+i by omega),h.ratio]
  · intro j hj
    by_cases hd : j = d+i
    · subst j
      simp [uf,result,trimValue]
    · have htmp : j ≠ n+m+1 := by omega
      have he : (d≤j ∧ j<d+(i+1)) ↔ (d≤j ∧ j<d+i) := by omega
      simp only [uf,result,Function.update_of_ne hd,Function.update_of_ne htmp,h.dividend j hj,
        trimValue,he]
  · intro j hj
    simp [uf,result,Function.update_of_ne (show n+j ≠ d+i by omega),
      Function.update_of_ne (show n+j ≠ n+m+1 by omega),h.divisor j hj]
  · intro j hj
    simp only [un,tn,Function.update_of_ne (show j≠7 by omega),
      Function.update_of_ne (show j≠10 by omega),Function.update_of_ne (show j≠9 by omega)]
  · intro j hj
    simp only [uf,result,Function.update_of_ne (show j≠d+i by omega),
      Function.update_of_ne (show j≠n+m+1 by omega)]


private theorem window_subtract_all {F : Type*} [Field F] {a b : F[X]} {c : F}
    {n m peak w d : ℕ} {setup : ℕ} {suffix : Program} (bounds : d+m ≤ n) (k : ℕ) (s : State F) (i : ℕ)
    (rest : i+k=m) (h : Subtracts s a b c n m peak w d i) :
    Subtracts (runWindow setup suffix (7*k) s) a b c n m peak w d m ∧
      (runWindow setup suffix (7*k) s).fieldOps = s.fieldOps+2*k ∧
      (∀ j, 11≤j → (runWindow setup suffix (7*k) s).naturals j=s.naturals j) ∧
      (∀ j, n+m+2≤j → (runWindow setup suffix (7*k) s).fields j=s.fields j) := by
  induction k generalizing s i with
  | zero =>
    have eq : i=m := by omega
    subst i
    exact ⟨h,rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  | succ k ih =>
    have hi : i<m := by omega
    obtain ⟨u,cost,keepNats,keepFields⟩ := window_subtract h bounds hi
    rw [show 7*(k+1) = 7+7*k by omega,runWindow_split setup suffix]
    obtain ⟨v,cost',restNats,restFields⟩ := ih (runWindow setup suffix 7 s) (i+1) (by omega) u
    exact ⟨v,by omega,fun j hj => (restNats j hj).trans (keepNats j hj),
      fun j hj => (restFields j hj).trans (keepFields j hj)⟩

private theorem window_trim {F : Type*} [Field F] {a b : F[X]} {n m peak : ℕ} {setup : ℕ} {suffix : Program}
    (k : ℕ) (s : State F) (pc : s.pc=trimStart) (layout : Layout s n m peak)
    (active : s.naturals 0 = k) (hw : width a ≤ k) (hn : k ≤ n)
    (hm : width b=m) (dividend : ∀ i<n, s.fields i=a.coeff i)
    (divisor : ∀ i<m, s.fields (n+i)=b.coeff i) :
    ∃ fuel, Starts (runWindow setup suffix fuel s) a b n m peak ∧
      (runWindow setup suffix fuel s).fieldOps ≤ s.fieldOps+(k-width a)+1 ∧
      (runWindow setup suffix fuel s).fields=s.fields ∧
      (∀ j, 11≤j → (runWindow setup suffix fuel s).naturals j=s.naturals j) := by
  classical
  induction k generalizing s with
  | zero =>
    have wzero : width a=0 := Nat.eq_zero_of_le_zero hw
    let u := runWindow setup suffix 1 s
    have h : u.pc=loopStart ∧ u.status=s.status ∧ u.naturals=s.naturals ∧
        u.fields=s.fields ∧ u.fieldSpace=s.fieldSpace ∧ u.fieldOps=s.fieldOps := by
      simp [u,runWindow,step,windowTape,denseRemainderBody,trimStart,loopStart,pc,layout.running,active,layout.two]
    obtain ⟨up,us,ur,uf,uw,uo⟩ := h
    refine ⟨1,?_⟩
    change Starts u a b n m peak ∧ u.fieldOps ≤ _ ∧ u.fields=s.fields ∧ _
    refine ⟨⟨up,⟨us.trans layout.running,?_,?_,?_,?_,?_,?_,?_,?_,layout.capacity⟩,?_,?_,hm,?_,?_⟩,?_,uf,?_⟩
    · simpa [ur] using layout.one
    · simpa [ur] using layout.two
    · simpa [ur] using layout.three
    · simpa [ur] using layout.four
    · simpa [ur] using layout.five
    · simpa [ur] using layout.six
    · simpa [uw] using layout.minSpace
    · simpa [uw] using layout.maxSpace
    · rw [ur,active,wzero]
    · omega
    · simpa [uf] using dividend
    · simpa [uf] using divisor
    · rw [uo];omega
    · intro j hj; exact congrFun ur j
  | succ k ih =>
    let t := runWindow setup suffix 2 s
    have small : k < n := by omega
    have hs : k+1 ≤ s.fieldSpace := by have := layout.minSpace;omega
    have h : t.pc=22 ∧ t.status=s.status ∧ t.naturals=Function.update s.naturals 9 k ∧
        t.fields=s.fields ∧ t.fieldSpace=s.fieldSpace ∧ t.fieldOps=s.fieldOps := by
      simp [t,runWindow,Function.iterate_succ_apply,step,windowTape,denseRemainderBody,trimStart,
        nextNat,pc,layout.running,active,layout.two,layout.three]
    obtain ⟨tp,ts,tr,tf,tw,to'⟩ := h
    have eqcoeff := dividend k small
    by_cases hw' : width a = k+1
    · have ha : a ≠ 0 := width_pos.mp (by omega)
      have hdeg : a.natDegree=k := by rw [width_eq ha] at hw';omega
      have nz : a.coeff k ≠ 0 := by rw [← hdeg]; exact leadingCoeff_ne_zero.mpr ha
      let u := runWindow setup suffix 1 t
      have hu : u.pc=loopStart ∧ u.status=.running ∧ u.naturals=t.naturals ∧
          u.fields=s.fields ∧ u.fieldSpace=s.fieldSpace ∧ u.fieldOps=s.fieldOps+1 := by
        simp [u,runWindow,step,windowTape,denseRemainderBody,touch,loopStart,tp,ts,tr,tf,tw,to',
          layout.running,eqcoeff,nz,Nat.max_eq_left hs]
      obtain ⟨up,us,ur,uf,uw,uo⟩ := hu
      refine ⟨2+1,?_⟩
      rw [runWindow_split setup suffix]
      change Starts u a b n m peak ∧ u.fieldOps ≤ _ ∧ u.fields=s.fields ∧ _
      refine ⟨⟨up,⟨us,?_,?_,?_,?_,?_,?_,?_,?_,layout.capacity⟩,?_,?_,hm,?_,?_⟩,?_,uf,?_⟩
      · simpa [ur,tr] using layout.one
      · simpa [ur,tr] using layout.two
      · simpa [ur,tr] using layout.three
      · simpa [ur,tr] using layout.four
      · simpa [ur,tr] using layout.five
      · simpa [ur,tr] using layout.six
      · simpa [uw] using layout.minSpace
      · simpa [uw] using layout.maxSpace
      · simp [ur,tr,active,hw']
      · omega
      · simpa [uf] using dividend
      · simpa [uf] using divisor
      · rw [uo];omega
      · intro j hj
        rw [ur,tr,Function.update_of_ne (show j≠9 by omega)]
    · have hbelow : width a ≤ k := by omega
      have zero := coeff_when_past a k hbelow
      let u := runWindow setup suffix 3 t
      have hu : u.pc=trimStart ∧ u.status=.running ∧
          u.naturals=Function.update t.naturals 0 k ∧
          u.fields=s.fields ∧ u.fieldSpace=s.fieldSpace ∧ u.fieldOps=s.fieldOps+1 := by
        simp [u,runWindow,Function.iterate_succ_apply,step,windowTape,denseRemainderBody,nextNat,touch,trimStart,
          tp,ts,tr,tf,tw,to',layout.running,eqcoeff,zero,Nat.max_eq_left hs,active,layout.three]
      obtain ⟨up,us,ur,uf,uw,uo⟩ := hu
      have lu : Layout u n m peak := ⟨us,
        by simpa [ur,tr] using layout.one,
        by simpa [ur,tr] using layout.two,
        by simpa [ur,tr] using layout.three,
        by simpa [ur,tr] using layout.four,
        by simpa [ur,tr] using layout.five,
        by simpa [ur,tr] using layout.six,
        by simpa [uw] using layout.minSpace,
        by simpa [uw] using layout.maxSpace,layout.capacity⟩
      obtain ⟨fuel,post,ops,finalFields,finalNats⟩ := ih u up lu (by simp [ur]) hbelow (by omega)
        (by simpa [uf] using dividend) (by simpa [uf] using divisor)
      refine ⟨(2+3)+fuel,?_⟩
      rw [runWindow_split setup suffix,runWindow_split setup suffix 2 3]
      change Starts (runWindow setup suffix fuel u) a b n m peak ∧
        (runWindow setup suffix fuel u).fieldOps ≤ s.fieldOps+(k+1-width a)+1 ∧
        (runWindow setup suffix fuel u).fields=s.fields ∧ _
      refine ⟨post,by rw [uo] at ops; omega,finalFields.trans uf,?_⟩
      intro j hj
      rw [finalNats j hj,ur,tr,Function.update_of_ne (show j≠0 by omega),
        Function.update_of_ne (show j≠9 by omega)]
end ANTLocal.Ch17.LongRemainder
end


@[expose] public section
namespace ANTLocal.Ch17.LongRemainder
open Polynomial ANTLocal.Computation.FieldRAM DenseBezout BezoutColumn

/-- Physical loop-header state for the remainder and the right Bézout column.
The row widths are distinct from their equal-size coefficient capacities. -/
structure WindowStart {F : Type*} [Field F] (s : State F)
    (N M : ℕ) (a b p q : F[X]) : Prop where
  pc : s.pc=6
  running : s.status=.running
  active : s.naturals 0=width a
  divisorWidth : s.naturals 1=width b
  zero : s.naturals 2=0
  one : s.naturals 3=1
  divisorBase : s.naturals 4=N
  ratio : s.naturals 5=N+width b
  scratch : s.naturals 6=N+width b+1
  leftBase : s.naturals 12=2*N+2
  rightBase : s.naturals 13=2*N+2+M
  cap : s.naturals 18=M
  minSpace : N+width b ≤ s.fieldSpace
  maxSpace : s.fieldSpace ≤ 2*N+2+2*M
  leftFit : width a ≤ N
  rightFit : width b ≤ N
  leftCross : width p+width b ≤ M
  rightCross : width q+width a ≤ M
  left : ∀ i < N, s.fields i=a.coeff i
  right : ∀ i < width b, s.fields (N+i)=b.coeff i
  pBank : ∀ i < M, s.fields (2*N+2+i)=p.coeff i
  qBank : ∀ i < M, s.fields (2*N+2+M+i)=q.coeff i

private theorem WindowStart.core {F : Type*} [Field F] {s : State F}
    {N M : ℕ} {a b p q : F[X]} (h : WindowStart s N M a b p q) :
    Starts s a b N (width b) (2*N+2+2*M) := by
  exact ⟨h.pc,⟨h.running,h.divisorWidth,h.zero,h.one,h.divisorBase,h.ratio,h.scratch,
    h.minSpace,h.maxSpace,by have := h.rightFit; omega⟩,h.active,h.leftFit,rfl,h.left,h.right⟩

private theorem fieldSpace_fold (l : List ℕ) (n : ℕ) :
    n ≤ l.foldl (fun hi a : ℕ => max hi (a+1)) n := by
  induction l generalizing n with
  | nil => rfl
  | cons a l ih =>
    simpa only [List.foldl_cons] using (le_max_left n (a+1)).trans (ih (max n (a+1)))

private theorem step_fieldSpace_increases {F : Type*} [Field F] (code : Program) (s : State F) :
    s.fieldSpace≤(step code s).fieldSpace := by
  classical
  by_cases live : s.status=.running
  · cases hit : code[s.pc]? with
    | none => simp [step,live,hit]
    | some ins =>
      cases ins <;> simp only [step,hit,live,ne_self_iff_false,if_false] <;>
        first
        | exact Nat.le_refl _
        | exact le_max_left _ _
        | exact fieldSpace_fold _ _
        | split <;> first | exact Nat.le_refl _ | exact fieldSpace_fold _ _
  · simp [step,live]

private theorem runWindow_fieldSpace_increases {F : Type*} [Field F]
    (setup : ℕ) (suffix : Program) (fuel : ℕ) (s : State F) :
    s.fieldSpace≤(runWindow setup suffix fuel s).fieldSpace := by
  induction fuel generalizing s with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [show k+1=1+k by omega,runWindow_split setup suffix 1 k]
    exact (step_fieldSpace_increases (windowTape setup suffix) s).trans (ih _)

private theorem window_prepare {F : Type*} [Field F] {s : State F}
    {setup : ℕ} {suffix : Program} {M d : ℕ}
    (pc : s.pc=13) (live : s.status=.running) (stop : s.naturals 7=s.naturals 1)
    (cap : s.naturals 18=M) (shift : s.naturals 8=d) :
    let z := runWindow setup suffix 2 s
    z.pc=25+suffix.length+1 ∧ z.status=.running ∧ z.naturals 14=M-d ∧
      z.fields=s.fields ∧ z.fieldSpace=s.fieldSpace ∧ z.fieldOps=s.fieldOps ∧
      (∀ i, i ≠ 14 → z.naturals i=s.naturals i) := by
  dsimp only
  simp only [runWindow,show 2=1+1 by decide,Function.iterate_add_apply,Function.iterate_one]
  simp [step,pc,live,stop,windowTape_branch,windowTape_width,nextNat,cap,shift]
  intro i hi
  exact Function.update_of_ne hi _ _

set_option maxHeartbeats 1900000 in
-- The elapsed times stand for actual subruns on a shared instruction tape.
theorem window_cancel {F : Type*} [Field F] {s : State F}
    {N M : ℕ} {a b p q : F[X]}
    (setup : ℕ) (suffix : Program) (h : WindowStart s N M a b p q) (hb : b ≠ 0)
    (go : width b ≤ width a) :
    let u := quotientTerm a b
    let r := a-u*b
    ∃ fuel, let z := (step (windowTape setup suffix))^[fuel] s
      WindowStart z N M r b (p-u*q) q ∧ width r < width a ∧
      z.fieldOps ≤ s.fieldOps+(2*N+2*M+3)+(width a-width r) := by
  let m := width b
  let w := width a
  let d := w-m
  let L := 2*N+2
  let R := L+M
  let P := L+2*M
  let c := a.leadingCoeff/b.leadingCoeff
  let u := quotientTerm a b
  let r := a-u*b
  have wpos : 0 < w := (width_pos.mpr hb).trans_le go
  have mpos : 0 < m := width_pos.mpr hb
  have ha : a ≠ 0 := width_pos.mp wpos
  have wg : w ≤ N := h.leftFit
  have wm : m ≤ N := h.rightFit
  have bound : d+m=w := Nat.sub_add_cancel go
  have degree : d=a.natDegree-b.natDegree := by
    change width a-width b=_
    rw [width_eq ha,width_eq hb]
    omega
  have monomialEq : monomial d c=u := by simp only [u,quotientTerm,←degree,c]
  have drops : width r < w := cancel_drops hb go
  have sourceFit : width q ≤ M-d := by
    have fit : width q+w ≤ M := h.rightCross
    omega
  have newLeft : width (p-u*q)+m ≤ M := by
    have pBound : width p+m ≤ M := h.leftCross
    have shiftBound : width (u*q) ≤ d+width q := by
      rw [←monomialEq]
      exact width_shift d c q
    have pw := width_sub p (u*q)
    have qBound : width q+w ≤ M := h.rightCross
    omega
  let head := runWindow setup suffix 7 s
  obtain ⟨headOK,headCost,headNat,headField⟩ :=
    window_begin (setup:=setup) (suffix:=suffix) h.core hb go
  let divFuel := 7+7*m
  let middle := runWindow setup suffix divFuel s
  obtain ⟨midOK,midCost,midNat,midField⟩ :=
    window_subtract_all (setup:=setup) (suffix:=suffix) (show d+m ≤ N by omega) m head 0
      (Nat.zero_add m) headOK
  have mEq : middle=runWindow setup suffix (7*m) head := runWindow_split setup suffix 7 (7*m) s
  have old : Subtracts middle a b c N m P w d m := mEq.symm ▸ midOK
  have midReg (i : ℕ) (hi : 11 ≤ i) : middle.naturals i=s.naturals i := by
    rw [mEq]
    exact (midNat i hi).trans (headNat i hi)
  have midMem (i : ℕ) (hi : N+m+2 ≤ i) : middle.fields i=s.fields i := by
    rw [mEq]
    exact (midField i hi).trans (headField i hi)
  have prepPC : middle.pc=13 := old.pc
  have prepStop : middle.naturals 7=middle.naturals 1 := old.index.trans old.layout.one.symm
  let prep := runWindow setup suffix 2 middle
  obtain ⟨pp,live,p14,pMem,pSpace,pCost,pNat⟩ :=
    window_prepare (setup:=setup) (suffix:=suffix) (s:=middle) prepPC old.layout.running prepStop
      ((midReg 18 (by decide)).trans h.cap) old.shift
  have beforeRegs : BezoutColumn.Layout prep L R (M-d) d (N+m) (N+m+1) :=
    ⟨live,(pNat 3 (by decide)).trans old.layout.three,(pNat 5 (by decide)).trans old.layout.five,
      (pNat 6 (by decide)).trans old.layout.six,(pNat 8 (by decide)).trans old.shift,
      (pNat 12 (by decide)).trans ((midReg 12 (by decide)).trans h.leftBase),
      (pNat 13 (by decide)).trans ((midReg 13 (by decide)).trans h.rightBase),p14⟩
  have wLe : w ≤ M := (Nat.le_add_left w (width q)).trans h.rightCross
  have dLe : d ≤ M := (Nat.sub_le w m).trans wLe
  have scanRoom : d+(M-d) ≤ M := by rw [Nat.add_comm,Nat.sub_add_cancel dLe]
  have geometry : BezoutColumn.Bounds L R M (M-d) d (N+m) (N+m+1) P := by
    dsimp [L,R,P]
    exact ⟨scanRoom,by omega,by omega,Or.inl le_rfl,by omega,by omega⟩
  have pSpace' : prep.fieldSpace ≤ P := pSpace.trans_le old.layout.maxSpace
  have pRatio : prep.fields (N+m)=c := (congrFun pMem _).trans old.ratio
  have dest (i : ℕ) (hi : i < M) : prep.fields (L+i)=p.coeff i :=
    (congrFun pMem _).trans ((midMem _ (by dsimp [L]; omega)).trans (h.pBank i hi))
  have src (i : ℕ) (hi : i < M-d) : prep.fields (R+i)=q.coeff i :=
    (congrFun pMem _).trans ((midMem _ (by dsimp [R,L]; omega)).trans (h.qBank i (by omega)))
  let columnFuel := 2+8*(M-d)
  let column := runWindow setup suffix columnFuel prep
  obtain ⟨pc,rs,nat,lp,rp,_,frame,colCost,space⟩ :=
    block_executes (windowTape_block setup suffix) beforeRegs geometry pp pSpace' pRatio dest src
      (fun i hi => coeff_when_past q i (sourceFit.trans hi))
  have colMem (i : ℕ) (hi : i < N+m) : column.fields i=middle.fields i :=
    (frame i (by omega) (Or.inl (by dsimp [L]; omega))).trans (congrFun pMem _)
  have cn (i : ℕ) (hi : i < 14 ∨ 17 < i) : column.naturals i=middle.naturals i :=
    (nat i (by omega)).trans (pNat i (by omega))
  have within : N+m ≤ column.fieldSpace :=
    (old.layout.minSpace.trans_eq pSpace.symm).trans (runWindow_fieldSpace_increases setup suffix columnFuel prep)
  have lay : LongRemainder.Layout column N m P :=
    ⟨rs,(cn 1 (.inl (by decide))).trans old.layout.one,(cn 2 (.inl (by decide))).trans old.layout.two,
      (cn 3 (.inl (by decide))).trans old.layout.three,(cn 4 (.inl (by decide))).trans old.layout.four,
      (cn 5 (.inl (by decide))).trans old.layout.five,(cn 6 (.inl (by decide))).trans old.layout.six,
      within,space,old.layout.capacity⟩
  have colLeft (i : ℕ) (hi : i < N) : column.fields i=r.coeff i := by
    rw [colMem i (by omega),old.dividend i hi,show m=width b from rfl,trimValue_coeff,monomialEq]
  have colRight (i : ℕ) (hi : i < m) : column.fields (N+i)=b.coeff i :=
    (colMem _ (by omega)).trans (old.divisor i hi)
  have colP (i : ℕ) (hi : i < M) : column.fields (L+i)=(p-u*q).coeff i := by
    have eq := lp i hi
    rw [monomialEq] at eq
    exact eq
  have colQ (i : ℕ) (hi : i < M) : column.fields (R+i)=q.coeff i :=
    (frame _ (by dsimp [R,L];omega) (Or.inr (by dsimp [R];omega))).trans
      ((congrFun pMem _).trans ((midMem _ (by dsimp [R,L];omega)).trans (h.qBank i hi)))
  obtain ⟨trimFuel,final,trimCost,fieldEq,trimNat⟩ :=
    window_trim (setup:=setup) (suffix:=suffix) w column pc lay ((cn 0 (.inl (by decide))).trans old.active)
      drops.le wg rfl colLeft colRight
  let z := runWindow setup suffix trimFuel column
  have oldNats (i : ℕ) (hi : i=12 ∨ i=13 ∨ i=18) : z.naturals i=s.naturals i :=
    (trimNat i (by omega)).trans ((cn i (by omega)).trans (midReg i (by omega)))
  have next : WindowStart z N M r b (p-u*q) q :=
    ⟨final.pc,final.layout.running,final.active,final.layout.one,final.layout.two,final.layout.three,
      final.layout.four,final.layout.five,final.layout.six,(oldNats 12 (by decide)).trans h.leftBase,
      (oldNats 13 (by decide)).trans h.rightBase,(oldNats 18 (by decide)).trans h.cap,
      final.layout.minSpace,final.layout.maxSpace,final.active_le,h.rightFit,newLeft,by
        have old := h.rightCross; omega,
      final.dividend,final.divisor,
      fun i hi => (congrFun fieldEq _).trans (colP i hi),
      fun i hi => (congrFun fieldEq _).trans (colQ i hi)⟩
  let elapsed := divFuel+(2+(columnFuel+trimFuel))
  have joined : (step (windowTape setup suffix))^[elapsed] s=z := by
    change runWindow setup suffix (divFuel+(2+(columnFuel+trimFuel))) s=z
    rw [runWindow_split setup suffix divFuel,runWindow_split setup suffix 2,
      runWindow_split setup suffix columnFuel]
  refine ⟨elapsed,?_⟩
  dsimp only
  rw [joined]
  change WindowStart z N M r b (p-u*q) q ∧ width r < w ∧
    z.fieldOps ≤ s.fieldOps+(2*N+2*M+3)+(w-width r)
  change head.fieldOps=s.fieldOps+2 at headCost
  change (runWindow setup suffix (7*m) head).fieldOps=head.fieldOps+2*m at midCost
  have midOps : middle.fieldOps=head.fieldOps+2*m := mEq ▸ midCost
  have prepOps : prep.fieldOps=middle.fieldOps := pCost
  have columnOps : column.fieldOps=prep.fieldOps+2*(M-d) := colCost
  change z.fieldOps ≤ column.fieldOps+(w-width r)+1 at trimCost
  exact ⟨next,drops,by omega⟩

end ANTLocal.Ch17.LongRemainder
end


@[expose] public section
namespace ANTLocal.Ch17.LongRemainder
open ANTLocal.Computation.FieldRAM DenseBezout BezoutColumn

/-- A trimmed remainder smaller than its divisor selects the row-exchange
continuation. No field operation or register changes on this route. -/
theorem window_exit_small {F : Type*} [Field F] (setup : ℕ) (suffix : Program)
    {s : State F} {N M : ℕ} {a b p q : Polynomial F}
    (ready : WindowStart s N M a b p q) (small : width a < width b) :
    step (windowTape setup suffix) s={s with pc:=25} := by
  have found : (windowTape setup suffix)[6]?=some (.branchNatLt 0 1 25 7) := by
    rw [windowTape_body setup suffix 6 (by decide) (by decide) (by decide)]
    rfl
  simp [step,ready.pc,ready.running,found,ready.active,ready.divisorWidth,small]

end ANTLocal.Ch17.LongRemainder
end


@[expose] public section
namespace ANTLocal.Ch17.LongRemainder
open Polynomial ANTLocal.Computation.FieldRAM DenseBezout BezoutColumn

private theorem quotient_split {F : Type*} [Field F] {a b : F[X]} (hb : b≠0) (u : F[X]) :
    let r := a-u*b
    a%b=r%b ∧ a/b=u+r/b := by
  let r := a-u*b
  have modEq : a%b=r%b := mod_eq_of_dvd_sub (show b∣a-r from ⟨u,by dsimp [r];ring⟩)
  refine ⟨modEq,?_⟩
  apply mul_right_cancel₀ hb
  have sa := EuclideanDomain.mod_add_div a b
  have sr := EuclideanDomain.mod_add_div r b
  dsimp [r] at *
  linear_combination sa - sr - modEq

private theorem windowDivision_worker {F : Type*} [Field F]
    (setup : ℕ) (suffix : Program) (w : ℕ)
    {s : State F} {N M : ℕ} {a b p q : F[X]}
    (h : WindowStart s N M a b p q) (hb : b≠0) (hw : width a=w) :
    ∃ fuel, let z := runWindow setup suffix fuel s
      WindowStart z N M (a%b) b (p-(a/b)*q) q ∧ width (a%b)<width b ∧
      z.fieldOps≤s.fieldOps+(2*N+2*M+3)*(w+1-width b)+(w-width (a%b)) := by
  induction w using Nat.strong_induction_on generalizing s a p with
  | h w ih =>
    by_cases small : w<width b
    · have l : a.degree<b.degree := width_lt_iff.mp (by rwa [hw])
      have rem : a%b=a := (mod_eq_self_iff hb).mpr l
      have div : a/b=0 := by
        apply mul_right_cancel₀ hb
        have eq := EuclideanDomain.mod_add_div a b
        rw [rem] at eq
        linear_combination eq
      rw [rem,div,zero_mul,sub_zero]
      refine ⟨0,h,by rwa [hw],?_⟩
      change s.fieldOps≤s.fieldOps+_+_
      omega
    · have large : width b≤width a := by omega
      let u := quotientTerm a b
      let r := a-u*b
      obtain ⟨k,hs,lt,upper⟩ := window_cancel setup suffix h hb large
      have lt' : width r<w := by rwa [← hw]
      obtain ⟨modEq,divEq⟩ := quotient_split (a:=a) hb u
      obtain ⟨j,finished,less,limit⟩ := ih (width r) lt' hs rfl
      have coeffEq : (p-u*q)-(r/b)*q = p-(a/b)*q := by rw [divEq];ring
      refine ⟨k+j,?_⟩
      dsimp only
      rw [runWindow_split setup suffix,modEq,←coeffEq]
      refine ⟨finished,less,?_⟩
      let B := 2*N+2*M+3
      have slots : (width r+1-width b)+1 ≤ w+1-width b := by omega
      have stepBound := Nat.mul_le_mul_left B slots
      rw [Nat.mul_add,Nat.mul_one] at stepBound
      let mid := runWindow setup suffix k s
      let final := runWindow setup suffix j mid
      change final.fieldOps ≤ s.fieldOps+B*(w+1-width b)+(w-width (r%b))
      change mid.fieldOps ≤ s.fieldOps+B+(width a-width r) at upper
      change final.fieldOps ≤ mid.fieldOps+B*(width r+1-width b)+(width r-width (r%b)) at limit
      have last : width (r%b)≤width r := remainder_width_le r b hb
      omega

/-- Run the repeated cancellation on one tape and hand the two physical rows
to the caller's suffix. The right column contains the same polynomial update
as exact Euclidean division. -/
theorem windowDivision_exit {F : Type*} [Field F]
    (setup : ℕ) (suffix : Program) (s : State F) (N M : ℕ) (a b p q : F[X])
    (h : WindowStart s N M a b p q) (hb : b≠0) :
    ∃ fuel, let z := (step (windowTape setup suffix))^[fuel] s
      z.pc=25 ∧ WindowStart {z with pc:=6} N M (a%b) b (p-(a/b)*q) q ∧
        width (a%b)<width b ∧ z.fieldOps≤s.fieldOps+
          (2*N+2*M+3)*(width a+1-width b)+(width a-width (a%b)) := by
  obtain ⟨fuel,ready,less,cost⟩ := windowDivision_worker setup suffix (width a) h hb rfl
  let t := runWindow setup suffix fuel s
  have ins : (windowTape setup suffix)[6]?=some (.branchNatLt 0 1 25 7) := by
    rw [windowTape_body setup suffix 6 (by decide) (by decide) (by decide)]
    rfl
  have last : step (windowTape setup suffix) t={t with pc:=25} := by
    have ht : WindowStart t N M (a%b) b (p-(a/b)*q) q := ready
    simp [step,ht.pc,ht.running,ins,ht.active,ht.divisorWidth,less]
  have restore : {t with pc:=6} = t := by
    have pc : t.pc=6 := ready.pc
    rw [←pc]
  have joined : (step (windowTape setup suffix))^[fuel+1] s={t with pc:=25} := by
    change runWindow setup suffix (fuel+1) s=_
    rw [runWindow_split setup suffix fuel 1]
    exact last
  refine ⟨fuel+1,?_⟩
  dsimp only
  rw [joined]
  refine ⟨rfl,?_,less,cost⟩
  change WindowStart {t with pc:=6} N M (a%b) b (p-(a/b)*q) q
  rwa [restore]

end ANTLocal.Ch17.LongRemainder
end



@[expose] public section
namespace ANTLocal.Ch17.BezoutExchange

open ANTLocal.Computation.FieldRAM

/-- Exchange dense banks. Coefficients beyond the valid right prefix become
zero in the left bank, even if the old right suffix held scratch values. -/
def swapTape (entry ret : ℕ) : Program :=
  [.natConst 24 0, .branchNatLt 24 22 (entry+2) ret,
   .natAdd 25 20 24, .natAdd 26 21 24, .fieldMove 23 25,
   .branchNatLt 24 27 (entry+6) (entry+8),
   .fieldMove 25 26, .jump (entry+10),
   .fieldConst 25 0, .jump (entry+10),
   .fieldMove 26 23, .natAdd 24 24 3, .jump (entry+1)]

theorem swapTape_length (entry ret : ℕ) : (swapTape entry ret).length=13 := rfl

structure SwapLayout {F : Type*} (s : State F) (l r w p tmp : ℕ) : Prop where
  live : s.status = .running
  one : s.naturals 3 = 1
  left : s.naturals 20 = l
  right : s.naturals 21 = r
  width : s.naturals 22 = w
  spare : s.naturals 23 = tmp
  prefixWidth : s.naturals 27 = p

structure SwapGeometry (l r w tmp : ℕ) : Prop where
  apart : l+w ≤ r
  spareLeft : tmp < l ∨ l+w ≤ tmp
  spareRight : tmp < r ∨ r+w ≤ tmp

private def peak (old l r w tmp : ℕ) : ℕ :=
  max old (max (l+w) (max (r+w) (tmp+1)))

private def bankFrame (i l r w tmp : ℕ) : Prop :=
  (i < l ∨ l+w ≤ i) ∧ (i < r ∨ r+w ≤ i) ∧ i ≠ tmp

private noncomputable abbrev exec {F : Type*} [Ring F] (code : Program) (fuel : ℕ)
    (s : State F) : State F := (step code)^[fuel] s

private theorem exec_add {F : Type*} [Ring F] (code : Program) (n m : ℕ) (s : State F) :
    exec code (n+m) s = exec code m (exec code n s) := by
  rw [Nat.add_comm]
  exact Function.iterate_add_apply ..

private structure SwapCore {F : Type*} [Ring F] (source s : State F)
    (entry l r w p tmp i : ℕ) : Prop where
  pc : s.pc=entry+1
  layout : SwapLayout s l r w p tmp
  cursor : s.naturals 24=i
  left : ∀ j < w, s.fields (l+j) =
    if j < i then (if j < p then source.fields (r+j) else 0) else source.fields (l+j)
  right : ∀ j < w, s.fields (r+j) =
    if j < i then source.fields (l+j) else source.fields (r+j)
  other : ∀ j, bankFrame j l r w tmp → s.fields j=source.fields j
  nats : ∀ j, j ≠ 24 → j ≠ 25 → j ≠ 26 → s.naturals j=source.naturals j
  ops : s.fieldOps=source.fieldOps
  space : s.fieldSpace ≤ peak source.fieldSpace l r w tmp

private theorem fetch_at {code : Program} {entry ret : ℕ} {xs : ℕ → Instr} {j : ℕ}
    (fetch : ∀ k < 13, code[entry+k]?=(swapTape entry ret)[k]?)
    (hj : j < 13) (eq : (swapTape entry ret)[j]?=some (xs j)) :
    code[entry+j]?=some (xs j) := (fetch j hj).trans eq

set_option maxHeartbeats 1500000 in
-- Unfold only the short guard and address block at a time.
private theorem swap_cycle {F : Type*} [Ring F] (code : Program)
    {entry ret l r w p tmp i : ℕ} {source s : State F}
    (fetch : ∀ k < 13, code[entry+k]?=(swapTape entry ret)[k]?)
    (geom : SwapGeometry l r w tmp) (hi : i < w)
    (core : SwapCore source s entry l r w p tmp i) :
    SwapCore source (exec code 10 s) entry l r w p tmp (i+1) := by
  have i1 : code[entry+1]?=some (.branchNatLt 24 22 (entry+2) ret) := fetch 1 (by decide)
  have i2 : code[entry+2]?=some (.natAdd 25 20 24) := fetch 2 (by decide)
  have i3 : code[entry+3]?=some (.natAdd 26 21 24) := fetch 3 (by decide)
  have i4 : code[entry+4]?=some (.fieldMove 23 25) := fetch 4 (by decide)
  have i5 : code[entry+5]?=some (.branchNatLt 24 27 (entry+6) (entry+8)) := fetch 5 (by decide)
  have i6 : code[entry+6]?=some (.fieldMove 25 26) := fetch 6 (by decide)
  have i7 : code[entry+7]?=some (.jump (entry+10)) := fetch 7 (by decide)
  have i8 : code[entry+8]?=some (.fieldConst 25 0) := fetch 8 (by decide)
  have i9 : code[entry+9]?=some (.jump (entry+10)) := fetch 9 (by decide)
  have i10 : code[entry+10]?=some (.fieldMove 26 23) := fetch 10 (by decide)
  have i11 : code[entry+11]?=some (.natAdd 24 24 3) := fetch 11 (by decide)
  have i12 : code[entry+12]?=some (.jump (entry+1)) := fetch 12 (by decide)
  let u := exec code 3 s
  let regs := Function.update (Function.update s.naturals 25 (l+i)) 26 (r+i)
  let x := l+i
  let y := r+i
  have lx : x ≠ tmp := by have := geom.spareLeft; dsimp [x]; omega
  have ry : y ≠ tmp := by have := geom.spareRight; dsimp [y]; omega
  have xy : x ≠ y := by have := geom.apart; dsimp [x,y]; omega
  have leftValue : s.fields x=source.fields x := by
    simpa only [x,lt_irrefl,if_false] using core.left i hi
  have rightValue : s.fields y=source.fields y := by
    simpa only [y,lt_irrefl,if_false] using core.right i hi
  have head : u.pc=entry+4 ∧ u.status=.running ∧ u.naturals=regs ∧ u.fields=s.fields ∧
      u.fieldOps=s.fieldOps ∧ u.fieldSpace=s.fieldSpace := by
    simp [u,Function.iterate_succ_apply,step,i1,i2,i3,nextNat,core.pc,
      core.layout.live,core.cursor,core.layout.width,hi,core.layout.left,core.layout.right,
      regs,Nat.add_assoc]
  obtain ⟨up,ul,un,uf,uo,us⟩ := head
  have ux : u.naturals 25=x := by simp [un,regs,x]
  have uy : u.naturals 26=y := by simp [un,regs,y]
  have ut : u.naturals 23=tmp := by simp [un,regs,core.layout.spare]
  have ui : u.naturals 24=i := by simp [un,regs,core.cursor]
  have cap : u.naturals 27=p := by simp [un,regs,core.layout.prefixWidth]
  have rd25 : regs 25 = x := (congrFun un 25).symm.trans ux
  have rd26 : regs 26 = y := (congrFun un 26).symm.trans uy
  have rd24 : regs 24 = i := (congrFun un 24).symm.trans ui
  have rd27 : regs 27 = p := (congrFun un 27).symm.trans cap
  let stored := Function.update s.fields tmp (source.fields x)
  let v := exec code 4 u
  let yValue := if i < p then source.fields y else 0
  let staged := Function.update stored x yValue
  have prevY : stored y=source.fields y := by
    rw [show stored y=s.fields y from Function.update_of_ne ry _ _,rightValue]
  have saveX : u.fields x=source.fields x := (congrFun uf x).trans leftValue
  have mid : v.pc=entry+10 ∧ v.status=.running ∧ v.naturals=regs ∧ v.fields=staged ∧
      v.fieldOps=s.fieldOps ∧ v.fieldSpace ≤ peak source.fieldSpace l r w tmp := by
    have high := core.space
    have xHigh : x+1 ≤ peak source.fieldSpace l r w tmp :=
      (by dsimp [x]; omega : x+1 ≤ l+w).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    have yHigh : y+1 ≤ peak source.fieldSpace l r w tmp :=
      (by dsimp [y]; omega : y+1 ≤ r+w).trans
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have tmpHigh : tmp+1 ≤ peak source.fieldSpace l r w tmp :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hX : x<peak source.fieldSpace l r w tmp := by omega
    have hY : y<peak source.fieldSpace l r w tmp := by omega
    have hT : tmp<peak source.fieldSpace l r w tmp := by omega
    by_cases h : i < p
    · simp [v,Function.iterate_succ_apply,step,i4,i5,i6,i7,nextField,touch,up,ul,ux,uy,ut,ui,cap,
        un,uf,uo,us,Nat.add_assoc,saveX,stored,staged,yValue,h,prevY,max_le_iff,max_lt_iff,high,rd24,rd27,rd25,rd26,hX,hY,hT,Function.update_of_ne ry,rightValue]
    · simp [v,Function.iterate_succ_apply,step,i4,i5,i8,i9,nextField,touch,up,ul,ux,uy,ut,ui,cap,
        un,uf,uo,us,Nat.add_assoc,saveX,stored,staged,yValue,h,max_le_iff,max_lt_iff,high,rd24,rd27,rd25,rd26,hX,hY,hT,Function.update_of_ne ry,rightValue]
  obtain ⟨vp,vl,vn,vf,vo,vs⟩ := mid
  let done := exec code 3 v
  let nextRegs := Function.update regs 24 (i+1)
  let nextFields := Function.update staged y (source.fields x)
  have rd3 : regs 3 = 1 := by simp [regs,core.layout.one]
  have vx : v.naturals 26=y := by simp [vn,regs,y]
  have vt : v.naturals 23=tmp := by simp [vn,regs,core.layout.spare]
  have vi : v.naturals 24=i := by simp [vn,regs,core.cursor]
  have vOne : v.naturals 3=1 := by simp [vn,regs,core.layout.one]
  have saved : v.fields tmp=source.fields x := by
    rw [vf,show staged tmp=stored tmp from Function.update_of_ne lx.symm _ _]
    simp [stored]
  have result : done.pc=entry+1 ∧ done.status=.running ∧ done.naturals=nextRegs ∧
      done.fields=nextFields ∧ done.fieldOps=s.fieldOps ∧
      done.fieldSpace ≤ peak source.fieldSpace l r w tmp := by
    have yHigh : y+1 ≤ peak source.fieldSpace l r w tmp :=
      (by dsimp [y]; omega : y+1 ≤ r+w).trans
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have tmpHigh : tmp+1 ≤ peak source.fieldSpace l r w tmp :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hy : y < peak source.fieldSpace l r w tmp := by omega
    have ht : tmp < peak source.fieldSpace l r w tmp := by omega
    simp [done,Function.iterate_succ_apply,step,i10,i11,i12,nextField,nextNat,touch,vp,vl,vn,vx,vt,vi,vOne,
      saved,vf,vo,nextRegs,nextFields,Nat.add_assoc,max_le_iff,max_lt_iff,vs,hy,ht,rd24,rd3]
  obtain ⟨dp,dl,dn,df,dop,ds⟩ := result
  have sameNat (j : ℕ) (h24 : j ≠ 24) (h25 : j ≠ 25) (h26 : j ≠ 26) :
      done.naturals j=s.naturals j := by rw [dn]; simp [nextRegs,regs,Function.update_of_ne,h24,h25,h26]
  rw [show exec code 10 s=done from by
    rw [show (10:ℕ)=(3+4)+3 by decide,exec_add,exec_add]]
  refine ⟨dp,⟨dl,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,dop.trans core.ops,ds⟩
  · exact (sameNat 3 (by decide) (by decide) (by decide)).trans core.layout.one
  · exact (sameNat 20 (by decide) (by decide) (by decide)).trans core.layout.left
  · exact (sameNat 21 (by decide) (by decide) (by decide)).trans core.layout.right
  · exact (sameNat 22 (by decide) (by decide) (by decide)).trans core.layout.width
  · exact (sameNat 23 (by decide) (by decide) (by decide)).trans core.layout.spare
  · exact (sameNat 27 (by decide) (by decide) (by decide)).trans core.layout.prefixWidth
  · simp [dn,nextRegs]
  · intro j hj
    have leftY : l+j ≠ y := by have := geom.apart; dsimp [y]; omega
    have leftSpare : l+j ≠ tmp := by have := geom.spareLeft; omega
    by_cases h : j=i
    · subst j
      simp [df,nextFields,staged,x,Function.update_of_ne leftY,yValue,y]
    · have steady : j < i+1 ↔ j < i := by omega
      have leftX : l+j ≠ x := by dsimp [x]; omega
      simp [df,nextFields,staged,stored,Function.update_of_ne,leftY,leftX,leftSpare,steady,core.left j hj]
  · intro j hj
    have rightX : r+j ≠ x := by have := geom.apart; dsimp [x]; omega
    have rightSpare : r+j ≠ tmp := by have := geom.spareRight; omega
    by_cases h : j=i
    · subst j
      simp [df,nextFields,y,x]
    · have steady : j < i+1 ↔ j < i := by omega
      have rightY : r+j ≠ y := by dsimp [y]; omega
      simp [df,nextFields,staged,stored,Function.update_of_ne,rightX,rightY,rightSpare,steady,core.right j hj]
  · intro j ⟨hl,hr,hs⟩
    have a : j ≠ x := by dsimp [x]; omega
    have b : j ≠ y := by dsimp [y]; omega
    simp [df,nextFields,staged,stored,Function.update_of_ne,a,b,hs,core.other j ⟨hl,hr,hs⟩]
  · intro j a b c
    exact (sameNat j a b c).trans (core.nats j a b c)

private theorem swap_iterations {F : Type*} [Ring F] (code : Program)
    {entry ret l r w p tmp : ℕ} {source : State F}
    (fetch : ∀ k < 13, code[entry+k]?=(swapTape entry ret)[k]?)
    (geom : SwapGeometry l r w tmp) (count : ℕ)
    {s : State F} {i : ℕ} (remaining : i+count=w) (core : SwapCore source s entry l r w p tmp i) :
    SwapCore source (exec code (10*count) s) entry l r w p tmp w := by
  induction count generalizing s i with
  | zero =>
    have h : i=w := by omega
    subst i
    exact core
  | succ count ih =>
    have bound : i < w := by omega
    have progressed := swap_cycle code fetch geom bound core
    rw [show 10*(count+1)=10+10*count by omega,exec_add]
    exact ih (by omega) progressed

/-- Concrete actual-time swap. The three control registers are temporary,
and only the two coefficient banks and one free cell may change. -/
structure Swapped {F : Type*} [Ring F] (s z : State F) (ret l r w p tmp : ℕ) : Prop where
  pc : z.pc=ret
  live : z.status=.running
  left : ∀ j < w, z.fields (l+j)=if j < p then s.fields (r+j) else 0
  right : ∀ j < w, z.fields (r+j)=s.fields (l+j)
  fieldFrame : ∀ i, (i < l ∨ l+w ≤ i) → (i < r ∨ r+w ≤ i) → i ≠ tmp → z.fields i=s.fields i
  naturalFrame : ∀ i, i ≠ 24 → i ≠ 25 → i ≠ 26 → z.naturals i=s.naturals i
  charge : z.fieldOps=s.fieldOps
  room : z.fieldSpace ≤ max s.fieldSpace (max (l+w) (max (r+w) (tmp+1)))

private theorem exec_run {F : Type*} [Ring F] (code : Program) (input : Input F) (t fuel : ℕ) :
    exec code fuel (run code input t)=run code input (t+fuel) := by
  induction fuel with
  | zero => rfl
  | succ k ih =>
    have one : exec code (k+1) (run code input t)
        = step code (exec code k (run code input t)) := Function.iterate_succ_apply' ..
    rw [one,ih,Nat.add_succ,run]

section
attribute [local irreducible] run

theorem swapTape_correct {F : Type*} [Ring F]
    (code : Program) (input : Input F) (t entry ret l r w p tmp : ℕ)
    (fetch : ∀ k < 13, code[entry+k]?=(swapTape entry ret)[k]?)
    (pc : (run code input t).pc=entry) (layout : SwapLayout (run code input t) l r w p tmp)
    (geom : SwapGeometry l r w tmp) :
    Swapped (run code input t) (run code input (t+(10*w+2))) ret l r w p tmp := by
  let s := run code input t
  let start := exec code 1 s
  have i0 : code[entry]?=some (.natConst 24 0) := by
    simpa only [Nat.add_zero,swapTape,List.getElem?_cons_zero] using fetch 0 (by decide)
  have first : start=nextNat s 24 0 := by
    have p : s.pc=entry := pc
    have live : s.status=.running := layout.live
    change step code s = _
    simp [step,p,live,i0]
  have core : SwapCore s start entry l r w p tmp 0 := by
    rw [first]
    refine ⟨congrArg (·+1) pc,⟨layout.live,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,rfl,?_⟩
    · simpa [nextNat] using layout.one
    · simpa [nextNat] using layout.left
    · simpa [nextNat] using layout.right
    · simpa [nextNat] using layout.width
    · simpa [nextNat] using layout.spare
    · simpa [nextNat] using layout.prefixWidth
    · simp [nextNat]
    · intro j _
      simp [nextNat]
    · intro j _
      simp [nextNat]
    · intro j _
      rfl
    · intro j h24 _ _
      simp [nextNat,Function.update_of_ne h24]
    · exact le_max_left _ _
  let mid := exec code (10*w) start
  have exactMid : SwapCore s mid entry l r w p tmp w :=
    swap_iterations code fetch geom w (by omega) core
  have i1 : code[entry+1]?=some (.branchNatLt 24 22 (entry+2) ret) := fetch 1 (by decide)
  let done := exec code 1 mid
  have finish : done={mid with pc:=ret} := by
    change step code mid = _
    have p := exactMid.pc
    have live := exactMid.layout.live
    have cursor := exactMid.cursor
    have width := exactMid.layout.width
    simp [step,p,live,cursor,width,i1]
  have clock : done=run code input (t+(10*w+2)) := by
    change exec code 1 (exec code (10*w) (exec code 1 s))=_
    rw [←exec_add,←exec_add,exec_run,show 1+(10*w+1)=10*w+2 by omega]
  rw [← clock,finish]
  exact ⟨rfl,exactMid.layout.live,
    fun j hj => by simpa only [hj,if_true] using exactMid.left j hj,
    fun j hj => by simpa only [hj,if_true] using exactMid.right j hj,
    fun i a b c => exactMid.other i ⟨a,b,c⟩,exactMid.nats,exactMid.ops,exactMid.space⟩

end
end ANTLocal.Ch17.BezoutExchange
end


@[expose] public section
namespace ANTLocal.Ch17.BezoutExchange

open ANTLocal.Computation.FieldRAM

def swapRemaindersSetup : Program :=
  [.natConst 20 0,.natAdd 21 4 2,.natAdd 22 4 2,.natAdd 23 4 4,.natAdd 27 1 2]

def swapBezoutSetup : Program :=
  [.natAdd 20 12 2,.natAdd 21 13 2,.natAdd 22 18 2,.natAdd 27 18 2]

def swapRowsExit (loop finish : ℕ) : Program :=
  [.natAdd 28 0 2,.natAdd 0 1 2,.natAdd 1 28 2,.natAdd 5 4 1,.natAdd 6 5 3,
   .branchNatEq 1 2 finish loop]

/-- Exchange the two remainder rows and their tracked coefficients of the
second input, then dispatch a zero divisor to the final-output phase. -/
def rowsTape (entry loop finish : ℕ) : Program :=
  swapRemaindersSetup ++ swapTape (entry+5) (entry+18) ++ swapBezoutSetup ++
    swapTape (entry+22) (entry+35) ++ swapRowsExit loop finish

theorem rowsTape_length (entry loop finish : ℕ) : (rowsTape entry loop finish).length = 41 := rfl

def rowsFuel (N M : ℕ) : ℕ := 5+(10*N+2)+4+(10*M+2)+6

structure RowsLayout {F : Type*} (s : State F) (N M a b : ℕ) : Prop where
  live : s.status=.running
  leftWidth : s.naturals 0=a
  rightWidth : s.naturals 1=b
  zero : s.naturals 2=0
  one : s.naturals 3=1
  span : s.naturals 4=N
  coeffLeft : s.naturals 12=2*N+2
  coeffRight : s.naturals 13=2*N+2+M
  coeffSpan : s.naturals 18=M

/-- Four new dense banks and the degree controls that drive the next
Euclidean step. The high-water bound includes the physical temporary cell. -/
structure RowsExchanged {F : Type*} [Ring F] (s z : State F) (N M a b loop finish : ℕ) : Prop where
  pc : z.pc=if a=0 then finish else loop
  layout : RowsLayout z N M b a
  ratio : z.naturals 5=N+a
  scratch : z.naturals 6=N+a+1
  leftRemainder : ∀ i < N, z.fields i=if i < b then s.fields (N+i) else 0
  rightRemainder : ∀ i < N, z.fields (N+i)=s.fields i
  leftBezout : ∀ i < M, z.fields (2*N+2+i)=s.fields (2*N+2+M+i)
  rightBezout : ∀ i < M, z.fields (2*N+2+M+i)=s.fields (2*N+2+i)
  fieldFrame : ∀ i, 2*N < i → (i < 2*N+2 ∨ 2*N+2+2*M ≤ i) → z.fields i=s.fields i
  naturalFrame : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 5 → i ≠ 6 →
    (i < 20 ∨ 28 < i) → z.naturals i=s.naturals i
  charge : z.fieldOps=s.fieldOps
  room : z.fieldSpace ≤ max s.fieldSpace (2*N+2+2*M)

private theorem rows_block_fetch (code left block right : Program) (entry offset n : ℕ)
    (leftSize : left.length=offset) (blockSize : block.length=n)
    (whole : ∀ j < (left++block++right).length, code[entry+j]?=(left++block++right)[j]?) :
    ∀ j < n, code[(entry+offset)+j]?=block[j]? := by
  intro j hj
  have off : left.length ≤ offset+j := by omega
  have endBound : offset+j < (left++block++right).length := by
    simp only [List.length_append,leftSize,blockSize]
    omega
  have h := whole (offset+j) endBound
  rw [List.append_assoc,List.getElem?_append_right off,leftSize,Nat.add_sub_cancel_left,
      List.getElem?_append_left (by omega)] at h
  simpa only [Nat.add_assoc] using h

private theorem keep_rows {F : Type*} {s z : State F} {N M a b : ℕ}
    (layout : RowsLayout s N M a b) (live : z.status=.running)
    (nats : ∀ i < 20, z.naturals i=s.naturals i) :
    RowsLayout z N M a b := by
  exact ⟨live,(nats 0 (by decide)).trans layout.leftWidth,(nats 1 (by decide)).trans layout.rightWidth,
    (nats 2 (by decide)).trans layout.zero,(nats 3 (by decide)).trans layout.one,
    (nats 4 (by decide)).trans layout.span,(nats 12 (by decide)).trans layout.coeffLeft,
    (nats 13 (by decide)).trans layout.coeffRight,(nats 18 (by decide)).trans layout.coeffSpan⟩

private structure SetupState {F : Type*} (s z : State F) (ret l r w p tmp : ℕ) : Prop where
  pc : z.pc=ret
  regs : SwapLayout z l r w p tmp
  nats : ∀ i, (i < 20 ∨ 28 < i) → z.naturals i=s.naturals i
  fields : z.fields=s.fields
  ops : z.fieldOps=s.fieldOps
  room : z.fieldSpace=s.fieldSpace

set_option maxHeartbeats 1200000 in
-- The five literal control instructions can be evaluated together.
private theorem prepare_remainders {F : Type*} [Ring F] (code : Program)
    {s : State F} {entry N M a b : ℕ} (pc : s.pc=entry) (layout : RowsLayout s N M a b)
    (fetch : ∀ j < 5, code[entry+j]?=swapRemaindersSetup[j]?) :
    SetupState s (exec code 5 s) (entry+5) 0 N N b (2*N) := by
  have g0 : code[entry]?=some (.natConst 20 0) := by simpa [swapRemaindersSetup] using fetch 0 (by decide)
  have g1 : code[entry+1]?=some (.natAdd 21 4 2) := fetch 1 (by decide)
  have g2 : code[entry+2]?=some (.natAdd 22 4 2) := fetch 2 (by decide)
  have g3 : code[entry+3]?=some (.natAdd 23 4 4) := fetch 3 (by decide)
  have g4 : code[entry+4]?=some (.natAdd 27 1 2) := fetch 4 (by decide)
  let z := exec code 5 s
  let nr := Function.update
    (Function.update (Function.update (Function.update (Function.update s.naturals 20 0)
      21 N) 22 N) 23 (2*N)) 27 b
  have info : z.pc=entry+5 ∧ z.status=.running ∧ z.naturals=nr ∧ z.fields=s.fields ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace := by
    simpa [z,Function.iterate_succ_apply,step,g0,g1,g2,g3,g4,pc,layout.live,nextNat,
      layout.span,layout.rightWidth,layout.zero,nr,Nat.two_mul,Nat.add_assoc]
  obtain ⟨p,live,n,f,o,m⟩ := info
  have nAt (i : ℕ) : (exec code 5 s).naturals i=nr i := congrFun n i
  refine ⟨p,⟨live,?_,?_,?_,?_,?_,?_⟩,?_,f,o,m⟩
  · simp [nAt,nr,layout.one]
  · simp [nAt,nr]
  · simp [nAt,nr]
  · simp [nAt,nr]
  · simp [nAt,nr]
  · simp [nAt,nr]
  · intro i hi
    simp [nAt,nr,Function.update_of_ne (show i ≠ 20 by omega),Function.update_of_ne (show i ≠ 21 by omega),
      Function.update_of_ne (show i ≠ 22 by omega),Function.update_of_ne (show i ≠ 23 by omega),
      Function.update_of_ne (show i ≠ 27 by omega)]

set_option maxHeartbeats 1200000 in
-- As above, this is a literal relocation-free address setup.
private theorem prepare_bezout {F : Type*} [Ring F] (code : Program)
    {s : State F} {entry N M a b : ℕ} (pc : s.pc=entry) (layout : RowsLayout s N M a b)
    (spare : s.naturals 23=2*N)
    (fetch : ∀ j < 4, code[entry+j]?=swapBezoutSetup[j]?) :
    SetupState s (exec code 4 s) (entry+4) (2*N+2) (2*N+2+M) M M (2*N) := by
  have g0 : code[entry]?=some (.natAdd 20 12 2) := by simpa [swapBezoutSetup] using fetch 0 (by decide)
  have g1 : code[entry+1]?=some (.natAdd 21 13 2) := fetch 1 (by decide)
  have g2 : code[entry+2]?=some (.natAdd 22 18 2) := fetch 2 (by decide)
  have g3 : code[entry+3]?=some (.natAdd 27 18 2) := fetch 3 (by decide)
  let z := exec code 4 s
  let nr := Function.update (Function.update (Function.update (Function.update s.naturals
    20 (2*N+2)) 21 (2*N+2+M)) 22 M) 27 M
  have info : z.pc=entry+4 ∧ z.status=.running ∧ z.naturals=nr ∧ z.fields=s.fields ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace := by
    simpa [z,Function.iterate_succ_apply,step,g0,g1,g2,g3,pc,layout.live,nextNat,
      layout.coeffLeft,layout.coeffRight,layout.coeffSpan,layout.zero,nr,Nat.add_assoc]
  obtain ⟨p,live,n,f,o,m⟩ := info
  have nAt (i : ℕ) : (exec code 4 s).naturals i=nr i := congrFun n i
  refine ⟨p,⟨live,?_,?_,?_,?_,?_,?_⟩,?_,f,o,m⟩
  · simp [nAt,nr,layout.one]
  · simp [nAt,nr]
  · simp [nAt,nr]
  · simp [nAt,nr]
  · simp [nAt,nr,spare]
  · simp [nAt,nr]
  · intro i hi
    simp [nAt,nr,Function.update_of_ne (show i ≠ 20 by omega),Function.update_of_ne (show i ≠ 21 by omega),
      Function.update_of_ne (show i ≠ 22 by omega),Function.update_of_ne (show i ≠ 27 by omega)]

set_option maxHeartbeats 1500000 in
-- The degree controls are kept separate from the variable-width copying.
private theorem rows_exit {F : Type*} [Ring F] (code : Program)
    {s : State F} {entry loop finish N M a b : ℕ}
    (pc : s.pc=entry) (layout : RowsLayout s N M a b)
    (fetch : ∀ j < 6, code[entry+j]?=(swapRowsExit loop finish)[j]?) :
    let z := exec code 6 s
    z.pc=(if a=0 then finish else loop) ∧ RowsLayout z N M b a ∧
      z.naturals 5=N+a ∧ z.naturals 6=N+a+1 ∧ z.fields=s.fields ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace ∧
      ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 5 → i ≠ 6 → i ≠ 28 → z.naturals i=s.naturals i := by
  have g0 : code[entry]?=some (.natAdd 28 0 2) := by simpa [swapRowsExit] using fetch 0 (by decide)
  have g1 : code[entry+1]?=some (.natAdd 0 1 2) := fetch 1 (by decide)
  have g2 : code[entry+2]?=some (.natAdd 1 28 2) := fetch 2 (by decide)
  have g3 : code[entry+3]?=some (.natAdd 5 4 1) := fetch 3 (by decide)
  have g4 : code[entry+4]?=some (.natAdd 6 5 3) := fetch 4 (by decide)
  have g5 : code[entry+5]?=some (.branchNatEq 1 2 finish loop) := fetch 5 (by decide)
  let z := exec code 6 s
  let nr := Function.update (Function.update (Function.update (Function.update
    (Function.update s.naturals 28 a) 0 b) 1 a) 5 (N+a)) 6 (N+a+1)
  have info : z.pc=(if a=0 then finish else loop) ∧ z.status=.running ∧
      z.naturals=nr ∧ z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace := by
    simp [z,Function.iterate_succ_apply,step,g0,g1,g2,g3,g4,g5,pc,layout.live,nextNat,
      layout.leftWidth,layout.rightWidth,layout.zero,layout.one,layout.span,nr,Nat.add_assoc]
  obtain ⟨p,live,n,f,o,m⟩ := info
  have nAt (i : ℕ) : (exec code 6 s).naturals i=nr i := congrFun n i
  refine ⟨p,⟨live,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,f,o,m,?_⟩
  · simp [nAt,nr]
  · simp [nAt,nr]
  · simp [nAt,nr,layout.zero]
  · simp [nAt,nr,layout.one]
  · simp [nAt,nr,layout.span]
  · simp [nAt,nr,layout.coeffLeft]
  · simp [nAt,nr,layout.coeffRight]
  · simp [nAt,nr,layout.coeffSpan]
  · simp [nAt,nr]
  · simp [nAt,nr]
  · intro i p0 p1 p5 p6 p28
    simp [nAt,nr,Function.update_of_ne p0,Function.update_of_ne p1,Function.update_of_ne p5,
      Function.update_of_ne p6,Function.update_of_ne p28]

section
attribute [local irreducible] run

set_option maxHeartbeats 1800000 in
-- Keep the two variable-time swaps at separate symbolic clocks.
theorem rowsTape_correct {F : Type*} [Ring F] (code : Program) (input : Input F)
    (t entry loop finish N M a b : ℕ)
    (fetch : ∀ j < 41, code[entry+j]?=(rowsTape entry loop finish)[j]?)
    (pc : (run code input t).pc=entry) (layout : RowsLayout (run code input t) N M a b) :
    RowsExchanged (run code input t) (run code input (t+rowsFuel N M)) N M a b loop finish := by
  let A := swapRemaindersSetup
  let B := swapTape (entry+5) (entry+18)
  let C := swapBezoutSetup
  let D := swapTape (entry+22) (entry+35)
  let E := swapRowsExit loop finish
  have whole : ∀ j < (A++B++C++D++E).length, code[entry+j]?=(A++B++C++D++E)[j]? := by
    change ∀ j < (rowsTape entry loop finish).length, code[entry+j]?=(rowsTape entry loop finish)[j]?
    simpa only [rowsTape_length] using fetch
  have hA : ∀ j < 5, code[entry+j]?=A[j]? := by
    have h := rows_block_fetch code [] A (B++C++D++E) entry 0 5 rfl rfl
      (by simpa only [List.nil_append,List.append_assoc] using whole)
    simpa only [Nat.add_zero] using h
  have hB : ∀ j < 13, code[entry+5+j]?=B[j]? :=
    rows_block_fetch code A B (C++D++E) entry 5 13 rfl rfl
      (by simpa only [List.append_assoc] using whole)
  have hC : ∀ j < 4, code[entry+18+j]?=C[j]? :=
    rows_block_fetch code (A++B) C (D++E) entry 18 4 rfl rfl
      (by simpa only [List.append_assoc] using whole)
  have hD : ∀ j < 13, code[entry+22+j]?=D[j]? :=
    rows_block_fetch code (A++B++C) D E entry 22 13 rfl rfl whole
  have hE : ∀ j < 6, code[entry+35+j]?=E[j]? :=
    rows_block_fetch code (A++B++C++D) E [] entry 35 6 rfl rfl
      (by simpa only [List.append_nil] using whole)
  let s := run code input t
  let t₁ := t+5
  let t₂ := t₁+(10*N+2)
  let t₃ := t₂+4
  let t₄ := t₃+(10*M+2)
  let t₅ := t₄+6
  let u := run code input t₁
  let v := run code input t₂
  let x := run code input t₃
  let y := run code input t₄
  let z := run code input t₅
  have u0 : SetupState s u (entry+5) 0 N N b (2*N) := by
    rw [show u=exec code 5 s from (exec_run code input t 5).symm]
    exact prepare_remainders code pc layout hA
  have v0 : Swapped u v (entry+18) 0 N N b (2*N) :=
    swapTape_correct code input t₁ (entry+5) (entry+18) 0 N N b (2*N) hB u0.pc u0.regs
      ⟨by omega,Or.inr (by omega),Or.inr (by omega)⟩
  have vk (i : ℕ) (hi : i < 20 ∨ 28 < i) : v.naturals i=s.naturals i :=
    (v0.naturalFrame i (by omega) (by omega) (by omega)).trans (u0.nats i hi)
  have vl : RowsLayout v N M a b := keep_rows layout v0.live (fun i hi => vk i (.inl hi))
  have scratch : v.naturals 23=2*N :=
    (v0.naturalFrame 23 (by decide) (by decide) (by decide)).trans u0.regs.spare
  have x0 : SetupState v x (entry+22) (2*N+2) (2*N+2+M) M M (2*N) := by
    rw [show x=exec code 4 v from (exec_run code input t₂ 4).symm]
    exact prepare_bezout code v0.pc vl scratch hC
  have y0 : Swapped x y (entry+35) (2*N+2) (2*N+2+M) M M (2*N) :=
    swapTape_correct code input t₃ (entry+22) (entry+35) (2*N+2) (2*N+2+M) M M (2*N)
      hD x0.pc x0.regs ⟨by omega,Or.inl (by omega),Or.inl (by omega)⟩
  have yk (i : ℕ) (hi : i < 20 ∨ 28 < i) : y.naturals i=s.naturals i :=
    (y0.naturalFrame i (by omega) (by omega) (by omega)).trans ((x0.nats i hi).trans (vk i hi))
  have yl : RowsLayout y N M a b := keep_rows layout y0.live (fun i hi => yk i (.inl hi))
  obtain ⟨zp,zl,z5,z6,zf,zo,zs,zn⟩ := rows_exit code y0.pc yl hE
  have zEq : z=exec code 6 y := (exec_run code input t₄ 6).symm
  have clock : t+rowsFuel N M=t₅ := by
    dsimp [rowsFuel,t₅,t₄,t₃,t₂,t₁]
    omega
  rw [clock,show run code input t₅=z from rfl,zEq]
  have zl' : ∀ i, i < 2*N → y.fields i=v.fields i := by
    intro i hi
    exact (y0.fieldFrame i (Or.inl (by omega)) (Or.inl (by omega)) (by omega)).trans
      (congrFun x0.fields i)
  have vh : ∀ i, 2*N < i → v.fields i=s.fields i := by
    intro i hi
    exact (v0.fieldFrame i (Or.inr (by omega)) (Or.inr (by omega)) (by omega)).trans
      (congrFun u0.fields i)
  refine ⟨zp,zl,z5,z6,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [zf,zl' i (by omega),show v.fields i=v.fields (0+i) by simp,v0.left i hi]
    rw [u0.fields]
  · intro i hi
    rw [zf,zl' (N+i) (by omega),v0.right i hi,u0.fields,Nat.zero_add]
  · intro i hi
    rw [zf,y0.left i hi,if_pos hi,x0.fields,vh _ (by omega)]
  · intro i hi
    rw [zf,y0.right i hi,x0.fields,vh _ (by omega)]
  · intro i hi range
    rw [zf,y0.fieldFrame i (by omega) (by omega) (by omega),x0.fields,vh i hi]
  · intro i g0 g1 g5 g6 hi
    exact (zn i g0 g1 g5 g6 (by omega)).trans (yk i hi)
  · exact zo.trans (y0.charge.trans (x0.ops.trans (v0.charge.trans u0.ops)))
  · rw [zs]
    apply y0.room.trans
    apply max_le
    · rw [x0.room]
      exact v0.room.trans (max_le (u0.room ▸ le_max_left _ _)
        (by have opt := le_max_right s.fieldSpace (2*N+2+2*M); simp only [max_le_iff]; omega))
    · have opt := le_max_right s.fieldSpace (2*N+2+2*M)
      simp only [max_le_iff]
      omega

end
end ANTLocal.Ch17.BezoutExchange
end


@[expose] public section
namespace ANTLocal.Ch17.DenseBezout

open Polynomial

variable {F : Type*} [Field F]

/-- The live divisor's right coefficient is short. At unit termination
the retained row is the last such divisor with the same coefficient. -/
def RightReduced (n : ℕ) (z : Rows F) : Prop :=
  (z.second.remainder≠0 → width z.second.rightCoeff≤n-1) ∧
  (z.second.remainder=0 → width z.first.remainder=1 → width z.first.rightCoeff≤n-1)

/-- The updated dividend only becomes the divisor when its width is
strictly less than the old divisor's width. A nonzero new divisor
therefore has an old divisor of width at least two. -/
theorem rightReduced_advance (n : ℕ) (z : Rows F)
    (nonzero : z.second.remainder≠0) (previous : RightReduced n z)
    (crossed : width (updateRow z.first z.second).rightCoeff+
      width z.second.remainder≤n+1) :
    RightReduced n (advance z) := by
  let a := updateRow z.first z.second
  let b := z.second
  have nz : b.remainder≠0 := nonzero
  have old : width b.rightCoeff ≤ n-1 := previous.1 nonzero
  change RightReduced n (orderRows a b)
  by_cases keep : width b.remainder ≤ width a.remainder
  · rw [show orderRows a b=(⟨a,b⟩ : Rows F) from if_pos keep]
    exact ⟨fun _ => old,fun h => (nz h).elim⟩
  · rw [show orderRows a b=(⟨b,a⟩ : Rows F) from if_neg keep]
    refine ⟨?_,fun _ _ => old⟩
    intro ha
    have apos : 0 < width a.remainder := width_pos.mpr ha
    have small : width a.remainder < width b.remainder := Nat.lt_of_not_ge keep
    have cap : width a.rightCoeff+width b.remainder≤n+1 := crossed
    change width a.rightCoeff ≤ n-1
    omega

/-- Strictly reduced canonical input starts with the two ordered source
rows. This also covers a nonzero constant modulus, where the divisor is
zero and the completed right coefficient is exactly zero. -/
theorem rightReduced_start {f h : F[X]} (reduced : width h < width f) :
    RightReduced (width f) (startRows f h) := by
  rw [startRows,show orderRows (⟨f,1,0⟩ : Row F) ⟨h,0,1⟩ = (⟨⟨f,1,0⟩,⟨h,0,1⟩⟩ : Rows F) from if_pos reduced.le]
  constructor
  · intro hh
    change h ≠ 0 at hh
    change width (1 : F[X]) ≤ width f-1
    have h1 : width (1 : F[X])=1 := by simp [width]
    have pos : 0 < width h := width_pos.mpr hh
    omega
  · intro _ _
    change width (0 : F[X]) ≤ width f-1
    rw [width_zero]
    exact Nat.zero_le _

/-- A cancellation's coefficient width bound in terms of the old
crossed bounds. This formulation is independent of the other column. -/
theorem rightUpdated_cross (n : ℕ) (z : Rows F)
    (ordered : width z.second.remainder ≤ width z.first.remainder)
    (live : z.second.remainder ≠ 0)
    (first : width z.first.rightCoeff+width z.second.remainder ≤ n+1)
    (second : width z.second.rightCoeff+width z.first.remainder ≤ n+1) :
    width (updateRow z.first z.second).rightCoeff+width z.second.remainder ≤ n+1 := by
  let a := z.first
  let b := z.second
  let d := a.remainder.natDegree-b.remainder.natDegree
  let c := a.remainder.leadingCoeff/b.remainder.leadingCoeff
  have ap := width_pos.mp ((width_pos.mpr live).trans_le ordered)
  have gap : d+width b.remainder=width a.remainder := by
    change width b.remainder ≤ width a.remainder at ordered
    have ai : a.remainder ≠ 0 := ap
    have bi : b.remainder ≠ 0 := live
    dsimp [d]
    rw [width_eq bi,width_eq ai] at ordered ⊢
    omega
  have sub := width_sub a.rightCoeff (monomial d c*b.rightCoeff)
  have shift := width_shift d c b.rightCoeff
  change width (a.rightCoeff-monomial d c*b.rightCoeff)+width b.remainder ≤ n+1
  change width a.rightCoeff+width b.remainder ≤ n+1 at first
  change width b.rightCoeff+width a.remainder ≤ n+1 at second
  omega

end ANTLocal.Ch17.DenseBezout
end


@[expose] public section
namespace ANTLocal.Ch17.InverseTerminal

open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM ANTLocal.Ch17.DenseBezout

private theorem coeff_width_zero {F : Type*} [Field F] (p : F[X]) {i : ℕ} (out : width p ≤ i) :
    p.coeff i=0 := by
  by_cases hp : p=0
  · simp [hp]
  · apply coeff_eq_zero_of_natDegree_lt
    simpa [width,hp,Nat.succ_le_iff] using out

private theorem ofList_scaled {F : Type*} [Field F] (p : F[X]) (u : F) (n : ℕ) (fits : width p ≤ n) :
    polynomialOfList (List.ofFn fun i : Fin n => p.coeff i * u) = p * C u := by
  ext j
  rw [polynomialOfList,finsetSum_coeff,coeff_mul_C]
  simp only [coeff_monomial,Finset.sum_ite_eq',Finset.mem_range,List.length_ofFn,List.getElem?_ofFn]
  split_ifs with hj
  · simp [hj]
  · rw [coeff_width_zero p (by omega),zero_mul]

/-- A retained gcd of width one and an already reduced right Bézout
coefficient justify the public inverse output without a second division. -/
theorem inverseTail_output_spec {F : Type*} [Field F] (f h g l p : F[X]) (hf : f≠0)
    (common : ∀ a : F[X], a∣g ↔ a∣f ∧ a∣h) (row : f*l+h*p=g)
    (fits : width g=1 → width p≤f.natDegree) :
    let u := (g.coeff 0)⁻¹
    let out : Output F := if width g=1 then
      ⟨[1],List.ofFn (fun i : Fin f.natDegree => p.coeff i*u)⟩ else ⟨[0],[]⟩
    (¬ IsCoprime h f ∧ out.naturals=[0] ∧ out.fields=[]) ∨
      (IsCoprime h f ∧ out.naturals=[1] ∧
        (polynomialOfList out.fields).degree < f.degree ∧ f∣h*polynomialOfList out.fields-1) := by
  obtain ⟨gf,gh⟩ := (common g).mp dvd_rfl
  have gn : g≠0 := fun hg => hf (zero_dvd_iff.mp (hg ▸ gf))
  have isWidth : width g = g.natDegree+1 := by simp [width,gn]
  by_cases accept : width g=1
  · have degree : g.natDegree=0 := by omega
    have gconst := eq_C_of_natDegree_eq_zero degree
    have cs : g.coeff 0≠0 := fun hz => gn (by rw [gconst,hz,C_0])
    let u := (g.coeff 0)⁻¹
    have norm : g*C u=1 := by rw [gconst,←C_mul,mul_inv_cancel₀ cs,C_1]
    have equation : (p*C u)*h + (l*C u)*f=1 := by linear_combination C u*row+norm
    simp only [accept,if_true]
    refine Or.inr ⟨⟨p*C u,l*C u,equation⟩,trivial,?_,?_⟩
    · rw [ofList_scaled p u _ (fits accept),degree_eq_natDegree hf]
      apply (degree_lt_iff_coeff_zero _ _).mpr
      intro j hj
      rw [coeff_mul_C,coeff_width_zero p (le_trans (fits accept) hj),zero_mul]
    · rw [ofList_scaled p u _ (fits accept)]
      refine ⟨-(l*C u),?_⟩
      linear_combination equation
  · simp only [accept,if_false]
    refine Or.inl ⟨?_,trivial,trivial⟩
    rintro ⟨x,y,rel⟩
    have one := dvd_add (dvd_mul_of_dvd_right gh x) (dvd_mul_of_dvd_right gf y)
    rw [rel] at one
    have degree := natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one one)
    apply accept
    omega

/-- The terminal guard can invert exactly the nonzero constant coefficient
when the Euclidean gcd has width one. -/
theorem inverseTail_pivot {F : Type*} [Field F] {g : F[X]} (hg : width g=1) : g.coeff 0≠0 := by
  have gn : g≠0 := by
    intro hz
    simp [hz,width] at hg
  have w : width g=g.natDegree+1 := by simp [width,gn]
  have degree : g.natDegree=0 := by omega
  intro hz
  exact gn (by rw [eq_C_of_natDegree_eq_zero degree,hz,C_0])

end ANTLocal.Ch17.InverseTerminal
end


@[expose] public section
namespace ANTLocal.Ch17.InverseTerminal

open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM ANTLocal.Ch17.DenseBezout

/-- Serialize the inverse from a separated Bézout bank. Reject before reading
any field cell unless the retained gcd has width one. -/
def inverseTail (entry : ℕ) : Program :=
  [.natConst 2 0, .natConst 3 1, .branchNatEq 0 3 (entry+3) (entry+15),
   .natAdd 32 31 30, .fieldInv 32 2, .natSub 1 30 3, .natConst 7 0,
   .branchNatLt 7 1 (entry+8) (entry+12), .natAdd 8 31 7, .fieldMul 7 8 32,
   .natAdd 7 7 3, .jump (entry+7),
   .natConst 0 1, .natConst 2 1, .halt,
   .natConst 0 1, .natConst 1 0, .halt]

theorem inverseTail_length (entry : ℕ) : (inverseTail entry).length=18 := rfl

private noncomputable abbrev execute {F : Type*} [Field F] (code : Program) (k : ℕ) (s : State F) :=
  (step code)^[k] s

private theorem execute_add {F : Type*} [Field F] (code : Program) (a b : ℕ) (s : State F) :
    execute code (a+b) s = execute code b (execute code a s) := by
  rw [Nat.add_comm]
  exact Function.iterate_add_apply _ _ _ _

private structure ScaleFrame {F : Type*} [Field F] (s : State F)
    (entry n base i ops peak : ℕ) (p : F[X]) (g : F) : Prop where
  pc : s.pc=entry+7
  live : s.status=.running
  width : s.naturals 1=n-1
  one : s.naturals 3=1
  index : s.naturals 7=i
  baseReg : s.naturals 31=base
  scratch : s.naturals 32=base+n
  scalar : s.fields (base+n)=g⁻¹
  source : ∀ j < n-1, s.fields (base+j)=p.coeff j
  dest : ∀ j < i, s.fields j=p.coeff j*g⁻¹
  charge : s.fieldOps=ops+1+i
  space : s.fieldSpace=peak

private theorem terminal_get {code : Program} {e : ℕ}
    (fetch : ∀ j < 18, code[e+j]?=(inverseTail e)[j]?) :
    code[e]? = some (.natConst 2 0) := by
  have h := fetch 0 (by decide)
  rw [Nat.add_zero] at h
  exact h

set_option maxHeartbeats 2400000 in
-- Interpret the bounded straight-line initialization at its concrete addresses.
private theorem scale_head {F : Type*} [Field F]
    {code : Program} {s : State F} {entry n base : ℕ} {p : F[X]} {g : F}
    (fetch : ∀ j < 18, code[entry+j]?=(inverseTail entry)[j]?)
    (pc : s.pc=entry) (live : s.status=.running)
    (unit : s.naturals 0=1) (r30 : s.naturals 30=n) (r31 : s.naturals 31=base)
    (co : s.fields 0=g) (nonzero : g ≠ 0)
    (src : ∀ j < n-1, s.fields (base+j)=p.coeff j) :
    ScaleFrame (execute code 7 s) entry n base 0 s.fieldOps
      (max s.fieldSpace (base+n+1)) p g := by
  have i0 := terminal_get fetch
  have i1 : code[entry+1]?=some (.natConst 3 1) := fetch 1 (by decide)
  have i2 : code[entry+2]?=some (.branchNatEq 0 3 (entry+3) (entry+15)) := fetch 2 (by decide)
  have i3 : code[entry+3]?=some (.natAdd 32 31 30) := fetch 3 (by decide)
  have i4 : code[entry+4]?=some (.fieldInv 32 2) := fetch 4 (by decide)
  have i5 : code[entry+5]?=some (.natSub 1 30 3) := fetch 5 (by decide)
  have i6 : code[entry+6]?=some (.natConst 7 0) := fetch 6 (by decide)
  let u1 := nextNat s 2 0
  let u2 := nextNat u1 3 1
  let u3 := {u2 with pc := entry+3}
  let u4 := nextNat u3 32 (base+n)
  let u5 := nextField u4 (base+n) g⁻¹ [0] 1
  let u6 := nextNat u5 1 (n-1)
  let u7 := nextNat u6 7 0
  have a1 : step code s=u1 := by simp [step,live,pc,i0,u1]
  have a2 : step code u1=u2 := by
    have u1Pc : u1.pc=entry+1 := by simp [u1,nextNat,pc]
    have u1Live : u1.status=.running := live
    simp [step,u1Live,u1Pc,i1,u2]
  have a3 : step code u2=u3 := by
    have u2Pc : u2.pc=entry+2 := by simp [u2,u1,nextNat,pc,Nat.add_assoc]
    have u2Live : u2.status=.running := live
    have u2zero : u2.naturals 0=1 := by simp [u2,u1,nextNat,unit]
    have u2one : u2.naturals 3=1 := by simp [u2,nextNat]
    simp [step,u2Live,u2Pc,i2,u2zero,u2one,u3]
  have a4 : step code u3=u4 := by
    have u3Pc : u3.pc=entry+3 := rfl
    have u3Live : u3.status=.running := live
    have u3N : u3.naturals 30=n := by simp [u3,u2,u1,nextNat,r30]
    have u3Base : u3.naturals 31=base := by simp [u3,u2,u1,nextNat,r31]
    simp [step,u3Live,u3Pc,i3,u3N,u3Base,u4]
  have a5 : step code u4=u5 := by
    have u4Pc : u4.pc=entry+4 := by simp [u4,u3,nextNat,Nat.add_assoc]
    have u4Live : u4.status=.running := live
    have u4Zero : u4.naturals 2=0 := by simp [u4,u3,u2,u1,nextNat]
    have u4Scratch : u4.naturals 32=base+n := by simp [u4,nextNat]
    have u4Coeff : u4.fields 0=g := co
    simp [step,u4Live,u4Pc,i4,u4Zero,u4Scratch,u4Coeff,nonzero,u5]
  have a6 : step code u5=u6 := by
    have u5Pc : u5.pc=entry+5 := by
      simp [u5,u4,u3,nextField,touch,nextNat,Nat.add_assoc]
    have u5Live : u5.status=.running := live
    have u5N : u5.naturals 30=n := by
      simp [u5,u4,u3,u2,u1,nextField,touch,nextNat,r30]
    have u5One : u5.naturals 3=1 := by simp [u5,u4,u3,u2,nextField,touch,nextNat]
    simp [step,u5Live,u5Pc,i5,u5N,u5One,u6]
  have a7 : step code u6=u7 := by
    have u6Pc : u6.pc=entry+6 := by
      simp [u6,u5,u4,u3,nextField,touch,nextNat,Nat.add_assoc]
    have u6Live : u6.status=.running := live
    simp [step,u6Live,u6Pc,i6,u7]
  have z : execute code 7 s=u7 := by
    simp only [execute,Function.iterate_succ_apply,a1,a2,a3,a4,a5,a6,a7,
      Function.iterate_zero_apply]
  rw [z]
  have same : max (base+(n+1)) 1=base+(n+1) := max_eq_left (by omega)
  constructor
  all_goals
    simp [u7,u6,u5,u4,u3,u2,u1,nextNat,nextField,touch,live,r30,r31,Nat.add_assoc,same]
  intro j hj
  rw [Function.update_of_ne (show base+j ≠ base+n by omega)]
  exact src j hj

set_option maxHeartbeats 2400000 in
-- The branch, copy arithmetic, and jump form one iteration at a relocatable address.
private theorem scale_step {F : Type*} [Field F]
    {code : Program} {s : State F} {entry n base i ops peak : ℕ} {p : F[X]} {g : F}
    (fetch : ∀ j < 18, code[entry+j]?=(inverseTail entry)[j]?)
    (layout : ScaleFrame s entry n base i ops peak p g)
    (remaining : i < n-1) (apart : n ≤ base) (cap : base+n+1 ≤ peak) :
    ScaleFrame (execute code 5 s) entry n base (i+1) ops peak p g := by
  obtain ⟨pc,live,w,one,index,r31,r32,scalar,src,dst,charge,space⟩ := layout
  have i7 : code[entry+7]?=some (.branchNatLt 7 1 (entry+8) (entry+12)) := fetch 7 (by decide)
  have i8 : code[entry+8]?=some (.natAdd 8 31 7) := fetch 8 (by decide)
  have i9 : code[entry+9]?=some (.fieldMul 7 8 32) := fetch 9 (by decide)
  have i10 : code[entry+10]?=some (.natAdd 7 7 3) := fetch 10 (by decide)
  have i11 : code[entry+11]?=some (.jump (entry+7)) := fetch 11 (by decide)
  have coeff := src i remaining
  have distinct : base+n ≠ i := by omega
  have capD : max peak (i+1)=peak := max_eq_left (by omega)
  have capS : max peak (base+i+1)=peak := max_eq_left (by omega)
  have capI : max peak (base+n+1)=peak := max_eq_left cap
  constructor
  all_goals
    simp [Function.iterate_succ_apply,step,nextNat,nextField,touch,pc,live,w,one,index,r31,r32,
      remaining,i7,i8,i9,i10,i11,scalar,coeff,charge,space,Nat.add_assoc,distinct,capD,capS,capI]
  · intro j hj
    rw [Function.update_of_ne (show base+j ≠ i by omega)]
    exact src j hj
  · intro j hj
    by_cases eq : j=i
    · subst j; simp [coeff,scalar]
    · rw [Function.update_of_ne eq]
      exact dst j (by omega)
  · rw [max_eq_right (by omega : i≤n)]
    simpa [Nat.add_assoc] using cap

private theorem scale_loop {F : Type*} [Field F]
    {code : Program} {s : State F} {entry n base ops peak : ℕ} {p : F[X]} {g : F}
    (fetch : ∀ j < 18, code[entry+j]?=(inverseTail entry)[j]?)
    (apart : n ≤ base) (cap : base+n+1 ≤ peak) (i k : ℕ) (length : i+k=n-1)
    (layout : ScaleFrame s entry n base i ops peak p g) :
    ScaleFrame (execute code (5*k) s) entry n base (n-1) ops peak p g := by
  induction k generalizing s i with
  | zero => simpa [execute,show i=n-1 by omega] using layout
  | succ k ih =>
    rw [show 5*(k+1)=5+5*k by omega, execute_add]
    exact ih (i+1) (by omega) (scale_step fetch layout (by omega) apart cap)

set_option maxHeartbeats 2100000 in
-- Derive the public output lengths from the actual halt registers.
private theorem scale_exit {F : Type*} [Field F]
    {code : Program} {s : State F} {entry n base ops peak : ℕ} {p : F[X]} {g : F}
    (fetch : ∀ j < 18, code[entry+j]?=(inverseTail entry)[j]?)
    (layout : ScaleFrame s entry n base (n-1) ops peak p g)
    (cap : base+n+1 ≤ peak) :
    let z := execute code 4 s
    z.status=.done ∧
    readOutput z=⟨[1],List.ofFn (fun i : Fin (n-1) ↦ p.coeff i*g⁻¹)⟩ ∧
    z.fieldOps=ops+1+(n-1) ∧ z.fieldSpace=peak := by
  obtain ⟨pc,live,w,one,index,r31,r32,scalar,src,dst,charge,space⟩ := layout
  have i7 : code[entry+7]?=some (.branchNatLt 7 1 (entry+8) (entry+12)) := fetch 7 (by decide)
  have i12 : code[entry+12]?=some (.natConst 0 1) := fetch 12 (by decide)
  have i13 : code[entry+13]?=some (.natConst 2 1) := fetch 13 (by decide)
  have i14 : code[entry+14]?=some .halt := fetch 14 (by decide)
  have high : max peak (n-1)=peak := max_eq_left (by omega)
  simp [Function.iterate_succ_apply,step,nextNat,pc,live,w,one,index,i7,i12,i13,i14,
    charge,space,high,Nat.add_assoc,readOutput,List.ofFn_succ]
  funext i
  exact dst i i.isLt

set_option maxHeartbeats 2100000 in
-- The refusal branch is a straight-line write of the failure encoding.
private theorem reject_exit {F : Type*} [Field F] {code : Program} {s : State F} {entry : ℕ}
    (fetch : ∀ j < 18, code[entry+j]?=(inverseTail entry)[j]?)
    (pc : s.pc=entry) (live : s.status=.running) (fail : s.naturals 0 ≠ 1) :
    let z := execute code 6 s
    z.status=.done ∧ readOutput z=⟨[0],[]⟩ ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace := by
  have i0 := terminal_get fetch
  have i1 : code[entry+1]?=some (.natConst 3 1) := fetch 1 (by decide)
  have i2 : code[entry+2]?=some (.branchNatEq 0 3 (entry+3) (entry+15)) := fetch 2 (by decide)
  have i15 : code[entry+15]?=some (.natConst 0 1) := fetch 15 (by decide)
  have i16 : code[entry+16]?=some (.natConst 1 0) := fetch 16 (by decide)
  have i17 : code[entry+17]?=some .halt := fetch 17 (by decide)
  let u1 := nextNat s 2 0
  let u2 := nextNat u1 3 1
  let u3 := {u2 with pc := entry+15}
  let u4 := nextNat u3 0 1
  let u5 := nextNat u4 1 0
  let u6 := {u5 with status := .done}
  have a1 : step code s=u1 := by simp [step,live,pc,i0,u1]
  have a2 : step code u1=u2 := by
    have p : u1.pc=entry+1 := by simp [u1,nextNat,pc]
    have l : u1.status=.running := live
    simp [step,p,l,i1,u2]
  have a3 : step code u2=u3 := by
    have p : u2.pc=entry+2 := by simp [u2,u1,nextNat,pc,Nat.add_assoc]
    have l : u2.status=.running := live
    have n : u2.naturals 0 ≠ u2.naturals 3 := by simp [u2,u1,nextNat,fail]
    simp [step,p,l,i2,n,u3]
  have a4 : step code u3=u4 := by
    have p : u3.pc=entry+15 := rfl
    have l : u3.status=.running := live
    simp [step,p,l,i15,u4]
  have a5 : step code u4=u5 := by
    have p : u4.pc=entry+16 := by simp [u4,u3,nextNat,Nat.add_assoc]
    have l : u4.status=.running := live
    simp [step,p,l,i16,u5]
  have a6 : step code u5=u6 := by
    have p : u5.pc=entry+17 := by simp [u5,u4,u3,nextNat,Nat.add_assoc]
    have l : u5.status=.running := live
    have n : u5.naturals 1=0 := by simp [u5,nextNat]
    simp [step,p,l,i17,n,u6]
  have z : execute code 6 s=u6 := by
    simp only [execute,Function.iterate_succ_apply,a1,a2,a3,a4,a5,a6,
      Function.iterate_zero_apply]
  dsimp only
  rw [z]
  simp [u6,u5,u4,u3,u2,u1,nextNat,readOutput,List.ofFn_succ]

/-- Terminal proof from the actual incoming state. Precision and output
correspondence are for the uniform padded encoding below the modulus degree. -/
theorem inverseTail_exec {F : Type*} [Field F]
    (code : Program) (s : State F) (entry n base d : ℕ) (p : F[X]) (g : F)
    (fetch : ∀ j < 18, code[entry+j]?=(inverseTail entry)[j]?)
    (pc : s.pc=entry) (live : s.status=.running) (gWidth : s.naturals 0=d)
    (r30 : s.naturals 30=n) (r31 : s.naturals 31=base) (apart : n ≤ base)
    (data : d=1 → g ≠ 0 ∧ s.fields 0=g ∧ ∀ j < n-1, s.fields (base+j)=p.coeff j) :
    let fuel := if d=1 then 11+5*(n-1) else 6
    let z := (step code)^[fuel] s
    z.status=.done ∧
      readOutput z = (if d=1 then ⟨[1],List.ofFn (fun i : Fin (n-1) ↦ p.coeff i*g⁻¹)⟩ else ⟨[0],[]⟩) ∧
      z.fieldOps=s.fieldOps+(if d=1 then 1+(n-1) else 0) ∧
      z.fieldSpace ≤ max s.fieldSpace (base+n+1) := by
  by_cases accept : d=1
  · obtain ⟨nonzero,co,src⟩ := data accept
    have unit := gWidth.trans accept
    have head := scale_head fetch pc live unit r30 r31 co nonzero src
    have cap : base+n+1 ≤ max s.fieldSpace (base+n+1) := le_max_right _ _
    have scaled := scale_loop fetch apart cap 0 (n-1) (Nat.zero_add _) head
    obtain ⟨done,out,ops,space⟩ := scale_exit fetch scaled cap
    simp only [accept, if_true]
    have clock : (step code)^[11+5*(n-1)] s =
        execute code 4 (execute code (5*(n-1)) (execute code 7 s)) := by
      change execute code (11+5*(n-1)) s = _
      rw [show 11+5*(n-1)=7+5*(n-1)+4 by omega,execute_add,execute_add]
    rw [clock]
    exact ⟨done,out,by rw [ops,Nat.add_assoc],space.le⟩
  · have fail : s.naturals 0 ≠ 1 := gWidth ▸ accept
    obtain ⟨done,out,charge,space⟩ := reject_exit fetch pc live fail
    simp only [accept,if_false,Nat.add_zero]
    exact ⟨done,out,charge,space.le.trans (le_max_left _ _)⟩

end ANTLocal.Ch17.InverseTerminal
end


@[expose] public section
namespace ANTLocal.Ch17.InverseTerminal

open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM ANTLocal.Ch17.DenseBezout

/-- Relate an executable tail at an arbitrary clock to the enclosing
program's run from its original encoded input. -/
theorem run_then_iterate_inverse {F : Type*} [Field F] (code : Program) (input : Input F)
    (time fuel : ℕ) : run code input (time+fuel) = (step code)^[fuel] (run code input time) := by
  induction fuel with
  | zero => simp
  | succ k ih => rw [Nat.add_succ,run,ih,Function.iterate_succ_apply']

/-- Complete the abstract row certificate on the same execution,
including zero extra charges for a rejected input. -/
theorem inverseTail_from_run {F : Type*} [Field F]
    (code : Program) (input : Input F) (time entry base : ℕ) (f h g l p : F[X])
    (fetch : ∀ i < 18, code[entry+i]?=(inverseTail entry)[i]?)
    (hf : f≠0) (common : ∀ a : F[X], a∣g ↔ a∣f ∧ a∣h) (row : f*l+h*p=g)
    (fits : width g=1 → width p≤f.natDegree)
    (pc : (run code input time).pc=entry) (live : (run code input time).status=.running)
    (wide : (run code input time).naturals 0=width g)
    (r30 : (run code input time).naturals 30=f.natDegree+1)
    (r31 : (run code input time).naturals 31=base)
    (apart : f.natDegree+1≤base)
    (gcd : width g=1 → (run code input time).fields 0=g.coeff 0)
    (right : width g=1 → ∀ i<f.natDegree, (run code input time).fields (base+i)=p.coeff i) :
    ∃ fuel,
      let s := run code input time
      let z := run code input (time+fuel)
      let out := readOutput z
      z.status=.done ∧
      ((¬ IsCoprime h f ∧ out.naturals=[0] ∧ out.fields=[]) ∨
        (IsCoprime h f ∧ out.naturals=[1] ∧
          (polynomialOfList out.fields).degree < f.degree ∧ f∣h*polynomialOfList out.fields-1)) ∧
      z.fieldOps≤s.fieldOps+(f.natDegree+1) ∧
      z.fieldSpace≤max s.fieldSpace (base+f.natDegree+2) := by
  let d := width g
  let n := f.natDegree+1
  let s := run code input time
  have nSub : n-1 = f.natDegree := Nat.add_sub_cancel _ _
  have source (accept : d=1) : g.coeff 0≠0 ∧ s.fields 0=g.coeff 0 ∧
      ∀ i<n-1, s.fields (base+i)=p.coeff i := by
    refine ⟨inverseTail_pivot accept,gcd accept,?_⟩
    intro i hi
    exact right accept i (by rwa [nSub] at hi)
  have result := inverseTail_exec code s entry n base d p (g.coeff 0)
    fetch pc live wide r30 r31 apart source
  let fuel := if d=1 then 11+5*(n-1) else 6
  let z := run code input (time+fuel)
  obtain ⟨done,out,ops,space⟩ := result
  have zRun : z=(step code)^[fuel] s := run_then_iterate_inverse code input time fuel
  refine ⟨fuel,?_⟩
  change z.status=.done ∧ _ ∧ z.fieldOps ≤ s.fieldOps+n ∧
    z.fieldSpace≤max s.fieldSpace (base+f.natDegree+2)
  rw [zRun]
  refine ⟨done,?_,?_,?_⟩
  · have outEq : readOutput (run code input (time+fuel)) =
        (if d=1 then ⟨[1],List.ofFn (fun i : Fin (n-1) ↦ p.coeff i*(g.coeff 0)⁻¹)⟩ else ⟨[0],[]⟩) :=
      (congrArg readOutput zRun).trans out
    rw [outEq,nSub]
    exact inverseTail_output_spec f h g l p hf common row fits
  · rw [ops]
    apply Nat.add_le_add_left
    split <;> omega
  · exact space.trans (max_le_max_left _ (by dsimp [n]; omega))

end ANTLocal.Ch17.InverseTerminal
end


@[expose] public section
namespace ANTLocal.Ch17.InverseMachine

open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM DenseBezout

/-- The encoded size of the zero input is one and its active size is zero.
For a strictly smaller input the actual divisor always fits in the modulus bank. -/
theorem inverse_input_banks {F : Type*} [Field F] [DecidableEq F] (f h : F[X])
    (hf : f ≠ 0) (lt : h.degree < f.degree) :
    let n := f.natDegree+1
    let p := h.natDegree+1
    let s := initial (polynomialInput [] [f,h])
    width f=n ∧ p ≤ n ∧ s.naturals 0=n ∧ s.naturals 1=p ∧ s.fieldSpace=n+p ∧
      (∀ i < n, s.fields i=f.coeff i) ∧
      (∀ i < p, s.fields (n+i)=h.coeff i) ∧
      (∀ i, n+p ≤ i → s.fields i=0) ∧
      (width h=if p=1 ∧ h.coeff 0=0 then 0 else p) := by
  let n := f.natDegree+1
  let p := h.natDegree+1
  let A := polynomialCoefficients f
  let B := polynomialCoefficients h
  have la : A.length=n := by simp [A,n,polynomialCoefficients]
  have lb : B.length=p := by simp [B,p,polynomialCoefficients]
  have hfWidth : width f=n := by simp [width,hf,n]
  have pLe : p ≤ n := by
    by_cases eq : h=0
    · simp [p,n,eq]
    · rw [degree_eq_natDegree eq,degree_eq_natDegree hf] at lt
      have small : h.natDegree < f.natDegree := WithBot.coe_lt_coe.mp lt
      exact Nat.succ_le_succ small.le
  have raw : (polynomialInput [] [f,h]).fields=A++B := by
    simp [polynomialInput,A,B]
  have read := fun i => show (initial (polynomialInput [] [f,h])).fields i=((A++B)[i]?).getD 0 by
    rw [initial,raw]
  refine ⟨hfWidth,pLe,rfl,rfl,?_,?_,?_,?_,?_⟩
  · change (polynomialInput [] [f,h]).fields.length=n+p
    rw [raw,List.length_append,la,lb]
  · intro i hi
    rw [read,List.getElem?_append_left (by rwa [la])]
    change (A[i]?).getD 0=f.coeff i
    rw [List.getElem?_eq_getElem (by rwa [la])]
    simp only [A,polynomialCoefficients,List.getElem_ofFn,Option.getD_some]
  · intro i hi
    rw [read,List.getElem?_append_right (by rw [la];omega),la,Nat.add_sub_cancel_left]
    change (B[i]?).getD 0=h.coeff i
    rw [List.getElem?_eq_getElem (by rwa [lb])]
    simp only [B,polynomialCoefficients,List.getElem_ofFn,Option.getD_some]
  · intro i hi
    rw [read,List.getElem?_eq_none (by rw [List.length_append,la,lb];omega)]
    rfl
  · by_cases eq : h=0
    · simp [eq,p,width]
    · have won : width h=p := by simp [width,eq,p]
      have no : ¬(p=1 ∧ h.coeff 0=0) := by
        intro ⟨one,z⟩
        have degree : h.natDegree=0 := by dsimp [p] at one;omega
        exact (leadingCoeff_ne_zero.mpr eq) (by simpa [leadingCoeff,degree] using z)
      rw [if_neg no]
      exact won

/-- The initial words match long division's register convention, then jump
to a separate initialization block without touching the field input. -/
def inversePrefix (setup : ℕ) : Program :=
  [.natConst 2 0, .natConst 3 1, .natAdd 4 0 2,
   .natAdd 5 4 1, .natAdd 6 5 3, .jump setup]

/-- Zero-extended input already supplies the all-zero first coefficient bank.
Write the unit of the second bank, then detect the width-one encoded zero. -/
def inverseSetupCode (entry loop terminal : ℕ) : Program :=
  [.natAdd 12 4 4, .natAdd 12 12 3, .natAdd 12 12 3,
   .natAdd 18 4 3, .natAdd 13 12 18, .fieldConst 13 1,
   .branchNatEq 1 3 (entry+7) loop, .branchFieldZero 4 (entry+8) loop,
   .natConst 1 0, .natAdd 5 4 2, .natAdd 6 5 3, .jump terminal]

theorem inverseSetupCode_length (entry loop terminal : ℕ) :
    (inverseSetupCode entry loop terminal).length=12 := rfl

structure InverseStart {F : Type*} [Field F] [DecidableEq F] (s : State F)
    (f h : F[X]) (loop terminal : ℕ) : Prop where
  live : s.status=.running
  pc : s.pc=(if h=0 then terminal else loop)
  r0 : s.naturals 0=width f
  r1 : s.naturals 1=width h
  r2 : s.naturals 2=0
  r3 : s.naturals 3=1
  r4 : s.naturals 4=width f
  r5 : s.naturals 5=width f+width h
  r6 : s.naturals 6=width f+width h+1
  r12 : s.naturals 12=2*width f+2
  r13 : s.naturals 13=2*width f+2+(width f+1)
  r18 : s.naturals 18=width f+1
  fBank : ∀ i < width f, s.fields i=f.coeff i
  hBank : ∀ i < width h, s.fields (width f+i)=h.coeff i
  zeroBank : ∀ i < width f+1, s.fields (2*width f+2+i)=(0 : F[X]).coeff i
  unitBank : ∀ i < width f+1, s.fields (2*width f+2+(width f+1)+i)=(1 : F[X]).coeff i
  ops : s.fieldOps ≤ 1
  room : s.fieldSpace ≤ 2*width f+2+2*(width f+1)
  inputPresent : width f+width h ≤ s.fieldSpace

private theorem inverse_run_add {F : Type*} [Field F]
    (code : Program) (input : Input F) (a b : ℕ) :
    run code input (a+b)=(step code)^[b] (run code input a) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [←Nat.add_assoc,run,ih,Function.iterate_succ_apply']

private theorem inv_prefix {F : Type*} [Field F] (code : Program) (f h : F[X]) (setup : ℕ)
    (fetch : ∀ i < 6, code[i]?=(inversePrefix setup)[i]?) :
    let s := run code (polynomialInput [] [f,h]) 6
    let init := initial (polynomialInput [] [f,h])
    let n := f.natDegree+1
    let p := h.natDegree+1
    s.pc=setup ∧ s.status=.running ∧ s.naturals 0=n ∧ s.naturals 1=p ∧
      s.naturals 2=0 ∧ s.naturals 3=1 ∧ s.naturals 4=n ∧ s.naturals 5=n+p ∧
      s.naturals 6=n+p+1 ∧ s.fields=init.fields ∧ s.fieldOps=0 ∧ s.fieldSpace=init.fieldSpace := by
  have a0 : code[0]?=some (.natConst 2 0) := fetch 0 (by decide)
  have a1 : code[1]?=some (.natConst 3 1) := fetch 1 (by decide)
  have a2 : code[2]?=some (.natAdd 4 0 2) := fetch 2 (by decide)
  have a3 : code[3]?=some (.natAdd 5 4 1) := fetch 3 (by decide)
  have a4 : code[4]?=some (.natAdd 6 5 3) := fetch 4 (by decide)
  have a5 : code[5]?=some (.jump setup) := fetch 5 (by decide)
  simp [run,step,initial,nextNat,a0,a1,a2,a3,a4,a5,polynomialInput]

private def setupFuel (p : ℕ) (zero : Prop) [Decidable zero] : ℕ :=
  if p=1 then if zero then 12 else 8 else 7

set_option maxHeartbeats 1300000 in
-- Symbolic header lengths still require reducing several fixed instructions at all state projections.
private theorem setup_execution {F : Type*} [Field F] [DecidableEq F] (code : Program)
    (s : State F) (entry loop terminal n p : ℕ)
    (fetch : ∀ i < 12, code[entry+i]?=(inverseSetupCode entry loop terminal)[i]?)
    (pc : s.pc=entry) (live : s.status=.running)
    (ra0 : s.naturals 0=n) (ra1 : s.naturals 1=p) (ra2 : s.naturals 2=0)
    (ra3 : s.naturals 3=1) (ra4 : s.naturals 4=n) (ra5 : s.naturals 5=n+p)
    (ra6 : s.naturals 6=n+p+1) (pLe : p ≤ n) :
    let base := 2*n+2+(n+1)
    let zero := p=1 ∧ s.fields n=0
    let m := if zero then 0 else p
    let z := (step code)^[setupFuel p (s.fields n=0)] s
    z.pc=(if zero then terminal else loop) ∧ z.status=.running ∧
      z.naturals 0=n ∧ z.naturals 1=m ∧ z.naturals 2=0 ∧ z.naturals 3=1 ∧
      z.naturals 4=n ∧ z.naturals 5=n+m ∧ z.naturals 6=n+m+1 ∧
      z.naturals 12=2*n+2 ∧ z.naturals 13=base ∧ z.naturals 18=n+1 ∧
      z.fields=Function.update s.fields base 1 ∧
      z.fieldOps ≤ s.fieldOps+1 ∧ z.fieldSpace=max s.fieldSpace (base+1) := by
  classical
  have flags : Decidable (s.fields n=0) := Classical.propDecidable _
  let base := 2*n+2+(n+1)
  let mem := Function.update s.fields base 1
  let b := (step code)^[6] s
  have calls (j : ℕ) (hj : j < 12) := fetch j hj
  have g0 : code[entry]?=some (.natAdd 12 4 4) := by simpa [inverseSetupCode] using calls 0 (by decide)
  have g1 : code[entry+1]?=some (.natAdd 12 12 3) := calls 1 (by decide)
  have g2 : code[entry+2]?=some (.natAdd 12 12 3) := calls 2 (by decide)
  have g3 : code[entry+3]?=some (.natAdd 18 4 3) := calls 3 (by decide)
  have g4 : code[entry+4]?=some (.natAdd 13 12 18) := calls 4 (by decide)
  have g5 : code[entry+5]?=some (.fieldConst 13 1) := calls 5 (by decide)
  have g6 : code[entry+6]?=some (.branchNatEq 1 3 (entry+7) loop) := calls 6 (by decide)
  have g7 : code[entry+7]?=some (.branchFieldZero 4 (entry+8) loop) := calls 7 (by decide)
  have g8 : code[entry+8]?=some (.natConst 1 0) := calls 8 (by decide)
  have g9 : code[entry+9]?=some (.natAdd 5 4 2) := calls 9 (by decide)
  have g10 : code[entry+10]?=some (.natAdd 6 5 3) := calls 10 (by decide)
  have g11 : code[entry+11]?=some (.jump terminal) := calls 11 (by decide)
  have a : b.pc=entry+6 ∧ b.status=.running ∧
      b.naturals 0=n ∧ b.naturals 1=p ∧ b.naturals 2=0 ∧ b.naturals 3=1 ∧
      b.naturals 4=n ∧ b.naturals 5=n+p ∧ b.naturals 6=n+p+1 ∧
      b.naturals 12=2*n+2 ∧ b.naturals 13=base ∧ b.naturals 18=n+1 ∧
      b.fields=mem ∧ b.fieldOps=s.fieldOps ∧ b.fieldSpace=max s.fieldSpace (base+1) := by
    simp only [b,show (6 : ℕ)=5+1 from rfl,Function.iterate_succ_apply']
    simp [step,pc,live,nextNat,nextField,touch,g0,g1,g2,g3,g4,g5,
      ra0,ra1,ra2,ra3,ra4,ra5,ra6,base,mem,Nat.add_assoc,two_mul]
  obtain ⟨bp,bl,b0,b1,b2,b3,b4,b5,b6,b12,b13,b18,bf,bo,bs⟩ := a
  have mN : b.fields n=s.fields n := by
    rw [bf,show mem=Function.update s.fields base 1 from rfl,Function.update_of_ne (by dsimp [base];omega)]
  have memSpace : max (max s.fieldSpace (base+1)) (n+1)=max s.fieldSpace (base+1) := by
    exact max_eq_left ((by dsimp [base];omega : n+1 ≤ base+1).trans (le_max_right _ _))
  have rel : max b.fieldSpace (n+1)=b.fieldSpace := by rw [bs,memSpace]
  have hop : step code b = {b with pc:=if p=1 then entry+7 else loop} := by
    simp [step,bp,bl,g6,b1,b3]
  dsimp only
  by_cases one : p=1
  · let j := {b with pc:=entry+7}
    have enter : step code b=j := by simpa only [if_pos one] using hop
    let t := {b with pc:=if s.fields n=0 then entry+8 else loop, fieldOps:=b.fieldOps+1}
    have test : step code j=t := by
      have controls : j.naturals 4=n := b4
      have cell : j.fields n=s.fields n := mN
      have status : j.status=.running := bl
      have address : j.pc=entry+7 := rfl
      have rr : j.fieldSpace=b.fieldSpace := rfl
      have actual : step code j =
          touch {b with pc:=if s.fields n=0 then entry+8 else loop, fieldOps:=b.fieldOps+1} [n] := by
        rw [step]
        simp only [j,bl,ne_self_iff_false,if_false,g7,b4,mN]
      rw [actual]
      simp only [touch,List.foldl_cons,List.foldl_nil,rel,t]
    by_cases zero : s.fields n=0
    · let w := nextNat t 1 0
      let x := nextNat w 5 n
      let y := nextNat x 6 (n+1)
      have tc : t.pc=entry+8 := if_pos zero
      have tl : t.status=.running := bl
      have w1 : step code t=w := by simp [step,tc,tl,g8,w]
      have wp : w.pc=entry+9 := by simp [w,nextNat,tc,Nat.add_assoc]
      have wl : w.status=.running := tl
      have w4 : w.naturals 4=n := by simpa [w,nextNat,t] using b4
      have w2 : w.naturals 2=0 := by simpa [w,nextNat,t] using b2
      have w2s : step code w=x := by simp [step,wp,wl,g9,w4,w2,x]
      have xp : x.pc=entry+10 := by simp [x,nextNat,wp,Nat.add_assoc]
      have xl : x.status=.running := tl
      have x5 : x.naturals 5=n := by simp [x,nextNat]
      have x3 : x.naturals 3=1 := by simpa [x,w,nextNat,t] using b3
      have w3s : step code x=y := by simp [step,xp,xl,g10,x5,x3,y]
      have yp : y.pc=entry+11 := by simp [y,nextNat,xp,Nat.add_assoc]
      have yl : y.status=.running := tl
      have last : step code y={y with pc:=terminal} := by simp [step,yp,yl,g11]
      have ran : (step code)^[12] s={y with pc:=terminal} := by
        rw [show (12:ℕ)=6+6 from rfl,Function.iterate_add_apply]
        change (step code)^[6] b=_
        rw [show (6:ℕ)=5+1 from rfl,Function.iterate_succ_apply',
          show (5:ℕ)=4+1 from rfl,Function.iterate_succ_apply',
          show (4:ℕ)=3+1 from rfl,Function.iterate_succ_apply',
          show (3:ℕ)=2+1 from rfl,Function.iterate_succ_apply',
          show (2:ℕ)=1+1 from rfl,Function.iterate_succ_apply',
          Function.iterate_one,enter,test,w1,w2s,w3s,last]
      simp [setupFuel,one,zero,ran,y,x,w,t,nextNat,bl,b0,b1,b2,b3,b4,b5,b6,b12,b13,b18,bf,bo,bs,base,mem]
    · have ran : (step code)^[8] s=t := by
        rw [show (8:ℕ)=2+6 from rfl,Function.iterate_add_apply]
        change (step code)^[2] b=t
        rw [show (2:ℕ)=1+1 from rfl,Function.iterate_succ_apply',Function.iterate_one,enter,test]
      simp [setupFuel,one,zero,ran,t,bl,b0,b1,b2,b3,b4,b5,b6,b12,b13,b18,bf,bo,bs,base,mem]
  · have ran : (step code)^[7] s = {b with pc:=loop} := by
      rw [show (7:ℕ)=1+6 from rfl,Function.iterate_add_apply,Function.iterate_one]
      change step code b=_
      simpa only [if_neg one] using hop
    simp [setupFuel,one,ran,bl,b0,b1,b2,b3,b4,b5,b6,b12,b13,b18,bf,bo,bs,base,mem]


set_option maxHeartbeats 700000 in
-- The canonical encoding is composed with the two tested startup paths.
/-- Execute the actual startup tape from the standard input encoding.
Both zero and nonzero divisors arrive at the corresponding program counter. -/
theorem inverse_start_correct {F : Type*} [Field F] [DecidableEq F] (code : Program)
    (f h : F[X]) (setup loop terminal : ℕ) (hf : f ≠ 0) (lt : h.degree < f.degree)
    (prefixFetch : ∀ i < 6, code[i]?=(inversePrefix setup)[i]?)
    (prep : ∀ i < 12, code[setup+i]?=(inverseSetupCode setup loop terminal)[i]?) :
    ∃ fuel, InverseStart (run code (polynomialInput [] [f,h]) fuel) f h loop terminal := by
  classical
  let n := f.natDegree+1
  let p := h.natDegree+1
  let input := polynomialInput [] [f,h]
  let s := run code input 6
  let a := 2*n+2
  let base := a+(n+1)
  obtain ⟨nf,pLe,_,_,initialSpace,fCoeff,hCoeff,unused,hWidth⟩ := inverse_input_banks f h hf lt
  obtain ⟨pc,live,r0,r1,r2,r3,r4,r5,r6,fields,ops,space⟩ := inv_prefix code f h setup prefixFetch
  have read : s.fields n=h.coeff 0 := by
    rw [show s.fields=(initial input).fields from fields]
    have at0 := hCoeff 0 (Nat.zero_lt_succ _)
    simpa only [Nat.add_zero] using at0
  let elapsed := setupFuel p (s.fields n=0)
  let z := (step code)^[elapsed] s
  have hWidth' : width h = if p=1 ∧ s.fields n=0 then 0 else p := by
    rw [read]
    exact hWidth
  have branch : (p=1 ∧ s.fields n=0) ↔ h=0 := by
    rw [read]
    constructor
    · intro ⟨one,zero⟩
      have d0 : h.natDegree=0 := by dsimp [p] at one;omega
      rw [eq_C_of_natDegree_eq_zero d0,zero,C_0]
    · intro eq
      simp [eq,p]
  obtain ⟨zp,zl,z0,z1,z2,z3,z4,z5,z6,z12,z13,z18,zf,zo,zs⟩ :=
    setup_execution code s setup loop terminal n p prep pc live r0 r1 r2 r3 r4 r5 r6 pLe
  have finished : run code input (6+elapsed)=z := inverse_run_add code input 6 elapsed
  refine ⟨6+elapsed,?_⟩
  change InverseStart (run code input (6+elapsed)) f h loop terminal
  rw [finished]
  refine ⟨zl,?_,z0.trans nf.symm,z1.trans hWidth'.symm,z2,z3,z4.trans nf.symm,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have jump : z.pc=(if p=1 ∧ s.fields n=0 then terminal else loop) := zp
    by_cases hz : h=0
    · simp only [if_pos (branch.mpr hz),if_pos hz] at jump ⊢
      exact jump
    · simp only [if_neg (fun a => hz (branch.mp a)),if_neg hz] at jump ⊢
      exact jump
  · simpa only [nf,hWidth'] using z5
  · simpa only [nf,hWidth'] using z6
  · simpa only [nf] using z12
  · simpa only [nf] using z13
  · simpa only [nf] using z18
  · intro i hi
    have bound : i < n := by rwa [nf] at hi
    rw [zf,Function.update_of_ne (by dsimp [base,a];omega),fields]
    exact fCoeff i bound
  · intro i hi
    have divLe : width h ≤ p := by rw [hWidth'];split <;> omega
    rw [nf,zf,Function.update_of_ne (by dsimp [base,a];omega),fields]
    exact hCoeff i (hi.trans_le divLe)
  · intro i hi
    rw [nf] at hi ⊢
    rw [zf,Function.update_of_ne (by dsimp [base,a];omega),fields,unused _ (by omega),coeff_zero]
  · intro i hi
    rw [nf] at hi ⊢
    change z.fields (base+i)=(1 : F[X]).coeff i
    by_cases h0 : i=0
    · subst i
      change z.fields (base+0)= (1 : F[X]).coeff 0
      have eq : z.fields=Function.update s.fields base 1 := zf
      simp [eq]
    · rw [zf,Function.update_of_ne (by omega),fields,unused _ (by dsimp [base,a];omega)]
      simp [coeff_one,h0]
  · have c : z.fieldOps ≤ s.fieldOps+1 := zo
    rw [show s.fieldOps=0 from ops] at c
    simpa only [Nat.zero_add] using c
  · have zspace : z.fieldSpace=max s.fieldSpace (base+1) := zs
    rw [zspace,show s.fieldSpace=n+p from space.trans initialSpace,nf]
    dsimp [base,a]
    exact max_le (by omega) (by omega)
  · have zspace : z.fieldSpace=max s.fieldSpace (base+1) := zs
    rw [zspace,show s.fieldSpace=n+p from space.trans initialSpace,nf]
    have divLe : width h ≤ p := by rw [hWidth'];split <;> omega
    exact (Nat.add_le_add_left divLe _).trans (le_max_left _ _)

end ANTLocal.Ch17.InverseMachine
end


@[expose] public section
namespace ANTLocal.Ch17.InverseMachine

open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM DenseBezout

/-- Drop in the sum of the active row widths controls the number of physical
cancellations. The coefficient columns are deliberately absent from the rank. -/
noncomputable def inverseRank {F : Type*} [Field F] (z : Rows F) : ℕ :=
  width z.first.remainder+width z.second.remainder

theorem inverse_step_budget (N A after charge : ℕ)
    (hN : 0 < N) (widthBound : A ≤ N)
    (cost : charge≤(2*N+2*(N+1)+3)+(A-after)) :
    charge ≤ 10*N := by omega

theorem inverse_final_budget (N : ℕ) (positive : 0 < N) :
    1 + (2*N)*(10*N) + N ≤ 32*N^2 ∧ 2*N+2+2*(N+1) ≤ 32*N := by
  constructor
  · have small : N ≤ N^2 := by
      simpa [pow_two] using Nat.mul_le_mul_left N (show 1 ≤ N by omega)
    have one : 1 ≤ N^2 := (show 1 ≤ N by omega).trans small
    nlinarith
  · omega

attribute [local irreducible] run

/-- Compose the operator, zero-divisor exit and linear-memory proof in the
same physical execution. No suffix may restart from another input. -/
theorem inverse_ranked_execution {F : Type*} [Field F]
    (code : Program) (input : Input F) (N : ℕ) (hN : 0 < N)
    (Ready : State F → Rows F → Prop) (Answer : Output F → Prop)
    (time : ℕ) (rows : Rows F)
    (initialReady : Ready (run code input time) rows)
    (initialRank : inverseRank rows ≤ 2*N)
    (initialCharge : (run code input time).fieldOps ≤ 1)
    (advance_actual : ∀ time z, Ready (run code input time) z → z.second.remainder ≠ 0 →
      ∃ fuel, Ready (run code input (time+fuel)) (advance z) ∧
        inverseRank (advance z) < inverseRank z ∧
        (run code input (time+fuel)).fieldOps≤(run code input time).fieldOps+10*N)
    (exit_actual : ∀ time z, Ready (run code input time) z → z.second.remainder=0 →
      ∃ fuel, (run code input (time+fuel)).status=.done ∧
        Answer (readOutput (run code input (time+fuel))) ∧
        (run code input (time+fuel)).fieldOps≤(run code input time).fieldOps+N ∧
        (run code input (time+fuel)).fieldSpace ≤ 2*N+2+2*(N+1)) :
    ∃ out, Answer out ∧ ComputesWithWorkspace code input out (32*N^2) (32*N) := by
  have follow (rank time : ℕ) (z : Rows F)
      (hrank : inverseRank z=rank) (ready : Ready (run code input time) z) :
      ∃ time', (run code input time').status=.done ∧
        Answer (readOutput (run code input time')) ∧
        (run code input time').fieldOps≤(run code input time).fieldOps+rank*(10*N)+N ∧
        (run code input time').fieldSpace ≤ 2*N+2+2*(N+1) := by
    induction rank using Nat.strong_induction_on generalizing time z with
    | h rank ih =>
        by_cases endNow : z.second.remainder=0
        · obtain ⟨fuel,done,answer,charge,room⟩ := exit_actual time z ready endNow
          exact ⟨time+fuel,done,answer,by omega,room⟩
        · obtain ⟨fuel,next,drop,advance_cost⟩ := advance_actual time z ready endNow
          obtain ⟨last,done,answer,cost,room⟩ :=
            ih (inverseRank (advance z)) (by omega) (time+fuel) (advance z) rfl next
          refine ⟨last,done,answer,?_,room⟩
          have addRank : (inverseRank (advance z)+1)*(10*N) ≤ rank*(10*N) :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul,Nat.one_mul] at addRank
          omega
  obtain ⟨tau,done,answer,charge,cap⟩ := follow (inverseRank rows) time rows rfl initialReady
  have bound := inverse_final_budget N hN
  have scaled := Nat.mul_le_mul_right (10*N) initialRank
  have timeCost : (run code input tau).fieldOps ≤ 32*N^2 := by omega
  have spaceCost : (run code input tau).fieldSpace ≤ input.fields.length+32*N :=
    cap.trans (bound.2.trans (Nat.le_add_left _ _))
  exact ⟨readOutput (run code input tau),answer,tau,_,_,⟨done,rfl,rfl,rfl⟩,timeCost,spaceCost⟩

end ANTLocal.Ch17.InverseMachine
end


@[expose] public section
namespace ANTLocal.Ch17.InverseMachine

open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM
open ANTLocal.Ch17.BezoutColumn ANTLocal.Ch17.BezoutExchange ANTLocal.Ch17.InverseTerminal

def inverseFinishRegisters : Program := [.natAdd 30 4 2, .natAdd 31 12 2]

/-- Fixed targets for row exchange, encoded input preparation and output. -/
def inverseSuffix : Program :=
  rowsTape 25 6 78 ++ inverseSetupCode 66 6 78 ++ inverseFinishRegisters ++ inverseTail 80

def modularInverseProgram : Program := windowTape 66 inverseSuffix

theorem inverseProgram_fetch :
    (∀ i < 6, modularInverseProgram[i]?=(inversePrefix 66)[i]?) ∧
    (∀ i < 41, modularInverseProgram[25+i]?=(rowsTape 25 6 78)[i]?) ∧
    (∀ i < 12, modularInverseProgram[66+i]?=(inverseSetupCode 66 6 78)[i]?) ∧
    modularInverseProgram[78]?=some (.natAdd 30 4 2) ∧
    modularInverseProgram[79]?=some (.natAdd 31 12 2) ∧
    (∀ i < 18, modularInverseProgram[80+i]?=(inverseTail 80)[i]?) := by
  let A := rowsTape 25 6 78
  let B := inverseSetupCode 66 6 78
  let C := inverseFinishRegisters
  let D := inverseTail 80
  have a : A.length=41 := rowsTape_length _ _ _
  have b : B.length=12 := inverseSetupCode_length _ _ _
  have c : C.length=2 := rfl
  have d : D.length=18 := rfl
  have ab : (A++B).length=53 := by simp only [List.length_append,a,b]
  have abc : (A++B++C).length=55 := by simp only [List.length_append,a,b,c]
  have suff : inverseSuffix=A++B++C++D := rfl
  have n : inverseSuffix.length=73 := by rw [suff,List.length_append,abc,d]
  have fromSuffix (i : ℕ) (hi : i < 73) :
      modularInverseProgram[25+i]?=(A++B++C++D)[i]? := by
    have v := windowTape_suffix 66 inverseSuffix i (by rwa [n])
    simpa only [modularInverseProgram,suff] using v
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    have cases : i=5 ∨ i<5 := by omega
    rcases cases with rfl | small
    · exact windowTape_setup 66 inverseSuffix
    · unfold modularInverseProgram
      rw [windowTape_body 66 inverseSuffix i (by omega) (by omega) (by omega)]
      interval_cases i <;> rfl
  · intro i hi
    rw [fromSuffix i (by omega),List.getElem?_append_left (by
      simp only [List.length_append,a,b,c];omega),List.getElem?_append_left (by
      simp only [List.length_append,a,b];omega),List.getElem?_append_left (by rwa [a])]
  · intro i hi
    have eq : 66+i=25+(41+i) := by omega
    change modularInverseProgram[66+i]?=B[i]?
    rw [eq,fromSuffix (41+i) (by omega),List.getElem?_append_left (by omega),
      List.getElem?_append_left (by omega),List.getElem?_append_right (by omega),
      a,Nat.add_sub_cancel_left]
  · have eq := fromSuffix 53 (by decide)
    rw [List.getElem?_append_left (by omega),List.getElem?_append_right (by omega),ab] at eq
    exact eq
  · have eq := fromSuffix 54 (by decide)
    rw [List.getElem?_append_left (by omega),List.getElem?_append_right (by omega),ab] at eq
    exact eq
  · intro i hi
    have eq : 80+i=25+(55+i) := by omega
    change modularInverseProgram[80+i]?=D[i]?
    rw [eq,fromSuffix (55+i) (by omega),List.getElem?_append_right (by omega),abc,
      Nat.add_sub_cancel_left]

attribute [local irreducible] run

/-- A terminal row keeps its width and coefficients while the scale stage
receives explicit pointers to its source bank and the input degree. -/
theorem inverse_program_finish_registers {F : Type*} [Field F]
    (input : Input F) (time N : ℕ)
    (pc : (run modularInverseProgram input time).pc=78)
    (live : (run modularInverseProgram input time).status=.running)
    (r2 : (run modularInverseProgram input time).naturals 2=0)
    (r4 : (run modularInverseProgram input time).naturals 4=N)
    (r12 : (run modularInverseProgram input time).naturals 12=2*N+2) :
    let s := run modularInverseProgram input time
    let z := run modularInverseProgram input (time+2)
    z.pc=80 ∧ z.status=.running ∧ z.naturals 30=N ∧ z.naturals 31=2*N+2 ∧
      z.naturals 0=s.naturals 0 ∧ z.fields=s.fields ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace := by
  have first := inverseProgram_fetch.2.2.2.1
  have second := inverseProgram_fetch.2.2.2.2.1
  dsimp only
  simp only [run]
  simp [step,pc,live,first,second,r2,r4,r12,nextNat,Function.update_of_ne]

end ANTLocal.Ch17.InverseMachine
end


@[expose] public section
namespace ANTLocal.Ch17.DenseBezout

open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM
open ANTLocal.Ch17.LongRemainder ANTLocal.Ch17.BezoutColumn ANTLocal.Ch17.BezoutExchange
open ANTLocal.Ch17.InverseMachine ANTLocal.Ch17.InverseTerminal

variable {F : Type*} [Field F]

private structure InverseReady (f h : F[X]) (s : State F) (rows : Rows F) : Prop where
  pc : s.pc=(if width rows.second.remainder=0 then 78 else 6)
  banks : WindowStart {s with pc := 6} (width f) (width f+1)
    rows.first.remainder rows.second.remainder rows.first.rightCoeff rows.second.rightCoeff
  law : Good f h (width f+1) rows
  reduced : RightReduced (width f) rows

private theorem inverse_ready_at6 {f h : F[X]} {s : State F} {z : Rows F}
    (ready : InverseReady f h s z) (live : z.second.remainder ≠ 0) :
    WindowStart s (width f) (width f+1)
      z.first.remainder z.second.remainder z.first.rightCoeff z.second.rightCoeff := by
  have pos := width_pos.mpr live
  have pc : s.pc=6 := ready.pc.trans (if_neg (by omega))
  have swap : {s with pc := 6}=s := by rw [←pc]
  simpa only [swap] using ready.banks

private theorem inverse_rank_drop {f h : F[X]} {z : Rows F}
    (law : Good f h (width f+1) z) (nonzero : z.second.remainder ≠ 0) :
    Good f h (width f+1) (advance z) ∧ inverseRank (advance z) < inverseRank z :=
  advance_good f h (width f+1) z law nonzero

private theorem inverse_input_width_lt {f h : F[X]} (hf : f ≠ 0) (lt : h.degree < f.degree) :
    width h < width f := width_lt_iff.mpr lt

section
attribute [local irreducible] run

set_option maxHeartbeats 1500000 in
-- Keep the input and the physical branch clocks implicit in the polynomial invariant.
private theorem inverse_ready_initial [DecidableEq F] (f h : F[X]) (hf : f ≠ 0) (lt : h.degree < f.degree) :
    let input := polynomialInput [] [f,h]
    ∃ clock, InverseReady f h (run modularInverseProgram input clock) (startRows f h) ∧
      (run modularInverseProgram input clock).fieldOps ≤ 1 ∧ inverseRank (startRows f h) ≤ 2*width f := by
  let N := width f
  let input := polynomialInput [] [f,h]
  have less : width h < N := inverse_input_width_lt hf lt
  have initialGood : Good f h (N+1) (startRows f h) := good_start f h N le_rfl less.le
  have initialReduced : RightReduced N (startRows f h) := rightReduced_start less
  obtain ⟨clock,physical⟩ := inverse_start_correct modularInverseProgram f h 66 6 78 hf lt
    inverseProgram_fetch.1 inverseProgram_fetch.2.2.1
  let s := run modularInverseProgram input clock
  have phys : InverseStart s f h 6 78 := physical
  have initialRows : startRows f h = (⟨⟨f,1,0⟩,⟨h,0,1⟩⟩ : Rows F) := by
    unfold startRows orderRows
    exact if_pos less.le
  refine ⟨clock,⟨?_,?_,initialGood,initialReduced⟩,phys.ops,?_⟩
  · change s.pc = (if width (startRows f h).second.remainder=0 then 78 else 6)
    rw [initialRows]
    by_cases hz : h=0
    · have size : width h=0 := by rw [hz,width_zero]
      exact (phys.pc.trans (if_pos hz)).trans (if_pos size).symm
    · have pos := width_pos.mpr hz
      have nz : width h ≠ 0 := by omega
      exact (phys.pc.trans (if_neg hz)).trans (if_neg nz).symm
  · rw [initialRows]
    have first : width (0 : F[X])+width h ≤ N+1 := by rw [width_zero,Nat.zero_add]; omega
    have second : width (1 : F[X])+width f ≤ N+1 := by
      have hw : width (1 : F[X])=1 := by simp [width]
      rw [hw]
      omega
    exact ⟨rfl,phys.live,phys.r0,phys.r1,phys.r2,phys.r3,phys.r4,phys.r5,phys.r6,phys.r12,
      phys.r13,phys.r18,phys.inputPresent,phys.room,le_rfl,less.le,first,second,
      phys.fBank,phys.hBank,phys.zeroBank,phys.unitBank⟩
  · rw [initialRows]
    change N+width h ≤ 2*N
    omega

set_option maxHeartbeats 2000000 in
-- Compose the measured cancellation and optional row exchange at symbolic clocks.
private theorem inverse_ready_next (input : Input F) (f h : F[X]) (hf : f ≠ 0)
    (time : ℕ) (z : Rows F) (ready : InverseReady f h (run modularInverseProgram input time) z)
    (nonzero : z.second.remainder ≠ 0) :
    ∃ fuel, InverseReady f h (run modularInverseProgram input (time+fuel)) (advance z) ∧
      inverseRank (advance z) < inverseRank z ∧
      (run modularInverseProgram input (time+fuel)).fieldOps ≤
        (run modularInverseProgram input time).fieldOps+10*width f := by
  let N := width f
  let M := N+1
  let a := z.first
  let b := z.second
  let updated := updateRow a b
  let before := run modularInverseProgram input time
  have pos : 0 < N := width_pos.mpr hf
  have ordered : width b.remainder ≤ width a.remainder := ready.law.ordered
  have inBank := inverse_ready_at6 ready nonzero
  have ⟨newLaw,drop⟩ := inverse_rank_drop ready.law nonzero
  have right := rightReduced_advance N z nonzero ready.reduced
    (rightUpdated_cross N z ordered nonzero inBank.leftCross inBank.rightCross)
  obtain ⟨fuel,result,widthDrop,cost⟩ := window_cancel 66 inverseSuffix inBank nonzero ordered
  let middle := time+fuel
  let out := run modularInverseProgram input middle
  have clock : out=(step modularInverseProgram)^[fuel] before :=
    run_then_iterate_inverse modularInverseProgram input time fuel
  have data : WindowStart out N M updated.remainder b.remainder updated.rightCoeff b.rightCoeff := by
    rw [clock]
    exact result
  have cost' : out.fieldOps ≤ before.fieldOps+(2*N+2*M+3)+(width a.remainder-width updated.remainder) := by
    rw [clock]
    exact cost
  have oneBudget : out.fieldOps ≤ before.fieldOps+10*N := by
    have hA : width a.remainder ≤ N := inBank.leftFit
    have hdiff : width a.remainder-width updated.remainder ≤ N :=
      (Nat.sub_le _ _).trans hA
    change out.fieldOps ≤ before.fieldOps+(2*N+2*(N+1)+3)+(width a.remainder-width updated.remainder) at cost'
    omega
  by_cases keep : width b.remainder ≤ width updated.remainder
  · have next : advance z=(⟨updated,b⟩ : Rows F) := if_pos keep
    have fixPc : {out with pc := 6}=out := by rw [←data.pc]
    have head : out.pc=(if width b.remainder=0 then 78 else 6) := by
      have pn : 0 < width b.remainder := width_pos.mpr nonzero
      exact data.pc.trans (if_neg (by omega)).symm
    have newReady : InverseReady f h out (advance z) := by
      refine ⟨?_,?_,newLaw,right⟩
      · rw [next]
        exact head
      · rw [next,fixPc]
        exact data
    exact ⟨fuel,newReady,drop,oneBudget⟩
  · have small : width updated.remainder < width b.remainder := Nat.lt_of_not_ge keep
    let swappedAt := middle+1
    let front := run modularInverseProgram input swappedAt
    have stepOut : front={out with pc := 25} := by
      change run modularInverseProgram input (middle+1)={out with pc := 25}
      rw [run]
      exact window_exit_small 66 inverseSuffix data small
    have layout : RowsLayout front N M (width updated.remainder) (width b.remainder) := by
      rw [stepOut]
      exact ⟨data.running,data.active,data.divisorWidth,data.zero,data.one,data.divisorBase,
        data.leftBase,data.rightBase,data.cap⟩
    have pc25 : front.pc=25 := by rw [stepOut]
    have exchange := rowsTape_correct modularInverseProgram input swappedAt 25 6 78 N M
      (width updated.remainder) (width b.remainder) inverseProgram_fetch.2.1 pc25 layout
    let nextAt := swappedAt+rowsFuel N M
    let y := run modularInverseProgram input nextAt
    have next : advance z=(⟨b,updated⟩ : Rows F) := if_neg keep
    have window : WindowStart {y with pc := 6} N M b.remainder updated.remainder
        b.rightCoeff updated.rightCoeff := by
      let g := exchange.layout
      refine ⟨rfl,g.live,g.leftWidth,g.rightWidth,g.zero,g.one,g.span,exchange.ratio,exchange.scratch,
        g.coeffLeft,g.coeffRight,g.coeffSpan,?_,?_,data.rightFit,data.leftFit,
        data.rightCross,data.leftCross,?_,?_,?_,?_⟩
      · have min : N+width b.remainder ≤ front.fieldSpace := by rw [stepOut]; exact data.minSpace
        have large : front.fieldSpace ≤ y.fieldSpace := by
          have ran : y=(step modularInverseProgram)^[rowsFuel N M] front :=
            run_then_iterate_inverse modularInverseProgram input swappedAt (rowsFuel N M)
          rw [ran]
          exact runWindow_fieldSpace_increases 66 inverseSuffix (rowsFuel N M) front
        exact ((Nat.add_le_add_left small.le N).trans min).trans large
      · have prev : front.fieldSpace ≤ 2*N+2+2*M := by rw [stepOut]; exact data.maxSpace
        exact exchange.room.trans (max_le prev le_rfl)
      · intro i hi
        have read := exchange.leftRemainder i hi
        rw [show front.fields=out.fields by rw [stepOut]] at read
        by_cases active : i < width b.remainder
        · exact (read.trans (if_pos active)).trans (data.right i active)
        · exact (read.trans (if_neg active)).trans (coeff_when_past _ _ (by omega)).symm
      · intro i hi
        have read := exchange.rightRemainder i (hi.trans_le data.leftFit)
        rw [show front.fields=out.fields by rw [stepOut]] at read
        exact read.trans (data.left i (hi.trans_le data.leftFit))
      · intro i hi
        have read := exchange.leftBezout i hi
        rw [show front.fields=out.fields by rw [stepOut]] at read
        exact read.trans (data.qBank i hi)
      · intro i hi
        have read := exchange.rightBezout i hi
        rw [show front.fields=out.fields by rw [stepOut]] at read
        exact read.trans (data.pBank i hi)
    have nextReady : InverseReady f h y (advance z) := by
      refine ⟨?_,?_,newLaw,right⟩
      · rw [next]
        exact exchange.pc
      · rw [next]
        exact window
    have pay : y.fieldOps ≤ before.fieldOps+10*N :=
      (exchange.charge.trans (by rw [stepOut] : front.fieldOps=out.fieldOps)).le.trans oneBudget
    have clocked : time+(fuel+1+rowsFuel N M)=nextAt := by
      dsimp only [nextAt,swappedAt,middle]
      omega
    exact ⟨fuel+1+rowsFuel N M,by rw [clocked]; exact ⟨nextReady,drop,pay⟩⟩

private def InverseAnswer (f h : F[X]) (out : Output F) : Prop :=
  (¬IsCoprime h f ∧ out.naturals=[0] ∧ out.fields=[]) ∨
    (IsCoprime h f ∧ out.naturals=[1] ∧ (polynomialOfList out.fields).degree < f.degree ∧
      f ∣ h*polynomialOfList out.fields-1)

set_option maxHeartbeats 1000000 in
-- The terminal width test, scale loop and readout run from one tape.
private theorem inverse_ready_finish (input : Input F) (f h : F[X]) (hf : f ≠ 0)
    (time : ℕ) (z : Rows F) (ready : InverseReady f h (run modularInverseProgram input time) z)
    (finished : z.second.remainder=0) :
    ∃ fuel, (run modularInverseProgram input (time+fuel)).status=.done ∧
      InverseAnswer f h (readOutput (run modularInverseProgram input (time+fuel))) ∧
      (run modularInverseProgram input (time+fuel)).fieldOps ≤
        (run modularInverseProgram input time).fieldOps+width f ∧
      (run modularInverseProgram input (time+fuel)).fieldSpace ≤ 2*width f+2+2*(width f+1) := by
  let N := width f
  let M := N+1
  let base := 2*N+2
  let before := run modularInverseProgram input time
  let setupAt := time+2
  let setup := run modularInverseProgram input setupAt
  let g := z.first.remainder
  let u := z.first.leftCoeff
  let p := z.first.rightCoeff
  have nEq : N=f.natDegree+1 := width_eq hf
  have pos : 0 < N := width_pos.mpr hf
  have p78 : before.pc=78 := by
    have head : before.pc=(if width z.second.remainder=0 then 78 else 6) := ready.pc
    have stop : width z.second.remainder=0 := by rw [finished,width_zero]
    exact head.trans (if_pos stop)
  obtain ⟨pc,live,r30,r31,r0,fields,charge,space⟩ :=
    inverse_program_finish_registers input time N p78 ready.banks.running ready.banks.zero
      ready.banks.divisorBase ready.banks.leftBase
  have a30 : setup.naturals 30=f.natDegree+1 := r30.trans nEq
  have a0 : setup.naturals 0=width g := r0.trans ready.banks.active
  have common (a : F[X]) : a∣g ↔ a∣f ∧ a∣h := by
    have spec := ready.law.common a
    simpa only [finished,dvd_zero,and_true] using spec.symm
  have fits (accepted : width g=1) : width p ≤ f.natDegree := by
    have w : width p≤N-1 := ready.reduced.2 finished accepted
    rw [nEq,Nat.add_sub_cancel] at w
    exact w
  have fixedFields : setup.fields=before.fields := fields
  have data (accept : width g=1) : setup.fields 0=g.coeff 0 := by
    rw [fixedFields]
    exact ready.banks.left 0 pos
  have right (accept : width g=1) (i : ℕ) (hi : i < f.natDegree) :
      setup.fields (base+i)=p.coeff i := by
    rw [fixedFields]
    exact ready.banks.pBank i (by omega)
  obtain ⟨fuel,done,out,cost,cap⟩ := inverseTail_from_run modularInverseProgram input setupAt 80 base
    f h g u p inverseProgram_fetch.2.2.2.2.2 hf common ready.law.first fits pc live a0 a30 r31
    (by omega) data right
  have room : (run modularInverseProgram input (setupAt+fuel)).fieldSpace ≤ 2*N+2+2*M := by
    apply cap.trans
    have s : setup.fieldSpace=before.fieldSpace := space
    rw [s]
    exact max_le ready.banks.maxSpace (by dsimp only [base,M];omega)
  have clock : time+(2+fuel)=setupAt+fuel := by dsimp only [setupAt];omega
  have pay : (run modularInverseProgram input (setupAt+fuel)).fieldOps ≤ before.fieldOps+N := by
    have eq : setup.fieldOps=before.fieldOps := charge
    have b : (run modularInverseProgram input (setupAt+fuel)).fieldOps≤setup.fieldOps+(f.natDegree+1) := cost
    rwa [eq,←nEq] at b
  exact ⟨2+fuel,by rw [clock]; exact ⟨done,out,pay,room⟩⟩

end

/-- The programmed modular inverse enters the actual Euclidean loop and
returns a reduced inverse or the certified nonunit flag within the stated bounds. -/
theorem modularInverseProgram_computes {F : Type*} [Field F]
    (f h : F[X]) (hf : f ≠ 0) (lt : h.degree < f.degree) :
    ∃ out : Output F,
      ((¬IsCoprime h f ∧ out.naturals=[0] ∧ out.fields=[]) ∨
        (IsCoprime h f ∧ out.naturals=[1] ∧ (polynomialOfList out.fields).degree < f.degree ∧
          f ∣ h*polynomialOfList out.fields-1)) ∧
      ComputesWithWorkspace modularInverseProgram (polynomialInput [] [f,h]) out
        (32*(f.natDegree+1)^2) (32*(f.natDegree+1)) := by
  classical
  let input := polynomialInput [] [f,h]
  have pos : 0 < width f := width_pos.mpr hf
  obtain ⟨clock,ready,charge,ranked⟩ := inverse_ready_initial f h hf lt
  have final := inverse_ranked_execution modularInverseProgram input (width f) pos
    (InverseReady f h) (InverseAnswer f h) clock (startRows f h) ready ranked charge
    (inverse_ready_next input f h hf) (inverse_ready_finish input f h hf)
  simpa only [input,InverseAnswer,width_eq hf] using final

end ANTLocal.Ch17.DenseBezout
end

@[expose] public section
namespace ANTLocal.Ch17
open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM

/-- A fixed polynomial modular-inverse machine, with a quadratic field cost
and linear workspace in the input modulus width. -/
theorem modular_inverse_algorithm {F : Type*} [Field F] :
    ∃ (code : Program) (C : ℕ), 0 < C ∧
      ∀ f h : F[X], f ≠ 0 → h.degree < f.degree →
        ∃ out : Output F,
          ((¬ IsCoprime h f ∧ out.naturals = [0] ∧ out.fields = []) ∨
            (IsCoprime h f ∧ out.naturals = [1] ∧
              (polynomialOfList out.fields).degree < f.degree ∧
              f ∣ h * polynomialOfList out.fields - 1)) ∧
          ComputesWithWorkspace code (polynomialInput [] [f,h]) out
            (C*(f.natDegree+1)^2) (C*(f.natDegree+1)) := by
  refine ⟨InverseMachine.modularInverseProgram, 32, by decide, ?_⟩
  exact DenseBezout.modularInverseProgram_computes

end ANTLocal.Ch17
end

#print axioms ANTLocal.Ch17.LongRemainder.denseGcdUnitProgram_packed_rectangular_from_state
#print axioms ANTLocal.Ch17.LongRemainder.denseGcdUnitProgram_packed_from_state
