/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.FieldRAMMonicDivision
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch17.Theorem_17_1_1_DivisionSetup
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch17.Theorem_17_1_1_DivisionPack

@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM
open ANTLocal.Ch20.DistinctDegree

namespace ANTLocal.Ch17.UnitDivisionMachine

/-- One fixed tape for leading-coefficient inversion, descending long division,
and canonical quotient and remainder serialization. -/
def divisionCode : Program :=
  setupCode ++ (Quotient.quotientCode 41 59 ++ packCode 59)

private theorem division_setup_fetch :
    ∀ j < 41, divisionCode[j]? = setupCode[j]? := by
  intro j hj
  rw [divisionCode, List.getElem?_append_left]
  exact hj

private theorem division_kernel_fetch :
    ∀ j < 18, divisionCode[41+j]? = (Quotient.quotientCode 41 59)[j]? := by
  intro j hj
  have one : setupCode.length = 41 := rfl
  have two : (Quotient.quotientCode 41 59).length = 18 := rfl
  unfold divisionCode
  rw [List.getElem?_append_right (by rw [one]; omega), one,
    show 41+j-41=j by omega, List.getElem?_append_left (by rw [two]; exact hj)]

private theorem division_pack_fetch :
    ∀ j < (packCode 59).length, divisionCode[59+j]? = (packCode 59)[j]? := by
  intro j _
  have one : setupCode.length = 41 := rfl
  have two : (Quotient.quotientCode 41 59).length = 18 := rfl
  unfold divisionCode
  rw [List.getElem?_append_right (by rw [one]; omega), one,
    List.getElem?_append_right (by rw [two]; omega), two, show 59+j-41-18=j by omega]

variable {R : Type*} [CommRing R] [Nontrivial R]

private theorem quotient_zero_when_no_slots (g h : R[X]) (u : IsUnit h.leadingCoeff)
    (noSlots : max (g.natDegree+1) h.natDegree - h.natDegree = 0) :
    C (↑(u.unit⁻¹) : R) * (g /ₘ normalize h u) = 0 := by
  have lead := normalize_monic h u
  have degreeH := normalize_degree h u
  have nonzeroH : h ≠ 0 := by
    intro hzero
    exact lead.ne_zero (by simp [normalize, hzero])
  have smaller : g.degree < (normalize h u).degree := by
    rw [degreeH, degree_eq_natDegree nonzeroH]
    exact lt_of_le_of_lt degree_le_natDegree (Nat.cast_lt.mpr (by omega))
  rw [(divByMonic_eq_zero_iff lead).2 smaller, mul_zero]

attribute [local irreducible] run divisionCode

set_option maxHeartbeats 1400000 in
/-- The same FieldRAM execution proves the source division equation, strict
remainder degree, canonical output, ring operation bound and linear workspace. -/
theorem division_has_source_workspace (g h : R[X]) (u : IsUnit h.leadingCoeff) :
    ∃ (out : Output R) (q r : R[X]),
      out.naturals = [q.natDegree+1,r.natDegree+1] ∧
      out.fields = polynomialCoefficients q ++ polynomialCoefficients r ∧
      g = h*q+r ∧ r.degree < h.degree ∧
      ComputesWithWorkspace divisionCode (polynomialInput [] [g,h]) out
        (5*(h.natDegree+1)*(q.natDegree+1))
        (5*(g.natDegree+h.natDegree+2)) := by
  let m := g.natDegree+1
  let n := h.natDegree+1
  let e := h.natDegree
  let w := max m e
  let B := m+n
  let U := B+n
  let Z := U+w
  let S := Z+1
  let cap := S+1
  let input := polynomialInput [] [g,h]
  let inv : R := ↑(u.unit⁻¹)
  let h₀ := normalize h u
  let p := g /ₘ h₀
  let q := C inv * p
  let r := g %ₘ h₀
  let t₀ := setupFuel m n
  let t₁ := t₀ + Quotient.quotientFuel e w
  let s := run divisionCode input t₀
  let z := run divisionCode input t₁
  have start := setup_correct g h u divisionCode division_setup_fetch
  have mono : h₀.Monic := normalize_monic h u
  have dh : h₀.natDegree = e := congrArg (WithBot.unbotD 0) (normalize_degree h u)
  have fit : g.degree < (w : WithBot ℕ) :=
    lt_of_le_of_lt degree_le_natDegree (Nat.cast_lt.mpr (by dsimp [w,m]; omega))
  have ew : e≤w := le_max_right _ _
  have regs : Quotient.Registers s e B U w S :=
    ⟨start.reg8,start.reg9,start.reg10,start.reg11,start.reg12⟩
  have bounds : Quotient.Limits e B U w S cap := by
    have hn : n=e+1 := rfl
    dsimp [U,Z,S,cap]
    exact ⟨by omega, by omega, le_rfl, Or.inr (by omega), Or.inr (by omega)⟩
  have hdvr : ∀ i<e, s.fields (B+i) = h₀.coeff i := by
    intro i hi
    exact start.divisor i (by dsimp [e] at hi; omega)
  have mid : Quotient.Outcome s z 59 e B U w S cap g h₀ :=
    Quotient.division_correct g h₀ mono dh fit ew division_kernel_fetch regs bounds
      start.pc start.live start.spaceUpper start.dividend hdvr
  have inverse : z.fields Z = inv :=
    (mid.fields Z (by dsimp [S]; omega) (Or.inr le_rfl)).trans start.inverse
  have r20 : z.naturals 20 = 0 := (mid.naturals 20 (by decide)).trans start.reg20
  have r21 : z.naturals 21 = 1 := (mid.naturals 21 (by decide)).trans start.reg21
  have r32 : z.naturals 32 = e := (mid.naturals 32 (by decide)).trans start.reg32
  have r33 : z.naturals 33 = w := (mid.naturals 33 (by decide)).trans start.reg33
  have r35 : z.naturals 35 = U := (mid.naturals 35 (by decide)).trans start.reg35
  have r36 : z.naturals 36 = Z := (mid.naturals 36 (by decide)).trans start.reg36
  have qw : q.natDegree+1 = max (w-e) 1 := quotient_width g h u
  have qzero : w-e=0 → q=0 := quotient_zero_when_no_slots g h u
  have identity : g=h*q+r ∧ r.degree<h.degree ∧ q.degree=p.degree :=
    normalize_quotient g h u
  have rfit : r.degree < (e : WithBot ℕ) := identity.2.1.trans_le degree_le_natDegree
  have fits : q.natDegree+1+(r.natDegree+1)≤U := by
    have room := remainder_width_bound rfit
    have hn : n=e+1 := rfl
    have hw : w=max m e := rfl
    rw [qw]
    dsimp only [U,B]
    omega
  obtain ⟨fuel, done, read, charges, space⟩ :=
    pack_correct division_pack_fetch t₁ e w U Z cap p r inv ew le_rfl
      (by dsimp [cap,S]; omega) mid.pc mid.live r20 r21 r32 r33 r35 r36
      mid.fieldSpace inverse mid.quotient mid.remainder qw qzero rfit fits
  let out : Output R :=
    ⟨[q.natDegree+1,r.natDegree+1],polynomialCoefficients q ++ polynomialCoefficients r⟩
  let result := run divisionCode input (t₁+fuel)
  refine ⟨out,q,r,rfl,rfl,identity.1,identity.2.1,?_⟩
  refine ⟨t₁+fuel,result.fieldOps,result.fieldSpace,⟨done, read, rfl,rfl⟩,?_,?_⟩
  · change result.fieldOps ≤ 5*n*(q.natDegree+1)
    change result.fieldOps ≤ z.fieldOps+(w-e)+e at charges
    apply charges.trans
    rw [mid.fieldOps]
    have initialOps : s.fieldOps=1+n := start.fieldOps
    rw [initialOps]
    have nc : n=e+1 := rfl
    rw [nc]
    simpa only [Nat.add_assoc] using division_stage_charge e (w-e) (q.natDegree+1)
      (by omega) (quotient_slot_count g h u)
  · have inputLength : input.fields.length = m+n := setup_input_length g h
    change result.fieldSpace ≤ input.fields.length+5*(g.natDegree+h.natDegree+2)
    rw [inputLength, show g.natDegree+h.natDegree+2=m+n by dsimp [m,n]; omega]
    apply space.trans
    have wn : w ≤ m+n := by dsimp [w, n, e]; omega
    dsimp [cap,S,Z,U,B]
    omega

end ANTLocal.Ch17.UnitDivisionMachine
