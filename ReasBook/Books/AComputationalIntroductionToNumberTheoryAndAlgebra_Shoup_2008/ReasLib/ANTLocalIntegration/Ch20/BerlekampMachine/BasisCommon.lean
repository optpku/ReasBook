/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.B2Support
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.NaturalCode
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Rounds

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.Machine
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine

abbrev degreeWidthReg := 300
abbrev fieldCardReg := 301
abbrev basisCountReg := 302
abbrev widthsBaseReg := 303
abbrev basisDataReg := 304
abbrev inputSpanReg := 305
abbrev sampleBaseReg := 306
abbrev drawBaseReg := 307
abbrev scalarTempReg := 308

abbrev archivedWidthBase (w r : ℕ) := 16384*(w+2*r)+32
abbrev archivedFieldBase (w : ℕ) := 512*w*w
abbrev sampleBase (w : ℕ) := 80*w
abbrev drawBase (w : ℕ) := 82*w
abbrev scalarTemp (w : ℕ) := 83*w

noncomputable def rowWidth {F : Type*} [Field F] {r : ℕ} (g : Fin r → F[X]) (i : ℕ) : ℕ :=
  ((List.ofFn g)[i]?.map (fun p => p.natDegree+1)).getD 0

theorem rowWidth_of_lt {F : Type*} [Field F] {r : ℕ} (g : Fin r → F[X]) (i : ℕ) (hi : i < r) :
    rowWidth g i = (g ⟨i,hi⟩).natDegree+1 := by
  simp [rowWidth, List.getElem?_ofFn, hi]

noncomputable def rowOffset {F : Type*} [Field F] {r : ℕ} (g : Fin r → F[X]) (w i : ℕ) : ℕ :=
  w + ∑ j ∈ Finset.range i, rowWidth g j

theorem rowOffset_succ {F : Type*} [Field F] {r : ℕ} (g : Fin r → F[X]) (w i : ℕ) :
    rowOffset g w (i+1)=rowOffset g w i+rowWidth g i := by
  simp [rowOffset, Finset.sum_range_succ, Nat.add_assoc]

theorem rowOffset_mono {F : Type*} [Field F] {r : ℕ} (g : Fin r → F[X]) (w : ℕ) :
    Monotone (rowOffset g w) :=
  monotone_nat_of_le_succ (fun i => by rw [rowOffset_succ]; omega)

theorem rowOffset_bound {F : Type*} [Field F] {r : ℕ} (g : Fin r → F[X]) (w i : ℕ)
    (h : ∀ j < i, rowWidth g j ≤ w) :
    rowOffset g w i ≤ w+i*w := by
  unfold rowOffset
  apply Nat.add_le_add_left
  exact (Finset.sum_le_sum fun j hj => h j (Finset.mem_range.mp hj)).trans_eq (by simp)

structure BasisStored {F : Type*} [Field F] [Fintype F] {r : ℕ}
    (f : F[X]) (g : Fin r → F[X]) (s : State F) : Prop where
  width : s.naturals degreeWidthReg=f.natDegree+1
  fieldCard : s.naturals fieldCardReg=Fintype.card F
  count : s.naturals basisCountReg=r
  widthBase : s.naturals widthsBaseReg=archivedWidthBase (f.natDegree+1) r
  fieldBase : s.naturals basisDataReg=archivedFieldBase (f.natDegree+1)
  span : s.naturals inputSpanReg=rowOffset g (f.natDegree+1) r
  sample : s.naturals sampleBaseReg=sampleBase (f.natDegree+1)
  draw : s.naturals drawBaseReg=drawBase (f.natDegree+1)
  temp : s.naturals scalarTempReg=scalarTemp (f.natDegree+1)
  zero : s.naturals ctlZero=0
  one : s.naturals ctlOne=1
  rowWidths : ∀ i < r, s.naturals (archivedWidthBase (f.natDegree+1) r+i)=rowWidth g i
  coeffs : ∀ (i : Fin r) j, j < rowWidth g i →
    s.fields (archivedFieldBase (f.natDegree+1)+rowOffset g (f.natDegree+1) i+j)=(g i).coeff j

theorem BasisStored.frame {F : Type*} [Field F] [Fintype F] {r : ℕ}
    {f : F[X]} {g : Fin r → F[X]} {s z : State F}
    (old : BasisStored f g s)
    (nat : ∀ j, j ∈ ([degreeWidthReg,fieldCardReg,basisCountReg,widthsBaseReg,basisDataReg,
      inputSpanReg,sampleBaseReg,drawBaseReg,scalarTempReg,ctlZero,ctlOne] : List ℕ) ∨
      archivedWidthBase (f.natDegree+1) r ≤ j → z.naturals j=s.naturals j)
    (field : ∀ j, archivedFieldBase (f.natDegree+1) ≤ j → z.fields j=s.fields j) :
    BasisStored f g z :=
  ⟨(nat _ (.inl (by decide))).trans old.width,(nat _ (.inl (by decide))).trans old.fieldCard,
    (nat _ (.inl (by decide))).trans old.count,(nat _ (.inl (by decide))).trans old.widthBase,
    (nat _ (.inl (by decide))).trans old.fieldBase,(nat _ (.inl (by decide))).trans old.span,
    (nat _ (.inl (by decide))).trans old.sample,(nat _ (.inl (by decide))).trans old.draw,
    (nat _ (.inl (by decide))).trans old.temp,(nat _ (.inl (by decide))).trans old.zero,
    (nat _ (.inl (by decide))).trans old.one,
    fun i hi => (nat _ (.inr (Nat.le_add_right _ _))).trans (old.rowWidths i hi),
    fun i j hi => (field _ (by omega)).trans (old.coeffs i j hi)⟩

end ANTLocal.Ch20.Berlekamp.Machine
end
