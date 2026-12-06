/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.SeedStorage
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.FrobeniusMachine
open ANTLocal.Ch20.Berlekamp ANTLocal.Ch20.Berlekamp.Machine ANTLocal.Ch20.Berlekamp.B2Machine
open ANTLocal.Ch20.FrobeniusMachine.IPTInput

def sampleBanksCode (e : ℕ) : Program :=
  eraseCode e 781 754 ++ (bankCopyCode (e+7) 21 786 ++
    (eraseCode (e+16) 21 755 ++ unitWrites [756,22,18]))

/-- Only the physical sample row and the modulus are assumed on entry. Clear both
work areas before writing the generator, unit, and modular-power accumulator. -/
theorem sampled_banks_run {F : Type*} [Field F] (P : Program) (e src p h k q : ℕ)
    (f a : F[X]) (s : State F) (hd : 1 < f.natDegree)
    (fits : f.natDegree ≤ h*h) (hp : 9*f.natDegree+3 ≤ p)
    (pc : s.pc=e) (live : s.status=.running) (L : SegmentLayout s src p h)
    (T : TrialPorts s f.natDegree k q) (count : s.naturals 754=8*(h*h))
    (fz : ∀ j < f.natDegree+1, s.fields j=f.coeff j)
    (az : ∀ j < f.natDegree, s.fields (f.natDegree+1+j)=a.coeff j)
    (loc : Placed P e (sampleBanksCode e)) :
    ∃ ticks z, DetPath P s z ticks ∧ z.pc=e+26 ∧ z.status=.running ∧
      PowerRegs z f.natDegree q 0 ∧ PowerBanks z f.natDegree f X 1 ∧
      (∀ j < f.natDegree,z.fields (p+5*(h*h)+j)=a.coeff j) ∧
      (∀ i, p ≤ i → i < p+8*(h*h) → (i < p+5*(h*h) ∨ p+5*(h*h)+f.natDegree ≤ i) →
        z.fields i=0) ∧
      (∀ i, 9*f.natDegree+3 ≤ i → i < p → z.fields i=s.fields i) ∧
      (∀ i, 753 < i → z.naturals i=s.naturals i) ∧
      z.naturals 93=6*f.natDegree+1 ∧ z.naturals ctlZero=0 ∧ z.naturals ctlOne=1 ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace ≤ max s.fieldSpace (p+8*(h*h)) := by
  let d := f.natDegree
  let w := h*h
  change 1 < d at hd;change d ≤ w at fits;change 9*d+3 ≤ p at hp
  obtain ⟨hi,rest⟩ := placed_append loc
  obtain ⟨save,rest⟩ := placed_append rest
  obtain ⟨lo,set⟩ := placed_append rest
  obtain ⟨n,u,clearH,pcU,goU,nu,zu,fu,feeU,spaceU⟩ :=
    erase_run P e 781 754 p (8*w) s hi pc live L.work₁ count (by decide) T.zero T.one
  have natU (i) (good : i ≠ zeroPtr ∧ i ≠ zeroLen) := nu i good.1 good.2
  obtain ⟨v,move,pcV,goV,nv,row,fv,feeV,spaceV⟩ :=
    bank_copy P (e+7) 21 786 (d+1) (p+5*w) d u save pcU goU
      ((natU _ (by decide)).trans T.power.base) ((natU _ (by decide)).trans L.one₂) (by decide)
      ((natU _ (by decide)).trans T.power.width) ((natU _ (by decide)).trans T.zero)
      ((natU _ (by decide)).trans T.one) (.inl (by omega))
  have natV (i) (ok : i ≠ zeroPtr ∧ i ≠ zeroLen ∧ PreservedBankReg i) : v.naturals i=s.naturals i :=
    (nv i ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2).trans (nu i ok.1 ok.2.1)
  obtain ⟨m,y,clearL,pcY,goY,ny,zy,fy,feeY,spaceY⟩ :=
    erase_run P (e+16) 21 755 (d+1) (8*d+2) v lo (pcV.trans (by omega)) goV
      ((natV _ (by decide)).trans T.power.base) ((natV _ (by decide)).trans T.lowLength) (by decide)
      ((natV _ (by decide)).trans T.zero) ((natV _ (by decide)).trans T.one)
  have natY (i) (ok : i ≠ zeroPtr ∧ i ≠ zeroLen ∧ PreservedBankReg i) : y.naturals i=s.naturals i :=
    (ny i ok.1 ok.2.1).trans (natV i ok)
  have xPtr : y.naturals 756=d+2 := (natY _ (by decide)).trans T.baseX
  have uPtr : y.naturals 22=2*d+1 := (natY _ (by decide)).trans T.power.one
  have aPtr : y.naturals 18=3*d+1 := (natY _ (by decide)).trans T.power.acc
  obtain ⟨z,write,pcZ,goZ,nz,zvals,feeZ,spaceZ⟩ :=
    unit_writes_run P (e+23) (9*d+3) [756,22,18] y set (pcY.trans (by omega)) goY (by
      intro i mem; simp at mem; rcases mem with rfl|rfl|rfl <;> omega)
  have natZ (i) (ok : i ≠ zeroPtr ∧ i ≠ zeroLen ∧ PreservedBankReg i) : z.naturals i=s.naturals i :=
    (congrFun nz i).trans (natY i ok)
  have values (i) : z.fields i = if i=d+2 ∨ i=2*d+1 ∨ i=3*d+1 then 1 else y.fields i := by
    simpa only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,xPtr,uPtr,aPtr] using zvals i
  have scratch (i) (li : d+1 ≤ i) (hi : i < 9*d+3) :
      z.fields i=if i=d+2 ∨ i=2*d+1 ∨ i=3*d+1 then 1 else 0 := by
    rw [values,zy i li (by omega)]
  have outer (i) (hi : 9*d+3 ≤ i) : z.fields i=v.fields i := by
    rw [values,if_neg (by omega),fy _ (.inr (by omega))]
  refine ⟨_,z,clearH.trans (move.trans (clearL.trans write)),pcZ.trans (by rfl),goZ,?_,?_,?_,?_,?_,?_,
    (natZ _ (by decide)).trans T.row.product,(natZ _ (by decide)).trans T.zero,
    (natZ _ (by decide)).trans T.one,feeZ.trans (feeY.trans (feeV.trans feeU)),?_⟩
  · constructor
    all_goals rw [natZ _ (by decide)]
    all_goals first | exact T.power.exp | exact T.power.mask | exact T.power.width | exact T.power.acc |
      exact T.power.work | exact T.power.scratch | exact T.power.base | exact T.power.one |
      exact T.power.pick | exact T.power.out
  · constructor
    · intro j hj
      change j < d+1 at hj
      exact ((values j).trans (if_neg (by omega))).trans ((fy _ (.inl (by omega))).trans
        ((fv _ (.inl (by omega))).trans ((fu _ (.inl (by omega))).trans (fz j hj))))
    · intro j hj
      change j < d at hj; change z.fields (d+1+j)=(X:F[X]).coeff j
      rw [scratch _ (by omega) (by omega),coeff_X];split_ifs <;> first | rfl | omega
    · intro j hj
      change j < d at hj; change z.fields (2*d+1+j)=(1:F[X]).coeff j
      rw [scratch _ (by omega) (by omega),coeff_one];split_ifs <;> first | rfl | omega
    · intro j hj
      change j < d at hj; change z.fields (3*d+1+j)=(1:F[X]).coeff j
      rw [scratch _ (by omega) (by omega),coeff_one];split_ifs <;> first | rfl | omega
    · intro j hj
      change j < 2*d at hj; change z.fields (5*d+1+j)=0
      rw [scratch _ (by omega) (by omega),if_neg (by omega)]
    · intro j hj
      change j < 2*d at hj; change z.fields (7*d+1+j)=0
      rw [scratch _ (by omega) (by omega),if_neg (by omega)]
  · intro j hj
    change j < d at hj;change z.fields (p+5*w+j)=_
    exact (outer _ (by omega)).trans ((row j hj).trans ((fu _ (.inl (by omega))).trans (az j hj)))
  · intro i li hi free
    change i < p+8*w at hi;change i < p+5*w ∨ p+5*w+d ≤ i at free
    exact (outer i (by omega)).trans ((fv i free).trans (zu i li hi))
  · intro i lo hi
    change 9*d+3 ≤ i at lo
    exact (outer i lo).trans ((fv i (.inl (by omega))).trans (fu i (.inl hi)))
  · intro i hi
    apply natZ; simp only [zeroPtr,zeroLen,PreservedBankReg,moveSrc,moveDst,moveCount];omega
  · dsimp only [d,w] at *;omega

end ANTLocal.Ch20.FastFactor
end
