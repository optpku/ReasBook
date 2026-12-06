/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLCollectionState
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLTrialGate
import Mathlib.Tactic

/-! Reinstall the fair-bit start/end controls and the four range tests on
every iteration, with their words sourced from the same persistent image. -/
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEDLRowPack
open ANTLocal.IntRAM AKS.IntProgram ANTLocal.SmoothRelations
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANTLocal.Ch15.SEDLElim
open ANTLocal.Ch15.SEDLTrialMachine (stop)
open SEDLSampler (GatePorts LimitWord)

theorem Collecting.unchanged {p q w y H S len r tab flags count B : ℕ} [Fact q.Prime] {γ α : (ZMod p)ˣ}
    {t : SEDLUnits.Rows y → Trial p q} {template m z : Memory}
    (st : Collecting w y H S len r tab flags count γ α t template m)
    (L : TableLayout w ((primeBase y).card+1) ((primeBase y).card+2) tab flags B) (raw : r≤tab)
    (hH : stop w≤H) (afterS : S+len≤H) (before : H≤r) (anc : z 258=m 258)
    (fr : ∀ j,stop w≤j → (j<S ∨ S+len≤j) → z j=m j) :
    Collecting w y H S len r tab flags count γ α t template z := by
  refine ⟨anc.trans st.anchor,(fr _ (by omega) (.inr (by omega))).trans st.row,
    (fr _ (by omega) (.inr (by omega))).trans st.flag,fun j fixed=>(fr j fixed.1 fixed.2.2.2.2).trans (st.fixed j fixed),?_⟩
  have hi : stop w≤tab := L.low
  have cap : tab≤flags := (Nat.le_add_right tab _).trans L.endRows
  refine ⟨?_,fun i hp=>(fr _ (by omega) (.inr (by omega))).trans (st.rows.flag i hp)⟩
  intro i hp j hj
  apply (st.rows.row i hp j hj).transport
  intro b _
  have gt : tab≤entry tab w ((primeBase y).card+2) i j := by unfold entry colAddr rowBase; omega
  exact fr _ (by omega) (.inr (by omega))

def gateRegs : List ℕ := [0,1,243,244,245,246,247,248,249,250]
def gateImage (m : Memory) (H : ℕ) : Memory := fun j=>if j<259 then m (H+520+j) else m j

structure GateArchive (m : Memory) (B H p q S s v pq pp pz : ℕ) : Prop where
  first : m (H+520)=(S:ℤ)
  last : m (H+521)=((S+(s+(s+v)):ℕ):ℤ)
  ports : GatePorts (gateImage m H) p q S s v B pq pp pz

theorem gate_setup_run {P : Program} {pc p q w y H S s v r tab flags count B pq pp pz : ℕ}
    [Fact q.Prime] {γ α : (ZMod p)ˣ} {t : SEDLUnits.Rows y → Trial p q} {template m : Memory}
    (st : Collecting w y H S (s+(s+v)) r tab flags count γ α t template m)
    (layout : TableLayout w ((primeBase y).card+1) ((primeBase y).card+2) tab flags B)
    (archive : GateArchive template B H p q S s v pq pp pz)
    (hH : stop w≤H) (afterS : S+(s+(s+v))≤H) (before : H+771≤r) (raw : r≤tab)
    (controlRoom : H+770≤B) (qRange : stop w≤pq ∧ pq+s≤S) (pRange : stop w≤pp ∧ pp+v≤S)
    (zRange : stop w≤pz ∧ pz+v≤S) (loc : Placed P pc (reload 520 gateRegs)) (safe : StoreBound B m) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+20,z⟩ 20 B ∧ z 0=(S:ℤ) ∧ z 1=((S+(s+(s+v)):ℕ):ℤ) ∧
      GatePorts z p q S s v B pq pp pz ∧ Collecting w y H S (s+(s+v)) r tab flags count γ α t template z := by
  have small (j : ℕ) (hj : j∈gateRegs) : j≤250 := by simp [gateRegs] at hj; omega
  obtain ⟨z,load,vals,fr⟩ := reload_run gateRegs pc m loc st.anchor (by dsimp [stop] at hH; omega)
    (fun j hj=>by have := small j hj; omega) (fun j hj=>by have := small j hj; omega) safe
  have direct (j : ℕ) (hj : j∈gateRegs) : z j=template (H+520+j) :=
    (vals j hj).trans (st.fixed _ (by unfold FixedAddress; have := small _ hj; omega))
  have reg (j : ℕ) (hj : j∈gateRegs) : z j=gateImage template H j := by
    simpa [gateImage,show j<259 by have := small _ hj; omega] using direct _ hj
  have high (j : ℕ) (lo : stop w≤j) : z j=m j := by
    dsimp [stop] at lo
    exact fr j (by omega) (fun mem=>by have := small _ mem; omega)
  have bound {a k x} (word : LimitWord (gateImage template H) B S (s+(s+v)) a k x)
      (section_ : stop w≤a ∧ a+k≤S) : LimitWord z B S (s+(s+v)) a k x := by
    refine {word with bits := word.bits.transport (fun j hj=>?_)}
    have hi := section_.1
    have top := section_.2
    have fixed : FixedAddress w H S (s+(s+v)) r (a+j) := by unfold FixedAddress; omega
    simpa [gateImage,show ¬a+j<259 by dsimp [stop] at hi; omega] using (high _ (by omega)).trans (st.fixed _ fixed)
  have old := archive.ports
  refine ⟨z,load,(direct 0 (by decide)).trans archive.first,(direct 1 (by decide)).trans archive.last,?_,
    st.unchanged layout raw hH afterS (by omega) (fr _ (by decide) (by decide)) (fun j lo _=>high j lo)⟩
  exact ⟨old.big,old.room,(reg _ (by decide)).trans old.u,(reg _ (by decide)).trans old.exponentV,(reg _ (by decide)).trans old.unit,
    (reg _ (by decide)).trans old.qPtr,(reg _ (by decide)).trans old.pPtr,(reg _ (by decide)).trans old.zeroPtr,
    (reg _ (by decide)).trans old.shortWidth,(reg _ (by decide)).trans old.longWidth,
    bound old.qBound qRange,bound old.pBound pRange,bound old.zero zRange⟩

end ANTLocal.Ch15.SEDLRowPack
