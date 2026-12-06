/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLTrialReady
import Mathlib.Tactic

/-! Physical interfaces recovered after a cold trial restart. -/
@[expose] public section
namespace ANTLocal.Ch15.SEDLRowPack
open ANTLocal.IntRAM AKS.IntProgram AKS.IntProgram.Cyclic
open ANTLocal.Ch15.SEDLTrialMachine
open ANTLocal.Ch15.SEDLElim (TableLayout)
open CRT.BitRAM (NaturalWord)

def powerRegisters (w : ℕ) : List (ℕ × ℤ) :=
  [(227,work w),(228,acc w),(229,fixed w),(230,square w),(223,260),(231,w),(232,2*w),
   (240,0),(241,1),(242,260)]

theorem live_power {m z : Memory} {H p w : ℕ} (live : Live m z H w) (modulus : NaturalWord z 260 w p)
    (cfg : ∀ s∈powerRegisters w, m (H+260+s.1)=s.2) : PowerPorts z p w := by
  have rd (i : ℕ) (v : ℤ) (lo : 205 ≤ i) (hi : i<254) (s : (i,v)∈powerRegisters w) : z i=v :=
    (live.1 _ lo hi).trans (cfg _ s)
  constructor
  all_goals first | exact modulus | apply rd _ _ (by decide) (by decide); simp [powerRegisters]

theorem live_buffers {m z : Memory} {H w : ℕ} (live : Live m z H w)
    (cfg : ProductBuffers (image m H) w) : ProductBuffers z w := by
  refine ⟨fun i hi=>?_⟩
  have eq := cfg.addr i hi
  simp only [image,if_pos (by omega : 235+i<259)] at eq
  exact (live.1 _ (by omega) (by omega)).trans eq

theorem live_factor_base {m z : Memory} {H w B T r y : ℕ} {ps : List ℕ} (live : Live m z H w)
    (cfg : FactorBase (image m H) w B T r y ps) : FactorBase z w B T r y ps := by
  have rd (j : ℕ) (lo : 205≤j) (hi : j<254) : z j=image m H j := by
    simpa [image,show j<259 by omega] using live.1 j lo hi
  exact { cfg with
    tablePtr := (rd _ (by decide) (by decide)).trans cfg.tablePtr
    endPtr := (rd _ (by decide) (by decide)).trans cfg.endPtr
    rowPtr := (rd _ (by decide) (by decide)).trans cfg.rowPtr
    primes := fun j hj=>(live.2 _ (by have := cfg.tableHigh; omega)).trans
      (by simpa [image,show ¬T+j<259 by have := cfg.tableHigh; dsimp [stop] at this; omega] using cfg.primes j hj) }

theorem Archived.keep {m z : Memory} {B H k w q r d f tab base a b l h u v : ℕ}
    (s : Archived m B H k w q r d f base a b l h u v) (E : External w H k r tab base a b l h)
    (fr : ∀j,stop w≤j → z j=m j) : Archived z B H k w q r d f base a b l h u v := by
  have high := E.desc
  have fp (j : ℕ) : z (H+j)=m (H+j) := fr _ (by omega)
  have r (j : ℕ) (hj : j<259) : fromHeap z H j=fromHeap m H j := by simp [fromHeap,hj,fp]
  have wh (x j : ℕ) (hx : stop w≤x) : fromHeap z H (x+j)=fromHeap m H (x+j) := by
    simp [fromHeap,show ¬x+j<259 by dsimp [stop] at hx; omega,fr _ (show stop w≤x+j by omega)]
  exact ⟨(fp _).trans s.count,(fp _).trans s.rawPtr,(fp _).trans s.rowPtr,
    (fp _).trans s.stride,(fp _).trans s.qPtr,(fp _).trans s.width,s.qWord.transport (fun j _=>fr _ (by have := E.modulus.1; omega)),
    (fp _).trans s.flagPtr,s.one.keep (r _ (by decide)) (r _ (by decide)) (fun j _=>wh _ j E.first.1),
    s.two.keep (r _ (by decide)) (r _ (by decide)) (fun j _=>wh _ j E.second.1)⟩

theorem Prefix.relabel {m : Memory} {w n cols tab flags count q : ℕ} {A A' : Fin n → ℕ → ZMod q}
    (st : Prefix m w n cols tab flags count A) (same : ∀i : Fin n, i.val<count → ∀j<cols,A' i j=A i j) :
    Prefix m w n cols tab flags count A' :=
  ⟨fun i hi j hj=>by rw [same i hi j hj]; exact st.row i hi j hj,st.flag⟩

theorem table_prefix_relabel {m : Memory} {w p q y tab flags count : ℕ} [Fact q.Prime]
    {γ α : (ZMod p)ˣ} {t t' : SEDLUnits.Rows y → ANTLocal.SmoothRelations.Trial p q}
    (st : Prefix m w ((ANTLocal.SmoothRelations.primeBase y).card+1) ((ANTLocal.SmoothRelations.primeBase y).card+2)
      tab flags count (tableValue y γ α t)) (same : ∀ i : SEDLUnits.Rows y,i.val<count → t' i=t i) :
    Prefix m w ((ANTLocal.SmoothRelations.primeBase y).card+1) ((ANTLocal.SmoothRelations.primeBase y).card+2)
      tab flags count (tableValue y γ α t') := by
  apply st.relabel
  intro i hi j _
  simp only [tableValue,SEDLElim.initial_payload,SEDLUnits.exponentMatrix,same i hi]

end ANTLocal.Ch15.SEDLRowPack
