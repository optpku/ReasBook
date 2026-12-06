/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLDenominatorGate
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLTrialPower
import Mathlib.Tactic

/-! Stage the two matrix words and prepare the scalar ports for Fermat inversion. -/
@[expose] public section
namespace ANTLocal.Ch15.SEDLQuotient
open ANTLocal.IntRAM AKS.IntProgram
open ANT.Ch4.AdaptiveDivision.StoreSafety
open CRT.BitRAM hiding bank
open ANT.Ch4.InverseMachine (boundedPath_final)
open ANTLocal.Ch15.SEDLElim hiding step
open ANTLocal.Ch15.SEDLElim.Control

def scalarSetup : List Cmd :=
  [cp 193 216,cp 192 217,cp 195 218,cp 183 219,cp 184 220,cp 185 231,cp 186 232,
   Control.plus 220 232 225,Control.plus 225 232 221,Control.put 223 260,
   Control.plus 219 232 227,Control.plus 227 232 227,Control.plus 227 232 228,
   Control.plus 228 232 229,Control.plus 229 232 230,
   Control.plus 230 232 222,Control.plus 222 232 222]

def scalars (w v : ℕ) : List (ℕ × ℕ) :=
  [(211,v),(216,bank w 10),(217,bank w 12),(218,bank w 14),(219,bank w 16),(220,bank w 4),
   (221,bank w 8),(222,bank w 30),(223,260),(225,bank w 6),(227,bank w 20),
   (228,bank w 22),(229,bank w 24),(230,bank w 26),(231,w),(232,2*w),(240,0),(241,1),(242,260)]

def ScalarPorts (m : Memory) (w v : ℕ) := ∀ t ∈ scalars w v, m t.1=(t.2:ℤ)

theorem ScalarPorts.frame {m z : Memory} {w v : ℕ} (p : ScalarPorts m w v)
    (keep : ∀ j, 205≤j → j<259 → z j=m j) : ScalarPorts z w v := by
  intro t ht
  apply Eq.trans _ (p t ht)
  have range : 205≤t.1 ∧ t.1<259 := by
    simp only [scalars,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp <;> decide
  exact keep _ range.1 range.2

structure Sources {q : ℕ} [Fact q.Prime] (m : Memory) (w v : ℕ) (U V : ZMod q) : Prop where
  ptr : ScalarPorts m w v
  hp : BinaryHeap (stopAt w) m
  modQ : NaturalWord m (bank w 4) w q
  minusOne : NaturalWord m (bank w 10) w (q-1)
  numerator : NaturalWord m (bank w 12) (2*w) (-U).val
  denom : NaturalWord m v (2*w) V.val

def start (pc : ℕ) : Program := negCall pc ++ tape scalarSetup

set_option maxHeartbeats 900000 in
theorem start_run {P : Program} {pc q w n d tab flags B : ℕ} [Fact q.Prime]
    (s : Rows (ZMod q) n d) (u v : Fin n → ZMod q) (i : Fin n) (m : Memory)
    (loc : Placed P pc (start pc)) (L : TableLayout w n (d+2) tab flags B)
    (fit : 2*q≤2^w) (st : MatrixState m w tab flags d s u v) (up : m 215=(entry tab w (d+2) i d:ℤ))
    (vp : m 211=(entry tab w (d+2) i (d+1):ℤ)) (safe : StoreBound B m) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+167,z⟩ (negTicks w+17) B ∧
      Sources z w (entry tab w (d+2) i (d+1)) (column s u i) (column s v i) := by
  let vAddr := entry tab w (d+2) i (d+1)
  have site := placed_append (xs:=negCall pc) loc
  have room := L.endFlags
  have capU := entry_room L i.isLt (show d<d+2 by omega)
  have capV := entry_room L i.isLt (show d+1<d+2 by omega)
  have cap : stopAt w≤B := (entry_high L i d).trans (by omega)
  have left : NaturalWord m (entry tab w (d+2) i d) (2*w) (column s u i).val := by
    simpa [payload] using st.table.row i d (by omega)
  have right : NaturalWord m vAddr (2*w) (column s v i).val := by
    simpa [vAddr,payload] using st.table.row i (d+1) (by omega)
  obtain ⟨a,neg,word,heap,fr⟩ := row_negative (column s u i) site.1 L.width (entry_high L i d) (by omega)
    st.ports.negIn up st.ports.negOut st.ports.outBackup st.ports.out st.ports.tmp st.ports.modulus
    st.ports.width st.ports.stride st.ports.z st.ports.one st.ports.seed left st.constants.negOne
    st.constants.modulus fit st.constants.heap safe
  have low (j : ℕ) (hj : 181<j) (lt : j<259) : a j=m j :=
    fr j hj (.inl (by unfold bank; omega)) (.inl (by unfold bank; omega))
  have aPorts : ProgramPorts a w n (d+2) tab flags := ports_transport st.ports (fun j h lt => low j h.1.1 lt)
  have vPtr : a 211=(vAddr:ℤ) := (low _ (by decide) (by decide)).trans vp
  have keepW {b k x : ℕ} (big : 259≤b) (old : NaturalWord m b k x) (ok : b+k≤bank w 12 ∨ stopAt w≤b) :
      NaturalWord a b k x := old.transport (fun j hj => fr _ (by omega)
        (by rcases ok with h|h <;> unfold bank stopAt Outside at * <;> omega)
        (by rcases ok with h|h <;> unfold bank stopAt Outside at * <;> omega))
  have mx := keepW (by unfold bank; omega) st.constants.modulus (.inl (by unfold bank; omega))
  have ne := keepW (by unfold bank; omega) st.constants.negOne (.inl (by unfold bank; omega))
  have val := keepW (by have := entry_high L i (d+1); unfold stopAt at this; dsimp [vAddr]; omega)
    right (.inr (entry_high L i (d+1)))
  have qm : (-1 : ZMod q).val=q-1 := by
    cases q with
    | zero => exact False.elim ((Fact.out : Nat.Prime 0).ne_zero rfl)
    | succ k => exact ZMod.val_neg_one k
  rw [qm] at ne
  let z := eval scalarSetup a
  have capW := cap
  unfold stopAt at capW
  have enough : Fits B scalarSetup a := by
    simp [scalarSetup,Fits,Cmd.apply,Cmd.value,cp,Control.plus,Control.put,Arg.read,Op.apply,bank,
      aPorts.negIn,aPorts.negOut,aPorts.outBackup,aPorts.tmp,aPorts.modulus,aPorts.width,aPorts.stride]
    exact_mod_cast (show 260+10*w≤B ∧ 260+12*w≤B ∧ 260+14*w≤B ∧ 260+16*w≤B ∧
      260+4*w≤B ∧ w≤B ∧ 2*w≤B ∧ 260+4*w+2*w≤B ∧ 260+4*w+2*w+2*w≤B ∧ 260≤B ∧
      260+16*w+2*w≤B ∧ 260+16*w+2*w+2*w≤B ∧ 260+16*w+2*w+2*w+2*w≤B ∧
      260+16*w+2*w+2*w+2*w+2*w≤B ∧ 260+16*w+2*w+2*w+2*w+2*w+2*w≤B ∧
      260+16*w+2*w+2*w+2*w+2*w+2*w+2*w≤B ∧ 260+16*w+2*w+2*w+2*w+2*w+2*w+2*w+2*w≤B by omega)
  have z0 : a 240=0 := aPorts.z
  have z1 : a 241=1 := aPorts.one
  have z260 : a 242=260 := aPorts.seed
  have ports : ScalarPorts z w vAddr := by
    intro t ht
    simp only [scalars,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [z,scalarSetup,eval,Cmd.apply,Cmd.value,cp,Control.plus,Control.put,Arg.read,Op.apply,
        bank,aPorts.negIn,aPorts.negOut,aPorts.outBackup,aPorts.tmp,aPorts.modulus,aPorts.width,aPorts.stride,
        vPtr,z0,z1,z260] <;> omega
  have high (j : ℕ) (hj : 259≤j) : z j=a j := by
    apply Control.frame
    intro cmd hc
    simp only [scalarSetup,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [cp,Control.plus,Control.put] <;> omega
  have past {b k x : ℕ} (big : 259≤b) (old : NaturalWord a b k x) : NaturalWord z b k x :=
    old.transport (fun j _ => high _ (by omega))
  have pos := site.2
  have negLength : (negCall pc).length=150 := by
    have mul : (mulTape (pc+3)).length=146 := by
      simp only [mulTape,List.length_append,ANTLocal.RandomIntRAM.deterministicCode,List.length_map]
      rfl
    rw [negCall,List.length_append,List.length_append,mul]
    rfl
  rw [negLength] at pos
  have setup := execute P (pc+150) B a scalarSetup pos enough (boundedPath_final neg)
  refine ⟨z,boundedPath_trans neg setup,ports,fun j hj h => (high _ hj) ▸ heap j hj h,?_,?_,?_,?_⟩
  · exact past (by unfold bank; omega) mx
  · exact past (by unfold bank; omega) ne
  · exact past (by unfold bank; omega) word
  · exact past ((show 259≤stopAt w by unfold stopAt; omega).trans (entry_high L i (d+1))) val

end ANTLocal.Ch15.SEDLQuotient
