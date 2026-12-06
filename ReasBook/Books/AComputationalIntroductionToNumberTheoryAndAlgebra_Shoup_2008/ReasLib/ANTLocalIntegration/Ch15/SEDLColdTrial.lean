/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLPersistentTrial
import Mathlib.Tactic

/-! One reusable relation-trial segment. Its input contract uses external
words and descriptors only; arbitrary previous work-buffer contents are
restored by the program before evaluation. -/
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEDLRowPack
open ANTLocal.IntRAM AKS.IntProgram ANTLocal.SmoothRelations
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final)
open ANTLocal.Ch15.SEDLElim (TableLayout rowBase)
open ANTLocal.Ch15.SEDLTrialMachine
open CRT.BitRAM (NaturalWord)
open Classical

structure JobData {p : ℕ} (m : Memory) (H w B : ℕ) (job : PowerInput) (al el : ℕ) (x : ZMod p) (e : ℕ) : Prop where
  src : 205≤job.src.val ∧ job.src.val<254
  size : 205≤job.size.val ∧ job.size.val<254
  exp : 205≤job.exp.val ∧ job.exp.val<254
  len : 205≤job.expSize.val ∧ job.expSize.val<254
  words : ∃a b, Sample (image m H) job.src job.size a al (2*w) x.val B ∧
    Sample (image m H) job.exp job.expSize b el (2*w) e B ∧ stop w≤a ∧ stop w≤b
  short : el≤w

theorem JobData.ready {p H w B al el e : ℕ} {job : PowerInput} {x : ZMod p} {m z : Memory}
    (st : JobData m H w B job al el x e) (live : Live m z H w) : job.Ready z w B al el x e := by
  obtain ⟨_,_,a,b,ha,hb⟩ := st.words
  exact live_ready job x live st.src st.size st.exp st.len a b ha hb st.short

structure ColdInput {p q : ℕ} (m : Memory) (H w B pp T r y la lb lc eu ev eqLen : ℕ)
    (ja jb jc : PowerInput) (γ α : (ZMod p)ˣ) (t : Trial p q) : Prop where
  pWord : NaturalWord m pp w p
  pHigh : stop w≤pp
  pRoom : pp+w≤B
  pPtr : m (H+247)=(pp:ℤ)
  setup : ∀ s∈powerRegisters w, m (H+260+s.1)=s.2
  buffers : ProductBuffers (image m H) w
  primes : FactorBase (image m H) w B T r y (orderedPrimes y)
  first : JobData m H w B ja la eu γ.val t.1.val
  second : JobData m H w B jb lb ev α.val t.2.1.val
  third : JobData m H w B jc lc eqLen t.2.2.val q

def coldStage (pc retry more done_ : ℕ) (ja jb jc : PowerInput) : Program :=
  prepareTrial pc ++ stage (pc+124) retry more done_ ja jb jc

set_option maxRecDepth 8192 in
theorem cold_trial_then_row {P : Program} {pc B w p q y pp T r tab flags base a b l h H retry more done_ la lb lc eu ev eqLen : ℕ}
    [Fact p.Prime] [Fact q.Prime] (γ α : (ZMod p)ˣ) (t : SEDLUnits.Rows y → Trial p q) (i : SEDLUnits.Rows y)
    (ja jb jc : PowerInput) (m : Memory) (loc : Placed P pc (coldStage pc retry more done_ ja jb jc))
    (cold : ColdInput m H w B pp T r y la lb lc eu ev eqLen ja jb jc γ α (t i))
    (fit : 2*p≤2^w) (layout : TableLayout w ((primeBase y).card+1) ((primeBase y).card+2) tab flags B)
    (L : RowLayout B (primeBase y).card w r (rowBase tab w ((primeBase y).card+2) i) (flags+i.val) base a b l h)
    (E : External w H (primeBase y).card r tab base a b l h)
    (archive : Archived m B H (primeBase y).card w q r (rowBase tab w ((primeBase y).card+2) i)
      (flags+i.val) base a b l h (t i).1.val (t i).2.1.val)
    (anchor : m 258=(H:ℤ)) (heapRoom : H+513≤B) (outside : H+256≤tab)
    (endFlag : m (H+255)=((flags+((primeBase y).card+1):ℕ):ℤ))
    (pref : Prefix m w ((primeBase y).card+1) ((primeBase y).card+2) tab flags i.val (tableValue y γ α t))
    (safe : StoreBound B m) :
    let k := (primeBase y).card
    let warm := 30144+6006*w
    let cost := trialSteps w k la lb lc eu ev eqLen
    if Smooth y (candidate γ α (t i)).val.val then
      ∃ z, BoundedPath P ⟨pc,m⟩ ⟨if i.val+1=k+1 then done_ else more,z⟩ (warm+(cost+(43+80*(k+1)*(w+1)))) B ∧
        Prefix z w (k+1) (k+2) tab flags (i.val+1) (tableValue y γ α t) ∧ z 258=(H:ℤ) ∧
        z (H+234)=(rowBase tab w (k+2) (i.val+1):ℤ) ∧ z (H+239)=((flags+(i.val+1):ℕ):ℤ) ∧
        ∀ j,stop w≤j → (j<r ∨ r+k≤j) → j≠H+234 → j≠H+239 → j≠flags+i.val →
        (j<rowBase tab w (k+2) i ∨ rowBase tab w (k+2) (i.val+1)≤j) → z j=m j
    else
      ∃ z, BoundedPath P ⟨pc,m⟩ ⟨retry,z⟩ (warm+(cost+1)) B ∧ z 258=(H:ℤ) ∧
        Prefix z w (k+1) (k+2) tab flags i.val (tableValue y γ α t) ∧ TrialFrame m z w r k := by
  dsimp only
  obtain ⟨one,two⟩ := placed_append (xs:=prepareTrial pc) loc
  obtain ⟨u,start,heap,modulus,anchorU,live⟩ := prepare_trial_run m one anchor E.desc heapRoom archive.width
    cold.pPtr cold.pWord cold.pHigh cold.pRoom safe
  have st := archive.keep E live.2
  have prefixU := pref.after_trial layout E.rowRaw (fun j hj _=>live.2 _ hj)
  have endU := (live.2 (H+255) (by have := E.desc; omega)).trans endFlag
  have result := trial_then_row γ α t i ja jb jc u two (live_power live modulus cold.setup) (live_buffers live cold.buffers)
    (live_factor_base live cold.primes) (cold.first.ready live) (cold.second.ready live) (cold.third.ready live) fit
    (by have := E.desc; omega) heap layout L E st anchorU (by omega) outside endU prefixU (boundedPath_final start)
  dsimp only at result
  split <;> rename_i ok
  · rw [if_pos ok] at result
    obtain ⟨z,path,rows,owner,dest,flag,fr⟩ := result
    exact ⟨z,boundedPath_trans start path,rows,owner,dest,flag,fun j hj h1 h2 h3 h4 h5=>(fr j hj h1 h2 h3 h4 h5).trans (live.2 j hj)⟩
  · rw [if_neg ok] at result
    obtain ⟨z,path,owner,rows,fr⟩ := result
    exact ⟨z,boundedPath_trans start path,owner,rows,fun j hj hr=>(fr j hj hr).trans (live.2 j hj)⟩

end ANTLocal.Ch15.SEDLRowPack
