/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.BandCheckpoint
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.CantorZassenhaus.Agenda
open EqualDegreeOutput Polynomial ANTLocal.Computation EDFMachine EDFAccounting Berlekamp Berlekamp.Handoff Berlekamp.SfdTransfer
open ANTLocal.Ch19 Proposal Proposal.TrialAccounting Proposal.RejectionLoop
open scoped ENNReal

private theorem cost_step {F : Type*} [Field F] (D k q : ℕ) (g : F[X]) (rest : List (F[X]×ℕ))
    (gd : g.natDegree≤D) (fits : k≤g.natDegree) :
    (846*k*g.natDegree^2*Nat.size q:ℝ≥0∞)+(remaining D q rest:ℕ) ≤
      (remaining D q ((g,k)::rest):ℕ) := by
  have bound:=band_charge D g.natDegree k (Nat.size q) (RadicalProduct.degSum (rest.map Prod.fst)) gd fits
  have plain : 846*k*g.natDegree^2*Nat.size q+remaining D q rest ≤ remaining D q ((g,k)::rest) := by
    change _+(846*D^2*RadicalProduct.degSum (rest.map Prod.fst)*Nat.size q+_)≤846*D^2*(g.natDegree+RadicalProduct.degSum (rest.map Prod.fst))*Nat.size q+_
    omega
  exact_mod_cast plain

theorem one_band {F : Type*} [Field F] [Fintype F] (P : Program) (C head load even odd ret : ℕ)
    (f g : F[X]) (k : ℕ) (book rest ys : List (F[X]×ℕ)) (h a : ℕ) (s : State F) (draws : ℕ)
    (sfd : squarefreeDecomposition f book) (positive : 0<f.natDegree)
    (r : Ready C load f book ((g,k)::rest) ys h a s)
    (loader : Placed P load (Load.code load even odd))
    (evenTape : Placed P even (randomBank even ret (CompactFactor.tape false)))
    (oddP : Placed P odd (randomBank odd ret (CompactFactor.tape true)))
    (save : Placed P ret (Save.code ret ++ Advance.code head))
    (further : ∀ (next : List (F[X]×ℕ)) (h' a' : ℕ) (z : State F) (d : ℕ),
       Ready C head f book rest next h' a' z → FromState P (z,d) (FullFactorization f)
         (countedCost (z,d)+(remaining f.natDegree (Fintype.card F) rest:ℕ)) (capacity C f.natDegree)) :
    FromState P (s,draws) (FullFactorization f)
      (countedCost (s,draws)+(remaining f.natDegree (Fintype.card F) ((g,k)::rest):ℕ)) (capacity C f.natDegree) := by
  classical
  let w:=f.natDegree+1
  let q:=Fintype.card F
  let base:=if q%2=0 then even else odd
  let cap:=capacity C f.natDegree
  have sr:=radical_spec book sfd positive
  have good : Band g k:=r.math.pending _ (List.mem_cons_self ..)
  have dim:=r.math.degree.1
  change _+(g.natDegree+RadicalProduct.degSum (rest.map Prod.fst))=(squarefreeProduct book).natDegree at dim
  have rd:=(sr.2.2.2.1)
  have gd : g.natDegree≤f.natDegree:=by omega
  have hp:=r.window.hbase; have ap:=r.window.aend
  obtain ⟨width,tag,coeff⟩:=Tables.head r.layers.bands
  have small:=size_child f.natDegree g.natDegree gd
  obtain ⟨j,t,ns,prefixPath,enc,nkeep,fkeep,wd,spent,tRoom⟩:=Load.run P load even odd ret q w h a k s g
    loader r.atPc r.live r.mem r.regs.card r.regs.width r.regs.readH r.regs.readA (by unfold bandsH at hp;omega)
    r.window.oddA width tag (by dsimp [w];omega) coeff r.empty
  let I:=callerInput k q g ns
  let work:=161*(g.natDegree+1)
  have lc:=tape_for_band g k ns good
  have located : Placed P base (randomBank base ret (bandTape q)) := by
    by_cases ch:q%2=0 <;> simp [base,bandTape,ch,evenTape,oddP]
  have capT:t.fieldSpace≤cap:=tRoom.trans (max_le r.cap (field_room C f.natDegree a (by unfold bandsA at ap;omega)))
  have virtualRoom : I.fields.length+work≤operandLimit w:=by simpa [I,callerInput,polynomialCoefficients,work,w] using small
  have both : max t.fieldSpace (2*(I.fields.length+work))≤cap :=
    max_le capT ((Nat.mul_le_mul_left 2 virtualRoom).trans (room_child _ _))
  have tr:=r.regs.frame nkeep
  have tl:=r.layers.frame r.window nkeep fkeep
  have serial:=serial_random_call (bandTape q) P I (factorSpec g k) (FullFactorization f)
    (846*k*g.natDegree^2*Nat.size q) (remaining f.natDegree q rest) work cap base ret t.fieldSpace lc located
    t draws (finite_after_path prefixPath r.mem) enc both
  have entry:=FromState.before prefixPath (serial (by
    intro n v reachable done_ out u umem _ bank
    have vn : FiniteMemory v.1:= by
      apply FiniteMemory.countedAdvance (bandTape q) n (p:=PMF.pure (FieldRAM.initial I,0)) (z:=v)
      · intro x hx;rw [PMF.mem_support_pure_iff] at hx;subst x;exact FiniteMemory.initial I
      · rw [advance_pure_eq_continuation];exact (show continueCountedKernel (bandTape q) n (FieldRAM.initial I,0)=countedRandomRun (bandTape q) I n from countedPrefix_initial ..) ▸ reachable
    have vr : v.1∈(RandomFieldRAM.run (bandTape q) I n).support:=by
      rw [←erase_counted_run,PMF.support_map];exact ⟨v,reachable,rfl⟩
    have limit:v.1.fieldSpace≤I.fields.length+work:=lc.1.2.2.2 n v.1 vr
    obtain ⟨more,output,accepted,_,prod⟩:=out
    obtain ⟨n0,n2,tables⟩:=Tables.of_output bank output
    have natmem(i)(od:i%2=1)(big:7 ≤ i) : u.naturals i=t.naturals i := by
      have eq:=bank.keptNat (i/2) (by omega)
      simpa only [oddCell,show 2*(i/2)+1=i by omega] using eq
    have ff(i):u.fields (2*i+1)=t.fields (2*i+1):=bank.keptField i
    have pk(i)(d:Durable i) := natmem i d.1 (by unfold Durable at d;omega)
    have rg:=tr.frame pk
    have ly:=tl.frame r.window pk ff
    have update:=r.math.advance accepted prod
    obtain ⟨fitN,fitF,_,_⟩:=update.sizes (w:=w) (by dsimp [w];omega)
    have atR:u.pc=ret:=by rw [bank.pc]; simp [withPriorCharge,done_]
    have count:= (block_dimensions book sfd positive).1
    obtain ⟨steps,z,ran,atHead,zlive,regs,layers,win,evenCells,ops,room⟩:=commit_band P ret head w q h a book rest ys more
      g k u save atR bank.live rg ly r.window (by dsimp [w];omega) (by dsimp [w];omega) fitN fitF n0 n2 tables
      ((natmem _ (by decide) (by decide)).trans wd)
    have bound:u.fieldSpace≤cap:=bank.space.trans (max_le_max_left _ (Nat.mul_le_mul_left 2 limit) |>.trans both)
    have clean(i)(hi:operandLimit w ≤ i) : z.fields (2*i)=0 :=
      (evenCells i).trans ((bank.field i).trans (vn.fields i (limit.trans (virtualRoom.trans hi))))
    have zr : Ready C head f book rest (ys++more) (h+4) (a+2*(g.natDegree+1)) z :=
      ⟨atHead,zlive,finite_after_path ran umem,room.trans (max_le bound (saved_room ..)),clean,regs,layers,win,update⟩
    have continuation:=further _ _ _ z (draws+v.2) zr
    have same:countedCost (z,draws+v.2)=countedCost (u,draws+v.2):=by simp only [countedCost,totalFieldOperations,ops]
    rw [same] at continuation
    exact FromState.before ran continuation))
  apply FromState.expand entry _ le_rfl
  have equal : countedCost (t,draws)=countedCost (s,draws):=by simp only [countedCost,totalFieldOperations,spent]
  rw [equal,add_assoc]
  exact add_le_add le_rfl (cost_step f.natDegree k q g rest gd good.fits)

end ANTLocal.Ch20.CantorZassenhaus.Agenda
