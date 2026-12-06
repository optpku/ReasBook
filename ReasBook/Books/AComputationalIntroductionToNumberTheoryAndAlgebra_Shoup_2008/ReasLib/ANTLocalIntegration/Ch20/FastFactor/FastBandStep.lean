/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.FastBandEntry
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open EqualDegreeOutput Polynomial ANTLocal.Computation EDFMachine EDFAccounting Berlekamp Berlekamp.Handoff Berlekamp.SfdTransfer
open ANTLocal.Ch19 Proposal Proposal.TrialAccounting Proposal.RejectionLoop
open CantorZassenhaus CantorZassenhaus.Agenda
open scoped ENNReal

def blockPrice (d k q : ℕ) := k.size*d^2*(d.sqrt+1)+d^2*q.size

def fastRemaining (B D q : ℕ) {F : Type*} [Field F] (todo : List (F[X]×ℕ)) :=
  B*(todo.map (fun t => blockPrice t.1.natDegree t.2 q)).sum+Tag.postCharge D

/-- The caller preserves a finite scratch suffix supplied by the preceding band. -/
def BandChild (E : Program) (B : ℕ) (F : Type*) [Field F] [Fintype F] : Prop :=
  ∀ (g : F[X]) (k : ℕ) (ns : List ℕ), Band g k →
    CountedRandomFieldRAM.LasVegasWithin E (callerInput k (Fintype.card F) g ns)
      (factorSpec g k) (B*blockPrice g.natDegree k (Fintype.card F))
      (B*g.natDegree*(g.natDegree.sqrt+1))

theorem one_fast_band {F : Type*} [Field F] [Fintype F] (P E : Program) (C B M wash load call ret : ℕ)
    (bm : B≤M) (cert : BandChild E B F)
    (f g : F[X]) (k : ℕ) (book rest ys : List (F[X]×ℕ)) (h a : ℕ) (s : State F) (draws : ℕ)
    (sfd : squarefreeDecomposition f book) (positive : 0<f.natDegree)
    (fit : 2*(f.natDegree+1+M*f.natDegree*(f.natDegree.sqrt+1))+2≤capacity C f.natDegree)
    (r : Ready C load f book ((g,k)::rest) ys h a s)
    (loader : Placed P load (Load.code load call call))
    (located : Placed P call (randomBank call ret E))
    (reclaim : Placed P wash (clearDdfCode wash M))
    (save : Placed P ret (Save.code ret ++ Advance.code wash))
    (further : ∀ (next : List (F[X]×ℕ)) (h' a' : ℕ) (z : State F) (d : ℕ),
       Ready C (wash+34) f book rest next h' a' z → FromState P (z,d) (FullFactorization f)
         (countedCost (z,d)+(fastRemaining B f.natDegree (Fintype.card F) rest:ℕ)) (capacity C f.natDegree)) :
    FromState P (s,draws) (FullFactorization f)
      (countedCost (s,draws)+(fastRemaining B f.natDegree (Fintype.card F) ((g,k)::rest):ℕ)) (capacity C f.natDegree) := by
  classical
  let w:=f.natDegree+1
  let q:=Fintype.card F
  let N:=f.natDegree+1+M*f.natDegree*(f.natDegree.sqrt+1)
  let cap:=capacity C f.natDegree
  have sr:=radical_spec book sfd positive
  have good : Band g k:=r.math.pending _ (List.mem_cons_self ..)
  have dim:=r.math.degree.1
  change _+(g.natDegree+RadicalProduct.degSum (rest.map Prod.fst))=(squarefreeProduct book).natDegree at dim
  have rd:=(sr.2.2.2.1)
  have gd : g.natDegree≤f.natDegree:=by omega
  have hp:=r.window.hbase; have ap:=r.window.aend
  obtain ⟨width,tag,coeff⟩:=Tables.head r.layers.bands
  obtain ⟨j,t,ns,prefixPath,enc,nkeep,fkeep,wd,spent,tRoom⟩:=Load.run P load call call ret q w h a k s g
    loader r.atPc r.live r.mem r.regs.card r.regs.width r.regs.readH r.regs.readA (by unfold bandsH at hp;omega)
    r.window.oddA width tag (by dsimp [w,operandLimit];omega) coeff r.empty
  let I:=callerInput k q g ns
  let work:=B*g.natDegree*(g.natDegree.sqrt+1)
  have lc:=cert g k ns good
  simp only [ite_self] at enc
  have capT:t.fieldSpace≤cap:=tRoom.trans (max_le r.cap (field_room C f.natDegree a (by unfold bandsA at ap;omega)))
  have virtualRoom : I.fields.length+work≤N := by
    have prod := Nat.mul_le_mul (Nat.mul_le_mul bm gd) (Nat.succ_le_succ (Nat.sqrt_le_sqrt gd))
    simpa [I,callerInput,polynomialCoefficients,work,N] using Nat.add_le_add (Nat.succ_le_succ gd) prod
  have both : max t.fieldSpace (2*(I.fields.length+work))≤cap :=
    max_le capT ((Nat.mul_le_mul_left 2 virtualRoom).trans (by omega))
  have tr:=r.regs.frame nkeep
  have tl:=r.layers.frame r.window nkeep fkeep
  have serial:=serial_random_call E P I (factorSpec g k) (FullFactorization f)
    (B*blockPrice g.natDegree k q) (fastRemaining B f.natDegree q rest) work cap call ret t.fieldSpace lc located
    t draws (finite_after_path prefixPath r.mem) enc both
  have entry:=FromState.before prefixPath (serial (by
    intro n v reachable done_ out u umem _ bank
    have vn : FiniteMemory v.1:= by
      apply FiniteMemory.countedAdvance E n (p:=PMF.pure (FieldRAM.initial I,0)) (z:=v)
      · intro x hx;rw [PMF.mem_support_pure_iff] at hx;subst x;exact FiniteMemory.initial I
      · rw [advance_pure_eq_continuation];exact (show continueCountedKernel E n (FieldRAM.initial I,0)=countedRandomRun E I n from countedPrefix_initial ..) ▸ reachable
    have vr : v.1∈(RandomFieldRAM.run E I n).support:=by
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
    obtain ⟨steps,z,ran,atHead,zlive,regs,layers,win,evenCells,ops,room⟩:=commit_band P ret wash w q h a book rest ys more
      g k u save atR bank.live rg ly r.window (by dsimp [w];omega) (by dsimp [w];omega) fitN fitF n0 n2 tables
      ((natmem _ (by decide) (by decide)).trans wd)
    have bound:u.fieldSpace≤cap:=bank.space.trans (max_le_max_left _ (Nat.mul_le_mul_left 2 limit) |>.trans both)
    have oldZero (i : ℕ) (hi : N ≤ i) : z.fields (2*i)=0 :=
      (evenCells i).trans ((bank.field i).trans (vn.fields i (limit.trans (virtualRoom.trans hi))))
    obtain ⟨c,vv,cleaned,after,run,endZero,ns,fs,endCost,endRoom⟩ :=
      clear_ddf_run P wash M f.natDegree z reclaim atHead zlive regs.width oldZero
    have zr : Ready C (wash+34) f book rest (ys++more) (h+4) (a+2*(g.natDegree+1)) vv :=
      ⟨after,run,finite_after_path (ran.trans cleaned) umem,endRoom.trans (max_le (room.trans (max_le bound (saved_room ..))) fit),
        fun i _ => endZero i,regs.frame ns,layers.frame win ns fs,win,update⟩
    have continuation:=further _ _ _ vv (draws+v.2) zr
    have same:countedCost (vv,draws+v.2)=countedCost (u,draws+v.2):=by
      simp only [countedCost,totalFieldOperations,endCost,ops]
    rw [same] at continuation
    exact FromState.before (ran.trans cleaned) continuation))
  apply FromState.expand entry _ le_rfl
  have equal : countedCost (t,draws)=countedCost (s,draws):=by simp only [countedCost,totalFieldOperations,spent]
  rw [equal,add_assoc]
  apply add_le_add le_rfl
  norm_cast
  simp only [q,fastRemaining,List.map_cons,List.sum_cons,Nat.mul_add]
  omega

end ANTLocal.Ch20.FastFactor
