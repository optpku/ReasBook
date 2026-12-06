/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.FullTape
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.DdfPrefixLower
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.CantorZassenhaus
open Polynomial ANTLocal.Computation EDFMachine EDFAccounting Berlekamp Berlekamp.Handoff Berlekamp.SfdTransfer Agenda
open ANTLocal.Ch19 Proposal Proposal.TrialAccounting
open scoped ENNReal

def uniformConstant (C : ℕ):=16*C+1000000

private theorem account (C d r L deg : ℕ) (dp : 0<d) (lp : 0<L) (rd : r≤d) (sd : deg≤d) :
    56*r^3*L + (C*(d^2+d*L)+4*(d+1)^2) +
      (846*d^2*deg*L+Tag.postCharge d) ≤ uniformConstant C*d^3*L := by
  let T:=d^3*L
  have square : d^2≤d^3:=by nlinarith only [Nat.mul_le_mul_left (d^2) dp]
  have one : 1≤d^2:=Nat.one_le_pow 2 d dp
  have lin : d≤d^2:=by nlinarith only [Nat.mul_le_mul_left d dp]
  have a : d^2≤T:=square.trans (Nat.le_mul_of_pos_right _ lp)
  have b : d*L≤T:=Nat.mul_le_mul_right L (lin.trans square)
  have c : (d+1)^2≤4*T:=by nlinarith only [a,lin,one]
  have e : r^3*L≤T:=Nat.mul_le_mul_right L (Nat.pow_le_pow_left rd _)
  have m : d^2*deg*L≤T:=by
    change _ ≤ d^3*L;rw [show d^3=d^2*d by ring];exact Nat.mul_le_mul_right L (Nat.mul_le_mul_left (d^2) sd)
  have post : Tag.postCharge d≤5*T:=by
    unfold Tag.postCharge
    have cubic : d^3≤T:=Nat.le_mul_of_pos_right _ lp
    nlinarith only [square,cubic]
  have cpart := Nat.mul_le_mul_left C (Nat.add_le_add a b)
  have epart := Nat.mul_le_mul_left 56 e
  have mpart := Nat.mul_le_mul_left 846 m
  rw [Nat.mul_assoc (uniformConstant C)]
  change _ ≤ uniformConstant C*T
  unfold uniformConstant
  nlinarith only [c,cpart,epart,mpart,post,Nat.zero_le (C*T),Nat.zero_le T]

private theorem memory_charge (C d : ℕ) : capacity C d≤uniformConstant C*(d+1):=by
  unfold capacity uniformConstant;rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right _ (by omega)

theorem complete_counted_linear :
    ∃ (code : RandomFieldRAM.Program) (C D threshold : ℕ), 0 < C ∧ 0 < D ∧ 2 ≤ threshold ∧
      ∀ (F : Type*) [Field F] [Fintype F], ∀ f : F[X], f.Monic → 0 < f.natDegree →
        CountedRandomFieldRAM.LasVegasWithin code (polynomialInput [Fintype.card F] [f])
          (FullFactorization f) (C*f.natDegree^3*Nat.size (Fintype.card F))
          (C*(f.natDegree+1)) ∧
        (Irreducible f → threshold ≤ f.natDegree →
          ((f.natDegree:ℝ≥0∞)^3*(Nat.size (Fintype.card F):ℝ≥0∞))/(D:ℝ≥0∞) ≤
            RandomFieldRAM.expectedFieldOps code (polynomialInput [Fintype.card F] [f])) := by
  obtain ⟨B,C,_,run⟩:=sfd_ddf_run
  let p:=layout B
  let P:=czTape B
  refine ⟨P,uniformConstant C,1,2,by unfold uniformConstant;omega,by decide,by decide,?_⟩
  intro F _ _ f mon dp
  let d:=f.natDegree
  let q:=Fintype.card F
  let input:=polynomialInput [q] [f]
  obtain ⟨sfd,reset,ddf,bootstrap,sites⟩:=all_sites B
  obtain ⟨i,j,s,t,book,bands,fuel,start,path,result⟩:=run P p.reset p.ddf p.entry sfd reset ddf f mon dp
  have trace:=start.trans path
  obtain ⟨a,z,entry,ready,charge⟩:=ready_after_ddf P C p.reset p.ddf p.entry f s t book bands fuel result dp
    (finite_after_path trace (FiniteMemory.initial input)) bootstrap
  have end_:=all_bands P C p.head p.load p.even p.odd p.ret p.drain p.fin sites f book result.sfd dp bands []
    _ _ z 0 ready
  have full:=FromState.before (trace.trans entry) end_
  have lower (ir : Irreducible f) (large : 2≤d):=prefix_lower result mon ir large start path
  refine ⟨FromState.public_input (Agenda.FromState.expand full ?_ ?_),?_⟩
  · have dsum:=ready.math.degree.1
    have sum : RadicalProduct.degSum (bands.map Prod.fst)=(squarefreeProduct book).natDegree := by
      simpa only [List.map_nil,RadicalProduct.degSum,List.sum_nil,Nat.zero_add] using dsum
    have rd:=(radical_spec book result.sfd dp).2.2.2.1
    let v:=FieldRAM.run DdfMachine.ddfProgram (polynomialInput [q] [squarefreeProduct book]) fuel
    have got : z.fieldOps=v.fieldOps+s.fieldOps:=charge.trans result.bank.cost
    have work : v.fieldOps≤56*(squarefreeProduct book).natDegree^3*Nat.size q:=result.cost
    have sf := result.archive.cost
    have budget := account C d (squarefreeProduct book).natDegree (Nat.size q)
      (RadicalProduct.degSum (bands.map Prod.fst)) dp (Nat.size_pos.mpr Fintype.card_pos) rd (sum.trans_le rd)
    have actual : z.fieldOps+remaining d q bands≤uniformConstant C*d^3*Nat.size q := by
      rw [got]
      exact (Nat.add_le_add_right (Nat.add_le_add work sf) _).trans budget
    change ((z.fieldOps+0:ℕ):ℝ≥0∞)+↑(remaining d q bands)≤(uniformConstant C:ℝ≥0∞)*(d:ℝ≥0∞)^3*↑(Nat.size q)
    exact_mod_cast actual
  · exact (memory_charge C d).trans (Nat.le_add_left _ _)
  · intro ir large
    simpa only [Nat.cast_one,div_one,Nat.cast_mul,Nat.cast_pow] using lower ir large
theorem complete_counted :
    ∃ (code : RandomFieldRAM.Program) (C D threshold : ℕ), 0 < C ∧ 0 < D ∧ 2 ≤ threshold ∧
      ∀ (F : Type*) [Field F] [Fintype F], ∀ f : F[X], f.Monic → 0 < f.natDegree →
        CountedRandomFieldRAM.LasVegasWithin code (polynomialInput [Fintype.card F] [f])
          (FullFactorization f) (C*f.natDegree^3*Nat.size (Fintype.card F))
          (C*(f.natDegree+1)^2) ∧
        (Irreducible f → threshold ≤ f.natDegree →
          ((f.natDegree:ℝ≥0∞)^3*(Nat.size (Fintype.card F):ℝ≥0∞))/(D:ℝ≥0∞) ≤
            RandomFieldRAM.expectedFieldOps code (polynomialInput [Fintype.card F] [f])) := by
  obtain ⟨P,C,D,n,hC,hD,hn,run⟩ := complete_counted_linear
  refine ⟨P,C,D,n,hC,hD,hn,?_⟩
  intro F _ _ f hm hd
  obtain ⟨⟨core,spent⟩,lb⟩:=run F f hm hd
  refine ⟨⟨⟨core.1,core.2.1,core.2.2.1,?_⟩,spent⟩,lb⟩
  intro time z hz
  apply (core.2.2.2 time z hz).trans
  exact Nat.add_le_add_left (Nat.mul_le_mul_left C (by rw [pow_two];exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _))) _

end ANTLocal.Ch20.CantorZassenhaus
