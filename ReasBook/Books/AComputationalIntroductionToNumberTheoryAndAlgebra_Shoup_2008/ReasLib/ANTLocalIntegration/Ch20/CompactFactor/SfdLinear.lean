/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.SfdPublicEntry
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.CompactFactor
open Polynomial ANTLocal.Computation FieldRAM
open ANTLocal.Ch20.SFD ANTLocal.Ch20.SquarefreeKernels

/-- Actual high-water mark of Shoup's square-free program on a single dense input.
It includes the output and every temporary field cell touched before HALT. -/
theorem sfd_raw_linear {F : Type*} [Field F] [Fintype F]
    (p w : ℕ) (f : F[X]) (hp : p.Prime) (hw : 0<w)
    (hq : Fintype.card F=p^w) (hf : f.Monic) (pos : 0<f.natDegree) :
    ∃ (out : Output F) (blocks : List (F[X] × ℕ)), factorizationOutput out blocks ∧
      squarefreeDecomposition f blocks ∧
      ComputesWithWorkspace (sfdTape sfdBody) (polynomialInput [p,w] [f]) out
        (256*(f.natDegree^2+(f.natDegree*(w-1)*Nat.size p+p-1)/p))
        (13*(f.natDegree+16)+10) := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  letI : CharP F p := charP_of_card_eq_prime_pow hq
  let code := sfdTape sfdBody
  let input := polynomialInput [p,w] [f]
  let start := 12+(4*(w-1)+1)
  let N := f.natDegree
  let potential := sfdPotential N p ((w-1)*Nat.size p)
  have began := sfdTape_initial sfdBody p w f
  obtain ⟨k,atEnd,cost,done,valid⟩ :=
    replaySourceRun code input p w hp hw hq f hf
      (fun machine source ↦ OuterCheckpoint machine 16 N p w source) potential
      start began.1 (fun time t hm degree nonunit ready ↦
        sfdBody_verified.phase F p w hp hw hq f time t hm degree nonunit ready)
  let u := sourceRun p w f
  obtain ⟨s,stopped,readout,finalOps,space⟩ :=
    sfdTape_finish sfdBody input (start+k) p w f u done valid atEnd
  let endTime := start+k+s
  let z := run code input endTime
  refine ⟨readOutput z,u.entries,readout,valid,endTime,z.fieldOps,z.fieldSpace,
    ⟨stopped,rfl,rfl,rfl⟩,?_,?_⟩
  · have bound : (run code input (start+k)).fieldOps ≤ potential N := by
      have fee : (run code input start).fieldOps=0 := began.2
      simpa only [fee,Nat.zero_add] using cost
    dsimp only [z,endTime]
    rw [finalOps]
    exact bound.trans (sfdPotential_initial N p w hp.pos)
  · exact space.trans (Nat.le_add_left _ _)

private theorem characteristic_budget (d p w q : ℕ) (prime : p.Prime) (nonempty : 0<d)
    (card : q=p^w) : d^2+(d*(w-1)*Nat.size p+p-1)/p ≤ 4*(d^2+d*Nat.size q) := by
  have base : 2 ≤ Nat.size p := Nat.size_le_size prime.two_le
  have one : 0 < Nat.size p := by omega
  have logp : 2^(Nat.size p-1) ≤ p := Nat.lt_size.mp (by omega)
  have lift : 2^((Nat.size p-1)*w) ≤ q := by rw [card,pow_mul];gcongr
  have logq := Nat.lt_size.mpr lift
  have twice : Nat.size p ≤ 2*(Nat.size p-1) := by omega
  have h1 := Nat.mul_le_mul_left (w-1) twice
  have h2 := Nat.mul_le_mul_right (2*(Nat.size p-1)) (Nat.sub_le w 1)
  have bound : (w-1)*Nat.size p ≤ 2*Nat.size q := by
    nlinarith only [h1,h2,logq]
  let x := d*(w-1)*Nat.size p
  have div : (x+p-1)/p ≤ x+1 := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul prime.pos).mpr
    nlinarith only [prime.two_le,Nat.mul_le_mul_left x (show 1 ≤ p from prime.pos),Nat.sub_le (x+p) 1]
  have dbound := Nat.mul_le_mul_left d bound
  have dpos : 1 ≤ d^2 := Nat.one_le_pow _ _ nonempty
  dsimp only [x] at div
  nlinarith only [div,dbound,dpos]

/-- Same program with the public cardinality header. The exact field workspace
remains linear independently of the characteristic and extension degree. -/
theorem sfd_public_linear {F : Type*} [Field F] [Fintype F]
    (f : F[X]) (hm : f.Monic) (hd : 0<f.natDegree) :
    ∃ (out : Output F) (blocks : List (F[X] × ℕ)), factorizationOutput out blocks ∧
      squarefreeDecomposition f blocks ∧
      ComputesWithWorkspace (PublicSFD.tape (sfdTape sfdBody)) (polynomialInput [Fintype.card F] [f]) out
        (1024*(f.natDegree^2+f.natDegree*Nat.size (Fintype.card F)))
        (13*(f.natDegree+16)+10) := by
  obtain ⟨p,_,w,prime,card⟩ := FiniteField.card' F
  obtain ⟨out,bs,encode,sfd,time,used,room,ran,fee,space⟩ := sfd_raw_linear p w f prime w.2 card hm hd
  obtain ⟨entry,h⟩ := PublicSFD.enters (sfdTape sfdBody) f _ p w prime w.2 card
  refine ⟨out,bs,encode,sfd,entry+time,used,room,?_,?_,?_⟩
  · unfold Executes at ran ⊢
    rw [h]
    exact ran
  · have bound := Nat.mul_le_mul_left 256 (characteristic_budget f.natDegree p w _ prime hd card)
    exact fee.trans (bound.trans_eq (by ring))
  · exact space

end ANTLocal.Ch20.CompactFactor
end
