/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.DdfAlgorithm
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.DenseDdfCall
import Mathlib.Tactic

/-! Execute the fast public DDF on the radical in the even bank. The
squarefree table carrying all multiplicities stays in the odd bank. -/
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial ANTLocal.Computation EDFMachine Berlekamp.Handoff CantorZassenhaus

structure RadicalDdfResult {F : Type*} [Field F] [Fintype F] (code : FieldRAM.Program)
    (f : F[X]) (A K reset call back : ℕ) (s z : State F) (book bands : List (F[X]×ℕ)) (fuel : ℕ) : Prop where
  split : squarefreeDecomposition f book
  preserved : OddArchive f book s reset A
  classified : distinctDegreeDecomposition (squarefreeProduct book) bands
  output : factorizationOutput (FieldRAM.readOutput (FieldRAM.run code
    (polynomialInput [Fintype.card F] [squarefreeProduct book]) fuel)) bands
  halt : (FieldRAM.run code (polynomialInput [Fintype.card F] [squarefreeProduct book]) fuel).status=.done
  bank : Banked call back (max s.fieldSpace (4*(f.natDegree+1))) (fun i=>s.naturals (oddCell i))
    (fun i=>s.fields (oddCell i)) (withPriorCharge s.fieldOps (FieldRAM.run code
    (polynomialInput [Fintype.card F] [squarefreeProduct book]) fuel)) z
  cost : let r := (squarefreeProduct book).natDegree
         (FieldRAM.run code (polynomialInput [Fintype.card F] [squarefreeProduct book]) fuel).fieldOps≤
           K*(r^3+r^2*(Fintype.card F).size)
  space : let r := (squarefreeProduct book).natDegree
          (FieldRAM.run code (polynomialInput [Fintype.card F] [squarefreeProduct book]) fuel).fieldSpace≤
            r+1+K*r*(r.sqrt+1)

theorem squarefree_fast_ddf :
    ∃ (sf dd : FieldRAM.Program) (A K : ℕ), 0<A ∧ 0<K ∧
      ∀ {F : Type*} [Field F] [Fintype F] (P : Program) (reset call back : ℕ)
        (_pre : Placed P 0 (oddPrefix sf reset)) (_clear : Placed P reset (Reset.code reset call))
        (_dd : Placed P call (bankCode call back dd)) (f : F[X]), f.Monic → 0<f.natDegree →
        ∃ (i j : ℕ) (s z : State F) (book bands : List (F[X]×ℕ)) (fuel : ℕ),
          DetPath P (FieldRAM.initial (polynomialInput [Fintype.card F] [f])) s i ∧ DetPath P s z j ∧
          RadicalDdfResult dd f A K reset call back s z book bands fuel := by
  obtain ⟨sf,A,hA,square⟩ := odd_prefix_run
  obtain ⟨dd,K,hK,ddf⟩ := fast_ddf_algorithm
  refine ⟨sf,dd,A,K,hA,hK,?_⟩
  intro F _ _ P reset call back pre clear site f hm hp
  obtain ⟨i,s,book,first,dec,arch⟩ := square P reset pre f hm hp
  let R := squarefreeProduct book
  let q := Fintype.card F
  let I := polynomialInput [q] [R]
  have rad := radical_spec book dec hp
  obtain ⟨j,u,entry,prepared⟩ := Reset.prepare P reset call back A f book s clear arch rad.2.2.2.1
  obtain ⟨out,bands,encoded,classified,t,n,w,⟨halt,read,fee,mem⟩,cost,space⟩ := ddf F R rad.1 rad.2.1 rad.2.2.1
  obtain ⟨l,z,path,bank⟩ := charged_bank_run dd P I u site prepared t
    (by rw [halt];decide)
  refine ⟨i,j+l,s,z,book,bands,t,first,entry.trans path,dec,arch,classified,read.symm ▸ encoded,halt,bank,
    fee.trans_le cost,mem.trans_le ?_⟩
  simpa [I,polynomialInput,polynomialCoefficients,R,q] using space

end ANTLocal.Ch20.FastFactor
