/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.TagAll
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.SfdNaturalTransfer
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.Tag
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine SfdTransfer Handoff

def tableAt (w : ℕ) := 8192+64*w
def scratchAt (w : ℕ) := 4*w+4
def heldA (w : ℕ) := 2*archiveField w+1
def heldH (w : ℕ) := 2*archiveNat w+1

def saveBook : List NatCommand := [.constant 29 0,.add 67 19 29,.add 69 23 29,.add 71 0 29,.add 73 2 29]
def setupAddr : List NatCommand := [.constant 75 16,.mul 75 75 67,.constant 81 4099,.add 75 75 81,
  .add 77 67 29,.constant 81 65536,.mul 77 77 81,.constant 81 65539,.add 77 77 81,
  .constant 79 4,.mul 79 79 67,.constant 95 4,.add 79 79 95,
  .constant 83 64,.mul 83 83 67,.constant 81 8192,.add 83 83 81]
def prepTable : List NatCommand := [.constant 25 2,.div 85 71 25,.add 87 83 29,.constant 89 0,.constant 91 0,
  .constant 93 1,.constant 17 4,.add 19 83 29,.add 21 71 29,.constant 23 2,.constant 27 1]
def setupCode (e : ℕ) : Program := controlCode saveBook ++ (controlCode setupAddr ++
      (controlCode prepTable ++ nCopy (e+33)))

structure Source {F : Type*} [Field F] (w : ℕ) (bs : List (F[X]×ℕ)) (xs : List F[X]) (s : State F) : Prop where
  original : s.naturals 19=w
  count : s.naturals 23=bs.length
  nwords : s.naturals 0=2*xs.length
  span : s.naturals 2=(xs.map polynomialCoefficients).flatten.length
  widths : ∀ i (hi : i < xs.length), s.naturals (4+4*i)=xs[i].natDegree+1
  data : ∀ i (hi : i < (xs.map polynomialCoefficients).flatten.length),
      s.fields (2*i)=(xs.map polynomialCoefficients).flatten[i]
  cells : Cells s (heldA w) (heldH w) bs

private def highOrEven (i : ℕ) : Prop := i%2=0 ∨ 115 < i

/-- Save all widths before the first destructive divisibility subcall. The
book supplies the number of words in the canonical output header, so every
factor is processed independent of ordering. -/
theorem setup_run {F : Type*} [Field F] (P : Program) (e w : ℕ) (bs : List (F[X]×ℕ)) (xs : List F[X])
    (s : State F) (loc : Placed P e (setupCode e)) (pc : s.pc=e) (live : s.status=.running)
    (src : Source w bs xs s) (nr : xs.length ≤ w) (nb : bs.length ≤ w) :
    ∃ n z, DetPath P s z n ∧
      GlobalPorts (e+40) w bs.length (heldA w) (heldH w) (scratchAt w) (tableAt w) 0 xs.length z ∧
      Rows z 0 (tableAt w) xs ∧ Cells z (heldA w) (heldH w) bs ∧
      z.naturals 71=2*xs.length ∧ z.naturals 73=(xs.map polynomialCoefficients).flatten.length ∧
      z.naturals 83=tableAt w ∧ z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace := by
  obtain ⟨save,rest⟩ := placed_append loc
  obtain ⟨addr,rest⟩ := placed_append rest
  obtain ⟨args,loopLoc⟩ := placed_append rest
  let a := controlState saveBook s
  let b := controlState setupAddr a
  let c := controlState prepTable b
  have q : DetPath P s a 5 := control_run P e saveBook _ save pc live
  have pa : a.pc=e+5 := by simp [a,saveBook,controlState,NatCommand.apply,pc]
  have r : DetPath P a b 17 := control_run P (e+5) setupAddr _ addr pa live
  have pb : b.pc=e+22 := by simp [b,setupAddr,controlState,NatCommand.apply,pa]
  have t : DetPath P b c 11 := control_run P (e+22) prepTable _ args pb live
  have pcd : c.pc=e+33 := by simp [c,prepTable,controlState,NatCommand.apply,pb]
  have a29 : a.naturals 29=0 := by rfl
  have a67 : a.naturals 67=w := by simp [a,saveBook,controlState,NatCommand.apply,NatCommand.effect,src.original]
  have a69 : a.naturals 69=bs.length := by simp [a,saveBook,controlState,NatCommand.apply,NatCommand.effect,src.count]
  have a71 : a.naturals 71=2*xs.length := by simp [a,saveBook,controlState,NatCommand.apply,NatCommand.effect,src.nwords]
  have a73 : a.naturals 73=(xs.map polynomialCoefficients).flatten.length := by simp [a,saveBook,controlState,NatCommand.apply,NatCommand.effect,src.span]
  have bcore : b.naturals 75=heldH w ∧ b.naturals 77=heldA w ∧ b.naturals 79=scratchAt w ∧ b.naturals 83=tableAt w ∧ b.naturals 95=4 := by
    simp [b,setupAddr,controlState,NatCommand.apply,NatCommand.effect,a67,a29,heldH,heldA,scratchAt,tableAt,
      archiveNat,archiveField] <;> ring_nf <;> simp
  have bfree (i : ℕ) (h1 : i≠75) (h2 : i≠77) (h3 : i≠79) (h4 : i≠81) (h5 : i≠83) (h6 : i≠95) :
      b.naturals i=a.naturals i := by
    simp [b,setupAddr,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne,h1,h2,h3,h4,h5,h6]
  have b29 := (bfree 29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans a29
  have b71 := (bfree 71 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans a71
  obtain ⟨bh,ba,bu,bx,bfour⟩ := bcore
  have scanAt : Walk c (e+33) 4 (tableAt w) (2*xs.length) 2 := by
    refine ⟨pcd,live,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [c,prepTable,controlState,NatCommand.apply,NatCommand.effect,b29,b71,bx,srcR,dstR,cntR,strideR,twoR,oneR,zeroR]
  have old (i) (h : highOrEven i) : c.naturals i=s.naturals i := by
    rcases h with hi|hi <;>
      simp (disch := omega) [c,b,a,prepTable,setupAddr,saveBook,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne]
  have big : 115 < tableAt w := by unfold tableAt;omega
  have apart : 4+4*xs.length ≤ tableAt w := by unfold tableAt;omega
  obtain ⟨z,loop,ed,numbers,frame,fs,ops,sp⟩ := natural_copy P (e+33) 4 (tableAt w) (2*xs.length) 2 c loopLoc scanAt
    (by omega) (by intro j hj;unfold ports srcR dstR cntR tempR;omega) (by intro i l j k;omega)
  have sameLow (i : ℕ) (lo : 32 ≤ i) (hi : i < tableAt w) := frame i
    (by unfold ports srcR dstR cntR tempR;omega) (fun _ _ => by omega)
  have lowreg (i : ℕ) (lo : 32 ≤ i) (hi : i ≤ 100) : z.naturals i=c.naturals i := sameLow i lo (by omega)
  have keepC (i : ℕ) (lo : i=67 ∨ i=69 ∨ i=71 ∨ i=73 ∨ i=75 ∨ i=77 ∨ i=79 ∨ i=83 ∨ i=95) :
      c.naturals i=b.naturals i := by
    rcases lo with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have zz (i) (l : i=67 ∨ i=69 ∨ i=71 ∨ i=73) : z.naturals i=a.naturals i := by
    rcases l with rfl|rfl|rfl|rfl <;> rw [lowreg _ (by decide) (by decide)] <;> rfl
  have glob : GlobalPorts (e+40) w bs.length (heldA w) (heldH w) (scratchAt w) (tableAt w) 0 xs.length z := by
    refine ⟨ed.pc,ed.live,(zz _ (by decide)).trans a67,(zz _ (by decide)).trans a69,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals rw [lowreg _ (by decide) (by decide)]
    all_goals first | exact bh | exact ba | exact bu | exact bfour | rfl |
      simp [c,prepTable,controlState,NatCommand.apply,NatCommand.effect,b29,b71,bx,Nat.mul_div_cancel_left]
  have tags : Rows z 0 (tableAt w) xs := by
    apply rows_of_packed
    · intro i hi
      have rd := numbers (2*i) (by omega)
      rw [show 2*(2*i)=4*i by omega] at rd
      exact rd.trans ((old _ (Or.inl (by omega))).trans (src.widths i hi))
    · intro i hi
      change z.fields (2*(0+i))=_
      rw [Nat.zero_add,fs];exact src.data i hi
  have tc := cells_move_below s z (heldA w) (heldH w) bs src.cells (by unfold heldA;omega)
    (by
      intro i l h
      have h0 : 115 < i := by unfold heldH archiveNat at l;omega
      exact (sameLow i (by omega) (by unfold heldH archiveNat tableAt at *;omega)).trans (old i (Or.inr h0))) (fun i => congrFun fs _)
  exact ⟨_,z,q.trans (r.trans (t.trans loop)),glob,tags,tc,(zz _ (by decide)).trans a71,
    (zz _ (by decide)).trans a73,(lowreg _ (by decide) (by decide)).trans bx,fs,ops,sp⟩
end ANTLocal.Ch20.Berlekamp.Tag
end
