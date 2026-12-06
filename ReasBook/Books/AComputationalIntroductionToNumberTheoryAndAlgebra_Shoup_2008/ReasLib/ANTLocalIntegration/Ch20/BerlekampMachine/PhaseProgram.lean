/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.PhasePack
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.Handoff
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Berlekamp.Machine ANTLocal.Ch20.Berlekamp.B2Machine

def bankEntry : ℕ := b2Tape.length
def widthEntry : ℕ := bankEntry+4*B1Machine.b1Code.length
def combinedTape : Program := archiveInput ++ ([det (.jump bankEntry)] ++
  (b2Tape.drop 19 ++ (bankCode bankEntry widthEntry B1Machine.b1Code ++
    (widthCode widthEntry ++ packCode (widthEntry+18)))))

structure PhaseSites (P : Program) : Prop where
  archive : Placed P 0 archiveInput
  jump : P[18]?=some (det (.jump bankEntry))
  bank : Placed P bankEntry (bankCode bankEntry widthEntry B1Machine.b1Code)
  widths : Placed P widthEntry (widthCode widthEntry)
  pack : Placed P (widthEntry+18) (packCode (widthEntry+18))
  agree : ∀ i, 19 ≤ i → i < b2Tape.length → P[i]?=b2Tape[i]?

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem combined_sites : PhaseSites combinedTape := by
  have enough : 19 ≤ b2Tape.length := by decide
  have full : Placed combinedTape 0 combinedTape := fun i _ => by simp
  change Placed combinedTape 0 (archiveInput ++ _) at full
  obtain ⟨archive,q⟩ := placed_append full
  obtain ⟨launch,q⟩ := placed_append q
  obtain ⟨remain,q⟩ := placed_append q
  have alen : archiveInput.length=18 := rfl
  have wlen : (widthCode widthEntry).length=18 := rfl
  change Placed combinedTape (0+archiveInput.length+1+(b2Tape.drop 19).length) _ at q
  rw [alen,Nat.zero_add,List.length_drop,show 18+1=19 by decide,Nat.add_sub_of_le enough] at q
  obtain ⟨bank,q⟩ := placed_append q
  change Placed combinedTape (bankEntry+(bankCode bankEntry widthEntry B1Machine.b1Code).length) _ at q
  rw [bankCode_length] at q
  obtain ⟨widths,pack⟩ := placed_append q
  refine ⟨archive,launch 0 (by decide),bank,widths,by rw [wlen] at pack;exact pack,?_⟩
  intro i hi small
  have read := remain (i-19) (by rw [List.length_drop];omega)
  change combinedTape[19+(i-19)]? = (b2Tape.drop 19)[i-19]? at read
  simpa only [List.getElem?_drop,Nat.add_sub_of_le hi] using read

private theorem inherit_site {P : Program} {e : ℕ} {xs : Program} (site : PhaseSites P)
    (existing : Placed b2Tape e xs) (lower : 19 ≤ e) (upper : e+xs.length ≤ b2Tape.length) :
    Placed P e xs := by
  intro j hj
  rw [site.agree _ (by omega) (by omega),existing j hj]

private structure FinishSites (P : Program) : Prop where
  slot : Placed P 85 (controlCode slotZeroPorts)
  move : Placed P 91 (deterministic (moveCode 91))
  gap : Placed P 97 (controlCode gapPorts)
  clear : Placed P 101 (zeroCode 101)
  boot : Placed P bootAt (bootControlCode bootAt)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem finish_sites {P : Program} (site : PhaseSites P) : FinishSites P := by
  have ready := b2Tape_sites.input
  unfold basisInitCode at ready
  obtain ⟨_,ready⟩ := placed_append ready
  obtain ⟨_,ready⟩ := placed_append ready
  obtain ⟨_,ready⟩ := placed_append ready
  obtain ⟨_,ready⟩ := placed_append ready
  obtain ⟨slot,ready⟩ := placed_append ready
  obtain ⟨move,ready⟩ := placed_append ready
  obtain ⟨gap,clear⟩ := placed_append ready
  exact ⟨inherit_site site (show Placed b2Tape 85 _ from slot) (by decide) (by decide),
    inherit_site site (show Placed b2Tape 91 _ from move) (by decide) (by decide),
    inherit_site site (show Placed b2Tape 97 _ from gap) (by decide) (by decide),
    inherit_site site (show Placed b2Tape 101 _ from clear) (by decide) (by decide),
    inherit_site site b2Tape_sites.boot (by decide) (by decide)⟩

/-- The public square-free input reaches B2's certified head through actual B1,
basis capture, and coefficient packing on this one fixed machine. -/
theorem combined_start {F : Type*} [Field F] [Fintype F] (f : F[X]) (hm : f.Monic)
    (hs : Squarefree f) (hd : 0<f.natDegree) :
    ∃ (r : ℕ) (g : Fin r → F[X]) (fuel : ℕ) (s : State F),
      ValidBasis f g ∧ DetPath combinedTape (FieldRAM.initial (polynomialInput [Fintype.card F] [f])) s fuel ∧
      LiveAt f g s headAt 0 [f] ∧
      s.fieldOps ≤ 32*(f.natDegree^3+f.natDegree^2*Nat.size (Fintype.card F)) ∧
      f.natDegree+1+f.natDegree^2 ≤ s.fieldSpace := by
  classical
  let P := combinedTape
  have sites := combined_sites
  obtain ⟨n,a,r,g,build,hb,as⟩ := b1_phase_run P bankEntry widthEntry sites.archive sites.jump
    sites.bank f hm hs hd
  obtain ⟨t,b,scan,bs,fields,free,room⟩ := width_run f g P widthEntry a as sites.widths
  have count := r_le_degree hm hs hb
  have wr (i : ℕ) (hi : i<r) : rowWidth g i ≤ f.natDegree+1 :=
    (validBasis_row_width hm hd hb i hi).trans (Nat.le_succ _)
  obtain ⟨k,c,pack,atC,liveC,basisC,slotC,spentC,spaceC⟩ :=
    pack_run f g P _ b bs (fun i hi => by rw [fields];exact as.supplied i hi)
      (fun i hi => by rw [fields];exact as.generated i hi) (span_in_work_bound count wr)
      (room.trans_le as.space) sites.pack
  have fs := finish_sites sites
  obtain ⟨m,save,mpc,ml,stored,slot,mc,msp⟩ := slot_zero_run f g P c atC liveC basisC slotC fs.slot fs.move
  obtain ⟨z,clear,zpc,zl,storeZ,slotZ,gap,zc,zsp⟩ := clear_gap_run f g P m mpc ml stored slot fs.gap fs.clear
  have post := scan.trans (pack.trans (save.trans clear))
  have zm := finite_after (build.trans post) (FiniteMemory.initial _)
  have zbound : z.fieldSpace ≤ maxSpace f.natDegree := by
    dsimp only [maxSpace]
    have W : f.natDegree+1 ≤ (f.natDegree+1)^2 := by
      nlinarith only [Nat.zero_le f.natDegree,Nat.zero_le (f.natDegree^2)]
    omega
  obtain ⟨s,boot,sc,done⟩ := boot_control_run P bootAt z f g fs.boot zpc zl storeZ
    (pool_initial_of_slot slotZ) gap zm zbound
  have product := post.trans boot
  refine ⟨r,g,_,s,hb,build.trans product,done,?_,?_⟩
  · rw [sc,zc,mc,spentC,free];exact as.cost
  · exact (show f.natDegree+1+f.natDegree^2=privateBase (f.natDegree+1) by simp [privateBase,Nat.add_comm]) ▸
      as.matrix.trans (det_path_space_mono product)

end ANTLocal.Ch20.Berlekamp.Handoff
end
