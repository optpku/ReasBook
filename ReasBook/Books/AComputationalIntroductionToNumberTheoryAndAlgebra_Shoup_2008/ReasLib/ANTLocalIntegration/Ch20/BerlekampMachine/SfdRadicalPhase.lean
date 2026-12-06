/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.SfdEncodedBlocks
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.BankRestart
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.SfdArchive
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.Handoff
open ANTLocal.Computation ANTLocal.Ch20.EDFMachine Polynomial
open SfdTransfer

def headersAt (body : FieldRAM.Program) := 19+4*body.length
def productAt (body : FieldRAM.Program) := headersAt body+52
def sfdRadicalPrefix (body : FieldRAM.Program) (resume : ℕ) : Program :=
  archiveInputFor false ++ ([det (.jump 19)] ++ (bankCode 19 (headersAt body) body ++
    (archiveCode (headersAt body) ++ ([det (.jump (productAt body))] ++
      bankCode (productAt body) resume RadicalProduct.productCode))))

structure SavedRadical {F : Type*} [Field F] [Fintype F] (f : F[X]) (bs : List (F[X]×ℕ))
    (z : State F) (resume C : ℕ) : Prop where
  pc : z.pc=resume
  live : z.status=.running
  card : z.naturals 7=Fintype.card F
  original : z.naturals 9=f.natDegree+1
  count : z.naturals 11=bs.length
  span : z.naturals 13=(blockData bs).length
  width : z.naturals 2=(squarefreeProduct bs).natDegree+1
  radical : ∀ i, i<(squarefreeProduct bs).natDegree+1 → z.fields (2*i)=(squarefreeProduct bs).coeff i
  savedHeader : ∀ i,i<2*bs.length → z.naturals (archiveNat (f.natDegree+1)+2*i)=(blockHeaders bs)[i]?.getD 0
  savedField : ∀ i (hi : i<(blockData bs).length),
    z.fields (archiveField (f.natDegree+1)+2*i)=(blockData bs)[i]
  cost : z.fieldOps≤C*(f.natDegree^2+f.natDegree*Nat.size (Fintype.card F))+4*(f.natDegree+1)^2
  space : z.fieldSpace≤(4*C+131100)*(f.natDegree+1)

set_option maxHeartbeats 1500000 in
/-- One physical program runs the SFD from the original input, stores all
multiplicities and block coefficients, and synthesizes the square-free radical
by a full multiplication loop. Both data arrays and both charges are carried
into the caller's continuation, for arbitrary multiplicities and block counts. -/
theorem sfd_radical_prefix :
    ∃ (body : FieldRAM.Program) (C : ℕ), 0<C ∧
    ∀ {F : Type*} [Field F] [Fintype F] (P : Program) (resume : ℕ)
      (loc : Placed P 0 (sfdRadicalPrefix body resume)) (f : F[X]),
      f.Monic → 0<f.natDegree →
      ∃ n s bs, DetPath P (FieldRAM.initial (polynomialInput [Fintype.card F] [f])) s n ∧
        squarefreeDecomposition f bs ∧ SavedRadical f bs s resume C := by
  obtain ⟨body,C,cpos,whole⟩ := public_sfd_phase_for false
  refine ⟨body,C,cpos,?_⟩
  intro F _ _ P resume loc f monic pos
  let w := f.natDegree+1
  obtain ⟨start,rest⟩ := placed_append loc
  obtain ⟨step,rest⟩ := placed_append rest
  obtain ⟨first,rest⟩ := placed_append rest
  obtain ⟨copy,rest⟩ := placed_append rest
  obtain ⟨branch,last⟩ := placed_append rest
  have atJump : P[18]?=some (det (.jump 19)) := step 0 (by simp)
  change Placed P 19 _ at first
  have len : (bankCode 19 (headersAt body) body).length=4*body.length := bankCode_length ..
  have apc : 19+(bankCode 19 (headersAt body) body).length=headersAt body := by rw [len];rfl
  change Placed P (19+(bankCode 19 (headersAt body) body).length) _ at copy
  rw [apc] at copy
  change Placed P (19+(bankCode 19 (headersAt body) body).length+
    (archiveCode (headersAt body)).length) _ at branch
  rw [apc] at branch
  change Placed P (headersAt body+51) _ at branch
  have link : P[headersAt body+51]?=some (det (.jump (productAt body))) := branch 0 (by simp)
  change Placed P (19+(bankCode 19 (headersAt body) body).length+
    (archiveCode (headersAt body)).length+1) _ at last
  rw [apc] at last
  change Placed P (productAt body) (bankCode (productAt body) resume RadicalProduct.productCode) at last
  obtain ⟨n,t,bs,sfdPath,sfd,saved⟩ := whole P 19 (headersAt body) start atJump first f monic pos
  let ps := bs.map Prod.fst
  let d := (squarefreeProduct bs).natDegree
  obtain ⟨nr,dataLength,sw,degree,budget⟩ := block_dimensions bs sfd pos
  change (blockData bs).length=RadicalProduct.widthSum ps at dataLength
  change RadicalProduct.widthSum ps≤2*f.natDegree at sw
  change RadicalProduct.degSum ps=d at degree
  change RadicalProduct.degSum ps≤f.natDegree at budget
  have span : (blockData bs).length≤2*w := by dsimp [w];omega
  obtain ⟨k,a,backup,prepared⟩ := archive_run P (headersAt body) w bs.length (blockData bs).length t copy
    saved.pc saved.live saved.width saved.count saved.cells (show bs.length≤w by dsimp [w];omega) span
  let u : State F := {a with pc:=productAt body}
  have onward := B2Machine.jump_run P a link prepared.pc prepared.live
  have entry : DetPath P (FieldRAM.initial (polynomialInput [Fintype.card F] [f])) u (n+(k+1)) :=
    sfdPath.trans (backup.trans onward)
  have finite : FiniteMemory u := finite_after_path entry (FiniteMemory.initial _)
  obtain ⟨I,lengthI,nat,field,invoke⟩ := restart_bank P RadicalProduct.productCode (productAt body) resume
    u last rfl prepared.live finite
  have bound : (FieldRAM.initial I).naturals 401=w := (nat 401).trans prepared.widthSlot
  have count : (FieldRAM.initial I).naturals 400=ps.length := (nat 400).trans (prepared.countSlot.trans (by simp [ps]))
  have widths (i : Fin ps.length) : (FieldRAM.initial I).naturals (402+i.val)=(ps.get i).natDegree+1 := by
    have hi : i.val<bs.length := by simpa only [ps,List.length_map] using i.isLt
    rw [nat]
    change a.naturals (2*(402+i.val))=_
    rw [show 2*(402+i.val)=804+2*i.val by omega,prepared.table _ hi]
    have old := saved.header (2*i.val) (by omega)
    change t.naturals (2*(2*i.val+2))=_ at old
    rw [show 4+4*i.val=2*(2*i.val+2) by omega,old]
    simpa only [blockHeaders,ps,List.get_eq_getElem,List.getElem_map] using header_width bs ⟨i.val,hi⟩
  have array : (ps.map polynomialCoefficients).flatten=blockData bs := by
    simp only [ps,List.map_map,Function.comp_def,blockData]
  have inputs : RadicalProduct.BlocksAt (FieldRAM.initial I).fields 0 ps := by
    apply packed_at
    intro i hi
    rw [Nat.zero_add,field]
    have ix : i<(blockData bs).length := by rwa [←array]
    change a.fields (2*i)=_
    rw [prepared.src i ix,saved.packed i ix]
    simp only [ps,blockData,List.map_map,Function.comp_def]
    rfl
  obtain ⟨fuel,ops,room,out,⟨stop,result,charge,foot⟩,noN,output,spent,peak⟩ :=
    RadicalProduct.product_run I ps w bound count widths inputs (by dsimp [w];omega)
      (dataLength ▸ span)
  let v := FieldRAM.run RadicalProduct.productCode I fuel
  change v.status=.done at stop
  change FieldRAM.readOutput v=out at result
  change v.fieldOps=ops at charge
  change v.fieldSpace=room at foot
  obtain ⟨j,z,executed,endState⟩ := invoke fuel (by change v.status≠.fault;rw [stop];decide)
  change Banked (productAt body) resume u.fieldSpace (fun i=>u.naturals (oddCell i))
    (fun i=>u.fields (oddCell i)) (withPriorCharge u.fieldOps v) z at endState
  have stream := (congrArg FieldRAM.Output.fields result).trans output
  change (FieldRAM.readOutput v).fields=List.ofFn (fun i : Fin (RadicalProduct.degSum ps+1) => ps.prod.coeff i) at stream
  have width := congrArg List.length stream
  simp only [FieldRAM.readOutput,List.length_ofFn,degree] at width
  have raw q (hq : q<d+1) : v.fields q=(squarefreeProduct bs).coeff q := by
    have eq := congrArg (fun xs : List F => xs[q]?) stream
    have low : q<v.naturals 1 := by omega
    have iq : q<RadicalProduct.degSum ps+1 := by omega
    change v.fields q=ps.prod.coeff q
    simpa only [FieldRAM.readOutput,List.getElem?_ofFn,low,iq,dif_pos,Option.some.injEq] using eq
  have maxRoom : u.fieldSpace≤(2*C+65550)*w := by
    have sr := saved.space
    change t.fieldSpace≤(2*C+6)*w at sr
    have W : 1≤w := Nat.le_add_left 1 _
    have ww : w≤w^2 := by nlinarith only [W,Nat.mul_le_mul_left w W]
    have one : 1≤w^2 := W.trans ww
    apply prepared.space.trans
    unfold archiveField;apply max_le <;> nlinarith
  refine ⟨_,z,bs,entry.trans executed,sfd,?_,endState.live,
    (endState.keptNat 3 (by decide)).trans (prepared.q.trans saved.fieldCard),
    (endState.keptNat 4 (by decide)).trans prepared.width,(endState.keptNat 5 (by decide)).trans prepared.savedCount,
    (endState.keptNat 6 (by decide)).trans prepared.savedSpan,(endState.nat 1).trans width,
    (fun i hi => (endState.field i).trans (raw _ hi)),?_,?_,?_,?_⟩
  · simpa only [withPriorCharge,stop,if_pos] using endState.pc
  · intro i hi
    have ix : archiveNat w+2*i=oddCell (1024+4*w+i) := by unfold archiveNat oddCell;omega
    change z.naturals (archiveNat w+2*i)=_
    rw [ix,endState.keptNat _ (by omega),←ix]
    exact (prepared.archive i hi).trans (by simpa only [evenCell,blockHeaders,show 2*(i+2)=4+2*i by omega] using saved.header i hi)
  · intro i hi
    have ix : archiveField w+2*i=oddCell (16384+16384*w+i) := by unfold archiveField oddCell;omega
    change z.fields (archiveField w+2*i)=_
    rw [ix,endState.keptField,←ix]
    exact (prepared.fieldArchive i hi).trans (saved.packed i hi)
  · have used := endState.cost
    change z.fieldOps=v.fieldOps+a.fieldOps at used
    rw [charge,prepared.ops] at used
    have q := saved.cost
    have sum := Nat.mul_le_mul_left (2*w) (show RadicalProduct.widthSum ps≤2*w by omega)
    change z.fieldOps≤C*(f.natDegree^2+f.natDegree*Nat.size (Fintype.card F))+4*w^2
    nlinarith only [used,spent,sum,q]
  · have roomBound : room≤(2*C+65550)*w := by
      apply peak.trans
      rw [lengthI]
      apply max_le maxRoom
      have W : 1≤w := Nat.le_add_left 1 _
      have ww : w≤w^2 := by nlinarith only [W,Nat.mul_le_mul_left w W]
      nlinarith only [W,Nat.zero_le (C*w)]
    have bounded := endState.space
    change z.fieldSpace≤max u.fieldSpace (2*v.fieldSpace) at bounded
    rw [foot] at bounded
    change z.fieldSpace≤(4*C+131100)*w
    apply bounded.trans;apply max_le <;> nlinarith only [maxRoom,roomBound,Nat.zero_le (C*w),Nat.zero_le w]

end ANTLocal.Ch20.Berlekamp.Handoff
end
