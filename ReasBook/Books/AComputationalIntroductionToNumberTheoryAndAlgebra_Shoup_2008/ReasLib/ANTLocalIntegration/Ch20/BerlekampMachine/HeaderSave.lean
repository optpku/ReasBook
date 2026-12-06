/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.BasisCommon

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.Machine
open ANTLocal.Computation ANTLocal.Ch20.EDFMachine

def headerAnchor (w r : ℕ) : ℕ := 16384*(w+2*r)

def sourceWidthRegister (w r i : ℕ) :=
  if i < 7 then headerAnchor w r+2+i else i+3

def saveHeader (j : ℕ) : List NatCommand := [.add 2 2 0,.store 2 j]

def saveHeaders (j n : ℕ) : List NatCommand :=
  (List.range' j n).flatMap saveHeader

private theorem saveHeader_length (j n : ℕ) : (saveHeaders j n).length=2*n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    change ((List.range' j (n+1)).flatMap saveHeader).length=2*(n+1)
    rw [List.range'_succ,List.flatMap_cons,List.length_append]
    change 2+(saveHeaders (j+1) n).length=_
    rw [ih]
    omega

private theorem savedHeaders_ok {F : Type*} (s : State F) (cur src n : ℕ)
    (one : s.naturals 0=1) (addr : s.naturals 2=cur)
    (protect : 3 ≤ src) (apart : src+n ≤ cur) :
    let z := controlState (saveHeaders src n) s
    z.naturals 2=cur+n ∧
      (∀ i < n, z.naturals (cur+i+1)=s.naturals (src+i)) ∧
      (∀ i, i ≠ 2 → (i ≤ cur ∨ cur+n < i) → z.naturals i=s.naturals i) := by
  have high : 3 ≤ cur := by omega
  induction n generalizing s cur src with
  | zero =>
    exact ⟨addr,fun _ h => False.elim (Nat.not_lt_zero _ h),fun _ _ _ => rfl⟩
  | succ n ih =>
    let m := controlState (saveHeader src) s
    let z := controlState (saveHeaders (src+1) n) m
    have keep : ∀ i, i ≠ 2 → i ≠ cur+1 → m.naturals i=s.naturals i := by
      intro i i₂ iCur
      simp [m,controlState,saveHeader,NatCommand.apply,NatCommand.effect,one,addr,i₂,iCur]
    have mOne : m.naturals 0=1 := (keep _ (by decide) (by omega)).trans one
    have mAddr : m.naturals 2=cur+1 := by
      simp (disch := omega) [m,controlState,saveHeader,NatCommand.apply,NatCommand.effect,one,addr]
    have copied : m.naturals (cur+1)=s.naturals src := by
      simp (disch := omega) [m,controlState,saveHeader,NatCommand.apply,NatCommand.effect,one,addr]
    obtain ⟨whereAt,written,frame⟩ := ih m (cur+1) (src+1) mOne mAddr (by omega) (by omega) (by omega)
    have out : controlState (saveHeaders src (n+1)) s=z := by
      simp [z,m,controlState,saveHeaders,List.range'_succ,List.foldl_append]
    rw [out]
    refine ⟨by simpa only [Nat.add_right_comm cur 1 n,Nat.add_assoc] using whereAt,?_,?_⟩
    · intro i hi
      cases i with
      | zero => exact (frame (cur+1) (by omega) (.inl le_rfl)).trans copied
      | succ i =>
        have hsrc : src+(i+1)=(src+1)+i := by omega
        have hcur : cur+(i+1)+1=(cur+1)+i+1 := by omega
        rw [hsrc,hcur,written i (by omega)]
        exact keep _ (by omega) (by omega)
    · intro i lo hi
      exact (frame i lo (by omega)).trans (keep i lo (by omega))

def widenHeader : List NatCommand :=
  [.add 2 2 1,.add 2 2 1] ++ List.replicate 14 (.add 2 2 2)

def reserveHeaders : List NatCommand :=
  [.store 2 0,.constant 0 1,.add 2 2 0,.store 2 1]

def prepareScan : List NatCommand :=
  [.constant 9 8,.sub 2 2 9,.constant 3 0,
    .constant 9 16384,.div 4 2 9,.add 9 1 1,.sub 4 4 9,.constant 8 10,.constant 9 3]

def headerSaveCode : Program :=
  controlCode (widenHeader ++ reserveHeaders ++ saveHeaders 3 7 ++ prepareScan)

theorem headerSaveCode_length : headerSaveCode.length=43 := rfl

private theorem double_reg {F : Type*} (s : State F) (m : ℕ) :
    let z := controlState (List.replicate m (.add 2 2 2)) s
    z.naturals 2=2^m*s.naturals 2 ∧
      ∀ i, i ≠ 2 → z.naturals i=s.naturals i := by
  induction m generalizing s with
  | zero => simp [controlState]
  | succ m ih =>
    let u := (NatCommand.add 2 2 2).apply s
    obtain ⟨new,other⟩ := ih u
    change _ at new other
    simp only [List.replicate_succ,controlState,List.foldl_cons]
    refine ⟨?_,?_⟩
    · change (controlState (List.replicate m (.add 2 2 2)) u).naturals 2=_
      rw [new,pow_succ]
      simp only [u,NatCommand.apply,NatCommand.effect,Function.update_self]
      ring
    · intro i not₂
      change (controlState (List.replicate m (.add 2 2 2)) u).naturals i=_
      rw [other i not₂]
      simp [u,NatCommand.apply,NatCommand.effect,not₂]

structure HeaderReady {F : Type*} (original s : State F) (w r q : ℕ) : Prop where
  one : s.naturals 0=1
  count : s.naturals 1=r
  anchor : s.naturals 2=headerAnchor w r
  index : s.naturals 3=0
  accum : s.naturals 4=w
  cutoff : s.naturals 8=10
  shift : s.naturals 9=3
  card : s.naturals (headerAnchor w r)=q
  original : ∀ i < r, s.naturals (sourceWidthRegister w r i)=original.naturals (i+3)

set_option maxHeartbeats 3300000 in
theorem header_save_run {F : Type*} [Field F] (P : Program) (w r q : ℕ) (s : State F)
    (loc : Placed P 0 headerSaveCode) (here : s.pc=0) (live : s.status=.running)
    (qreg : s.naturals 0=q) (rreg : s.naturals 1=r) (wreg : s.naturals 2=w)
    (wpos : 0 < w) (rle : r < w) :
    ∃ z, DetPath P s z 43 ∧ z.pc=43 ∧ z.status=.running ∧ HeaderReady s z w r q ∧
      z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace := by
  let pre := controlState widenHeader s
  let vault := controlState reserveHeaders pre
  let m := controlState (saveHeaders 3 7) vault
  let z := controlState prepareScan m
  let B := headerAnchor w r
  have high : w+2*r ≤ B := by unfold B headerAnchor; omega
  have lo : 15+r ≤ B := by
    dsimp [B,headerAnchor]
    omega
  have head : pre.naturals 2=B ∧ ∀ i, i ≠ 2 → pre.naturals i=s.naturals i := by
    unfold pre widenHeader
    rw [show controlState ([.add 2 2 1,.add 2 2 1] ++ List.replicate 14 (.add 2 2 2)) s = _ from
      (by simp only [controlState,List.foldl_append] : _ =
        controlState (List.replicate 14 (.add 2 2 2)) (controlState [.add 2 2 1,.add 2 2 1] s))]
    have c := double_reg (controlState [.add 2 2 1,.add 2 2 1] s) 14
    refine ⟨?_, ?_⟩
    · rw [c.1]
      simp [controlState,NatCommand.apply,NatCommand.effect,rreg,wreg,B,headerAnchor]
      omega
    · intro i nhi
      rw [c.2 i nhi]
      simp [controlState,NatCommand.apply,NatCommand.effect,nhi]
  have savePre : vault.naturals 0=1 ∧ vault.naturals 2=B+1 ∧
      vault.naturals B=q ∧ vault.naturals 1=r ∧
      (∀ i, i ≠ 0 → i ≠ 2 → i ≠ B → i ≠ B+1 → vault.naturals i=s.naturals i) := by
    have one := (head.2 0 (by decide)).trans qreg
    have cnt := (head.2 1 (by decide)).trans rreg
    refine ⟨?_,?_,?_,?_,?_⟩
    all_goals
      simp (disch := omega) [vault,controlState,reserveHeaders,NatCommand.apply,NatCommand.effect,
        head.1,one,cnt,Function.update_of_ne]
    intro i i₀ i₂ iB iB1
    simpa [Function.update_of_ne,i₀,i₂,iB,iB1] using head.2 i i₂
  obtain ⟨maddr,mwritten,mframe⟩ := savedHeaders_ok vault (B+1) 3 7 savePre.1 savePre.2.1
    (by decide) (by omega)
  have m2 : m.naturals 2=B+8 := by simpa only [Nat.add_assoc,Nat.reduceAdd] using maddr
  have m0 : m.naturals 0=1 := (mframe _ (by decide) (.inl (by omega))).trans savePre.1
  have m1 : m.naturals 1=r := (mframe _ (by decide) (.inl (by omega))).trans savePre.2.2.2.1
  have mB : m.naturals B=q := (mframe _ (by omega) (.inl (by omega))).trans savePre.2.2.1
  have ready : HeaderReady s z w r q := by
    have div : B/16384=w+2*r := by simp [B,headerAnchor]
    have a2 : (B+8)-8=B := by omega
    have zB : z.naturals 2=B := by
      simp [z,controlState,prepareScan,NatCommand.apply,NatCommand.effect,m0,m2,a2]
    have zW : z.naturals 4=w := by
      simp (disch:=omega) [z,controlState,prepareScan,NatCommand.apply,NatCommand.effect,
        m0,m1,m2,a2,div]
      omega
    have qAt : z.naturals B=q := by
      simp (disch:=omega) [z,controlState,prepareScan,NatCommand.apply,NatCommand.effect,mB]
    refine ⟨?_,?_,zB,?_,zW,?_,?_,qAt,?_⟩
    all_goals try
      solve | simp (disch:=omega) [z,controlState,prepareScan,NatCommand.apply,NatCommand.effect,m0,m1,mB]
    intro i hi
    have hread (j : ℕ) (big : 10 ≤ j) :
        z.naturals j=m.naturals j := by
      simp (disch:=omega) [z,controlState,prepareScan,NatCommand.apply,NatCommand.effect]
    by_cases h : i < 7
    · unfold sourceWidthRegister
      rw [if_pos h]
      change z.naturals (B+2+i)=s.naturals (i+3)
      calc
        _ = m.naturals (B+2+i) := hread _ (by omega)
        _ = vault.naturals (3+i) := by
          rw [show B+2+i=B+1+i+1 by omega]
          exact mwritten i h
        _ = s.naturals (3+i) := savePre.2.2.2.2 _ (by omega) (by omega) (by omega) (by omega)
        _ = s.naturals (i+3) := congrArg s.naturals (Nat.add_comm 3 i)
    · unfold sourceWidthRegister
      rw [if_neg h]
      calc
        _ = m.naturals (i+3) := hread _ (by omega)
        _ = vault.naturals (i+3) := mframe _ (by omega) (.inl (by omega))
        _ = s.naturals (i+3) := savePre.2.2.2.2 _ (by omega) (by omega) (by omega) (by omega)
  let cmds := widenHeader ++ reserveHeaders ++ saveHeaders 3 7 ++ prepareScan
  have merged : controlState cmds s=z := by
    simp [z,m,vault,pre,cmds,controlState,List.foldl_append]
  have tape := control_run P 0 cmds s loc here live
  have frame := controlledState_frame cmds s
  rw [merged] at tape frame
  have len : cmds.length=43 := rfl
  rw [len] at tape frame
  exact ⟨z,tape,by simpa [here] using frame.1,frame.2.1.trans live,ready,frame.2.2.1,
    frame.2.2.2.1,frame.2.2.2.2⟩

end ANTLocal.Ch20.Berlekamp.Machine
end
