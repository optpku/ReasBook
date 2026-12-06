/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPCandidateCheck
import Mathlib.Tactic
@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine
namespace ANTLocal.Ch18.MPReal
variable {F : Type*} [Field F]
open scoped Classical

theorem scan_candidate (P : Program) (s : State F) {ell M d b : ℕ} (seq : ℕ → Fin ell → F) (h : F[X])
    (dm : dimensions ell M) (r : productRegs s ell M d b) (loc : Placed P 1690 testCode)
    (pc : s.pc=1690) (live : s.status=.running) (coords : ∀ j : Fin ell,s.fields (15*span ell M+j.val)=MPProcess.firstCombination seq h j)
    (size : s.fieldSpace≤capacity ell M) :
    ∃ n y, DetPath P s y n ∧ y.pc=(if MPProcess.firstCombination seq h=0 then 1720 else 1760) ∧
      y.status=.running ∧ productRegs y ell M d b ∧ y.fields=s.fields ∧
      y.fieldOps≤s.fieldOps+ell ∧ y.fieldSpace≤capacity ell M := by
  classical
  obtain ⟨head,core⟩:=placed_append loc
  let t:=controlState scanHead s
  have prep:=control_run P 1690 scanHead s head pc live
  have add : t.naturals 72=15*span ell M:=by change s.naturals 183+s.naturals 193=_; rw [r.zero,Nat.add_zero]; exact r.buffer 7 (by decide)
  have lim : t.naturals 73=15*span ell M+ell:=by change s.naturals 183+s.naturals 151=_; rw [r.columns,r.buffer 7 (by decide)]
  have nt (j : ℕ) (hj : 150≤j) : t.naturals j=s.naturals j:=by
    simp (disch := omega) [t,scanHead,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne]
  have atT : t.pc=1693 := by change s.pc+1+1+1=1693; rw [pc]
  obtain ⟨n,pp,go,fs,ns,ops,room⟩:=
    MPScalar.stop_scan (RandomFieldRAM.deterministicCode P) 1693 1720 1760 t (15*span ell M) ell (capacity ell M)
      (placed_code core) atT live add lim rfl size (by have := dm.cols_lt; unfold capacity; omega)
  have hh : (∀ i<ell,t.fields (15*span ell M+i)=0) ↔ MPProcess.firstCombination seq h=0 := by
    constructor
    · intro test; funext j
      exact (coords j).symm.trans (test _ j.isLt)
    · intro stop i hi
      exact (coords ⟨i,hi⟩).trans (congrFun stop _)
  have path:=path_of_running P t _ go
  refine ⟨_,_,prep.trans path,pp.trans (if_congr hh rfl rfl),go,r.frame ?_,fs,ops,room⟩
  intro j hj; exact (ns j (by omega)).trans (nt j hj)

def emitCandidate : transfer := ⟨31,43,43,43,55,1,1,false,.copy⟩
def finalHead : List NatCommand := [.sub 159 205 195,.constant 0 0,.add 1 205 193]
def finalCode : Program := controlCode finalHead ++ [det .halt]
def retryCode : Program := controlCode [.sub 159 205 195] ++ [det (.jump 64)]

theorem retry_candidate (P : Program) (s : State F) {ell M d b : ℕ} (r : productRegs s ell M d b)
    (loc : Placed P 1760 retryCode) (pc : s.pc=1760) (live : s.status=.running) :
    ∃ n y, DetPath P s y n ∧ y.pc=64 ∧ y.status=.running ∧ env y ell M ∧ y.naturals 159=d+b ∧
      y.fields=s.fields ∧ y.fieldOps=s.fieldOps ∧ y.fieldSpace=s.fieldSpace := by
  let t:=controlState [.sub 159 205 195] s
  let y:={t with pc:=64}
  obtain ⟨l1,l2⟩:=placed_append loc
  have p:=control_run P 1760 [.sub 159 205 195] s l1 pc live
  have pos : t.pc=1761:=by change s.pc+1=_; rw [pc]
  have jmp : P[t.pc]?=some (det (.jump 64)):=by rw [pos]; exact l2 0 (by decide)
  have tlive : t.status=.running:=live
  have q : DetPath P t y 1 := DetPath.one jmp (by rw [FieldRAM.step,if_neg (not_not_intro tlive),det_fetch jmp])
  refine ⟨_,y,p.trans q,rfl,live,?_,?_,rfl,rfl,rfl⟩
  · apply env.frame (show env s ell M from r.1); intro j _ _ _ hj
    exact Function.update_of_ne hj ..
  · change s.naturals 205-s.naturals 195=_; rw [r.ow,r.one]; omega

theorem emit_candidate (P : Program) (s : State F) {ell M d b : ℕ} (h : F[X]) (hp : h.natDegree=d+b)
    (dm : dimensions ell M) (bd : d+b≤min M ell) (r : productRegs s ell M d b)
    (lc : Placed P 1720 (arrStage emitCandidate 1720 1740)) (lf : Placed P 1740 finalCode)
    (pc : s.pc=1720) (live : s.status=.running) (size : s.fieldSpace≤capacity ell M)
    (cells : ∀ i≤d+b,s.fields (14*span ell M+i)=h.coeff i) :
    ∃ n y, DetPath P s y n ∧ y.status=.done ∧ env y ell M ∧ y.naturals 159=d+b ∧
      (∀ k,d+b<k → y.fields k=s.fields k) ∧ FieldRAM.readOutput y=⟨[],polynomialCoefficients h⟩ ∧
      y.fieldOps=s.fieldOps ∧ y.fieldSpace≤capacity ell M := by
  let S:=span ell M
  have sl : 2*min M ell+4<S:=dm.rows_lt
  have src : s.naturals 181+s.naturals 193=14*S := by rw [r.zero,Nat.add_zero]; exact r.buffer 6 (by decide)
  have dst : s.naturals 193+s.naturals 193=0:=by rw [r.zero]
  obtain ⟨n,u,path,pos,go,nt,vals,frm,cost,cap⟩:=
    arr_stage P emitCandidate 1720 1740 s lc pc live r.zero src dst r.ow size
      (fun i hi ↦ by change 14*S+1*i<24*S ∧ 0+1*i<24*S; omega)
      (fun _ i hi j hj ↦ by change 14*S+1*i≠0+1*j; omega) (by decide)
  have rr:=r.frame nt
  have vals' (i : ℕ) (hi : i≤d+b) : u.fields i=h.coeff i := by
    exact (by simpa [emitCandidate,MPArray.valueAt,address] using vals i (Nat.lt_succ_of_le hi) : u.fields i=s.fields (14*S+i)) |>.trans (cells i hi)
  let t:=controlState finalHead u
  let y:={t with status:=FieldRAM.Status.done,fieldSpace:=max t.fieldSpace (t.naturals 1)}
  obtain ⟨l1,l2⟩:=placed_append lf
  have p:=control_run P 1740 finalHead u l1 pos go
  have atT : t.pc=1743:=by change u.pc+1+1+1=_; rw [pos]
  have halt : P[t.pc]?=some (det .halt):=by rw [atT]; exact l2 0 (by decide)
  have lv : t.status=.running:=go
  have q : DetPath P t y 1 := DetPath.one halt (by rw [FieldRAM.step,if_neg (not_not_intro lv),det_fetch halt])
  have deg : y.naturals 159=d+b:=by change u.naturals 205-u.naturals 195=_; rw [rr.ow,rr.one]; omega
  have num : y.naturals 1=h.natDegree+1:=by change u.naturals 205+u.naturals 193=_; rw [rr.ow,rr.zero,hp,Nat.add_zero]
  refine ⟨_,y,path.trans (p.trans q),rfl,?_,deg,?_,?_,cost,?_⟩
  · apply env.frame (show env u ell M from rr.1); intro j hj _ _ ne
    simp (disch := omega) [y,t,finalHead,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne]
  · intro k hk; exact frm k (fun i hi ↦ by change k≠0+1*i; omega)
  · have nat0 : y.naturals 0=0:=rfl
    unfold FieldRAM.readOutput polynomialCoefficients
    simp only [nat0,num,List.ofFn_zero]
    congr 2
    funext i
    exact vals' i.val (by have:=i.isLt; omega)
  · change max u.fieldSpace (y.naturals 1)≤capacity ell M
    rw [num,hp]; apply max_le cap
    change d+b+1≤24*S; omega
end ANTLocal.Ch18.MPReal
