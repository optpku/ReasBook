/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SmoothPrimeTest
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFShiftedTrial
import Mathlib.Tactic

/-! Construct the complete ascending smooth-factor base in physical memory.
The work per candidate is at most linear in the cutoff. -/
@[expose] public section
namespace ANTLocal.Ch15.SmoothPrimeTest
open ANTLocal.IntRAM AKS.IntProgram
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open AntStatements.Ch15
open SEFProduct (primeList primeList_spec)
def core (pc : ℕ) : Program :=
  [.branch .gt (reg current) (reg cutoff) (pc+12),assign (imm 2) divisor] ++
    examine (pc+2) (pc+8) (pc+10) ++ [
    .arithmetic .add (reg current) (imm 0) (.indirect cursor),
    .arithmetic .add (reg cursor) (imm 1) (dst cursor),
    .arithmetic .add (reg current) (imm 1) (dst current),jump pc]

def preceding (a k : ℕ) := (List.range' a k).filter (fun v=>decide v.Prime)
def inserted (a : ℕ) := if a.Prime then 1 else 0

private theorem step_run (P : Program) (pc a y t B : ℕ) (m : Memory)
    (loc : Placed P pc (core pc)) (age : 2 ≤ a) (ay : a ≤ y) (lo : 259 ≤ t)
    (room : t+1 ≤ B) (limit : y+1 ≤ B) (x : m current=(a:ℤ))
    (stop : m cutoff=(y:ℤ)) (ptr : m cursor=(t:ℤ)) (safe : StoreBound B m) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc,z⟩ (10+6*y) B ∧ z current=((a+1:ℕ):ℤ) ∧
      z cursor=((t+inserted a:ℕ):ℤ) ∧ (a.Prime → z t=(a:ℤ)) ∧
      ∀ i, 27 ≤ i → (i<t ∨ t+inserted a  ≤  i) → z i=m i := by
  classical
  have h0 : P.getD pc .halt=.branch .gt (reg current) (reg cutoff) (pc+12) := loc 0 (by change 0<12;decide)
  have h1 : P.getD (pc+1) .halt=assign (imm 2) divisor := loc 1 (by change 1<12;decide)
  have h8 : P.getD (pc+8) .halt=.arithmetic .add (reg current) (imm 0) (.indirect cursor) := loc 8 (by change 8<12;decide)
  have h9 : P.getD (pc+9) .halt=.arithmetic .add (reg cursor) (imm 1) (dst cursor) := loc 9 (by change 9<12;decide)
  have h10 : P.getD (pc+10) .halt=.arithmetic .add (reg current) (imm 1) (dst current) := loc 10 (by change 10<12;decide)
  have h11 : P.getD (pc+11) .halt=jump pc := loc 11 (by change 11<12;decide)
  have instr : Placed P (pc+2) (examine (pc+2) (pc+8) (pc+10)) := by
    intro i hi
    change i<6 at hi
    interval_cases i <;> first
      | exact loc 2 (by change 2<12;decide)
      | exact loc 3 (by change 3<12;decide)
      | exact loc 4 (by change 4<12;decide)
      | exact loc 5 (by change 5<12;decide)
      | exact loc 6 (by change 6<12;decide)
      | exact loc 7 (by change 7<12;decide)
  have go : BoundedPath P ⟨pc,m⟩ ⟨pc+1,m⟩ 1 B := by simpa [comparison,show ¬y<a by omega] using branch_path h0 (congrArg some x) (congrArg some stop) safe
  let s := Function.update m divisor (2:ℤ)
  have init : BoundedPath P ⟨pc+1,m⟩ ⟨pc+2,s⟩ 1 B := assign_path h1 rfl safe (by change 2 ≤ B;omega)
  obtain ⟨u,run,fr⟩ := examine_run P (pc+2) (pc+8) (pc+10) a 2 B s instr (by decide) age
    (by simpa [s] using x) (Function.update_self ..) (boundedPath_final init)
  simp only [prime_iff a age] at run
  have keep (i : ℕ) (one : i ≠ divisor) (two : i ≠ quotient) (three : i ≠ multiple) :
      u i=m i := (fr i one two three).trans (Function.update_of_ne one _ _)
  have ux := (keep current (by decide) (by decide) (by decide)).trans x
  have uc := (keep cursor (by decide) (by decide) (by decide)).trans ptr
  have common := boundedPath_trans go (boundedPath_trans init run)
  have record : ∃ v, BoundedPath P ⟨pc,m⟩ ⟨pc+10,v⟩ (4+(1+6*(a-2))) B ∧
      v current=(a:ℤ) ∧ v cursor=((t+inserted a:ℕ):ℤ) ∧ (a.Prime → v t=(a:ℤ)) ∧
      ∀ i, 27 ≤ i → (i<t ∨ t+inserted a  ≤  i) → v i=m i := by
    by_cases prime : a.Prime
    · simp only [if_pos prime] at common
      let w:=Function.update u t (a:ℤ)
      let v:=Function.update w cursor ((t+1:ℕ):ℤ)
      have copy : BoundedPath P ⟨pc+8,u⟩ ⟨pc+9,w⟩ 1 B := registerWrite_path h8 (congrArg some ux) (y:=0) rfl
        (by simp [arithmetic]) (indirect_address uc) (boundedPath_final common) (by change a ≤ B;omega)
      have wc : w cursor=(t:ℤ) := (Function.update_of_ne (by dsimp [cursor];omega : cursor ≠ t) _ _).trans uc
      have inc : BoundedPath P ⟨pc+9,w⟩ ⟨pc+10,v⟩ 1 B := registerWrite_path h9 (congrArg some wc) (y:=1) rfl
        (by simp [arithmetic]) rfl (boundedPath_final copy) room
      refine ⟨v,boundedPath_mono (boundedPath_trans common (boundedPath_trans copy inc)) (by omega),?_,?_,?_,?_⟩
      · exact (Function.update_of_ne (by decide : current ≠ cursor) _ _).trans
          ((Function.update_of_ne (by dsimp [current];omega : current ≠ t) _ _).trans ux)
      · simpa only [inserted,if_pos prime] using (Function.update_self cursor ((t+1:ℕ):ℤ) w)
      · intro _;exact (Function.update_of_ne (by dsimp [cursor];omega : t ≠ cursor) _ _).trans (Function.update_self ..)
      · intro i hi apart
        simp only [inserted,if_pos prime] at apart
        exact (Function.update_of_ne (by dsimp [cursor];omega : i ≠ cursor) _ _).trans
          ((Function.update_of_ne (by omega : i ≠ t) _ _).trans (keep i (by dsimp [divisor];omega) (by dsimp [quotient];omega) (by dsimp [multiple];omega)))
    · simp only [if_neg prime] at common
      exact ⟨u,boundedPath_mono common (by omega),ux,by simpa [inserted,prime] using uc,fun h=>(prime h).elim,
        fun i hi _=>keep i (by dsimp [divisor];omega) (by dsimp [quotient];omega) (by dsimp [multiple];omega)⟩
  obtain ⟨v,path,vx,vc,stored,framed⟩ := record
  let z:=Function.update v current ((a+1:ℕ):ℤ)
  have next : BoundedPath P ⟨pc+10,v⟩ ⟨pc+11,z⟩ 1 B := registerWrite_path h10 (congrArg some vx) (y:=1) rfl
    (by simp [arithmetic]) rfl (boundedPath_final path) (by change a+1 ≤ B;omega)
  exact ⟨z,boundedPath_mono (boundedPath_trans path (boundedPath_trans next (jump_path h11 (boundedPath_final next)))) (by omega),
    Function.update_self ..,(Function.update_of_ne (by decide : cursor  ≠  current) _ _).trans vc,
    fun h=>(Function.update_of_ne (by dsimp [current];omega : t  ≠  current) _ _).trans (stored h),
    fun i hi far=>(Function.update_of_ne (by dsimp [current];omega : i  ≠  current) _ _).trans (framed i hi far)⟩

private theorem preceding_succ (a k : ℕ) :
    preceding a (k+1) = (if a.Prime then [a] else []) ++ preceding (a+1) k := by
  by_cases h : a.Prime <;> simp [preceding,List.range'_succ,h]

theorem tableLoop_run (P : Program) (pc y B : ℕ) (loc : Placed P pc (core pc)) (k a t : ℕ) (m : Memory)
    (endAt : a+k=y+1) (age : 2 ≤ a) (lo : 259 ≤ t) (room : t+k ≤ B) (limit : y+1 ≤ B)
    (x : m current=(a:ℤ)) (stop : m cutoff=(y:ℤ)) (ptr : m cursor=(t:ℤ)) (safe : StoreBound B m) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+12,z⟩ (1+k*(10+6*y)) B ∧ z cursor=((t+(preceding a k).length:ℕ):ℤ) ∧
      (∀ i<(preceding a k).length, z (t+i)=((preceding a k).getD i 0:ℤ)) ∧
      ∀ i, 27 ≤ i → (i<t ∨ t+(preceding a k).length ≤ i) → z i=m i := by
  induction k generalizing a t m with
  | zero =>
    have h0 : P.getD pc .halt=.branch .gt (reg current) (reg cutoff) (pc+12) := loc 0 (by change 0<12;decide)
    have terminate := branch_path h0 (congrArg some x) (congrArg some stop) safe
    refine ⟨m,by simpa [comparison,show y<a by omega] using terminate,by simpa [preceding] using ptr,?_,fun _ _ _=>rfl⟩
    simp [preceding]
  | succ k ih =>
    have count : inserted a ≤ 1 := by unfold inserted;split <;> omega
    obtain ⟨u,one,curr,out,stored,kept⟩ := step_run P pc a y t B m loc age (by omega) lo (by omega) limit x stop ptr safe
    have stopU : u cutoff=(y:ℤ) := (kept cutoff (by decide) (.inl (by dsimp [cutoff];omega))).trans stop
    obtain ⟨z,p,last,rows,stable⟩ := ih (a+1) (t+inserted a) u (by omega) (by omega) (by omega) (by omega) curr stopU out (boundedPath_final one)
    have len : (preceding a (k+1)).length=inserted a+(preceding (a+1) k).length := by
      rw [preceding_succ]
      by_cases h : a.Prime <;> simp [h,inserted,Nat.add_comm]
    refine ⟨z,boundedPath_mono (boundedPath_trans one p) (by apply le_of_eq;ring),
      by simpa only [len,Nat.add_assoc] using last,?_,?_⟩
    · intro i hi
      rw [preceding_succ]
      by_cases positive : a.Prime
      · simp only [if_pos positive,List.cons_append,List.nil_append]
        have inc : inserted a=1 := by simp [inserted,positive]
        cases i with
        | zero =>
          have fixed := stable t (by omega) (.inl (by omega))
          simpa using fixed.trans (stored positive)
        | succ i =>
          have h := rows i (by omega)
          simpa [inc,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using h
      · simp only [if_neg positive,List.nil_append]
        have inc : inserted a=0 := by simp [inserted,positive]
        simpa [inc] using rows i (by omega)
    · intro i hi far
      exact (stable i hi (by omega)).trans (kept i hi (by omega))

theorem canonical_table (y : ℕ) (positive : 2 ≤ y) :
    preceding 2 (y-1) = primeList y := by
  apply List.Pairwise.eq_of_mem_iff (r:=(· < ·))
  · exact List.Pairwise.filter (fun p => decide p.Prime) (List.pairwise_lt_range' 1 (by decide : 0<1))
  · exact List.pairwise_ofFn.mpr ((sourceSEFFactorBase y).orderEmbOfFin rfl).strictMono
  · intro a
    rw [(primeList_spec y).2]
    simp only [preceding,List.mem_filter,decide_eq_true_eq,List.mem_range'_1]
    constructor
    · rintro ⟨⟨_,hi⟩,hp⟩;exact ⟨hp,by omega⟩
    · rintro ⟨hp,hi⟩;exact ⟨⟨hp.two_le,by omega⟩,hp⟩

def tableCode (pc : ℕ) := [assign (imm 2) current,assign (reg table) cursor] ++ core (pc+2)

/-- Starting from the two scalar input ports, fill the whole source-ordered
prime table, return its true end, and preserve the rest of the heap. -/
theorem tableCode_run (P : Program) (pc y t B : ℕ) (m : Memory)
    (loc : Placed P pc (tableCode pc)) (positive : 2 ≤ y) (lo : 259 ≤ t) (room : t+y ≤ B)
    (stop : m cutoff=(y:ℤ)) (base : m table=(t:ℤ)) (safe : StoreBound B m) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+14,z⟩ (3+(y-1)*(10+6*y)) B ∧ z cursor=((t+(primeList y).length:ℕ):ℤ) ∧
      (∀ i<(primeList y).length, z (t+i)=((primeList y).getD i 0:ℤ)) ∧
      ∀ i, 27 ≤ i → (i<t ∨ t+(primeList y).length ≤ i) → z i=m i := by
  obtain ⟨init,loop⟩ := placed_append (xs:=[assign (imm 2) current,assign (reg table) cursor]) loc
  have i0 : P.getD pc .halt=assign (imm 2) current := init 0 (by decide)
  have i1 : P.getD (pc+1) .halt=assign (reg table) cursor := init 1 (by decide)
  let s:=Function.update m current 2
  let u:=Function.update s cursor (t:ℤ)
  have p : BoundedPath P ⟨pc,m⟩ ⟨pc+1,s⟩ 1 B := assign_path i0 rfl safe (by change 2≤B;omega)
  have q : BoundedPath P ⟨pc+1,s⟩ ⟨pc+2,u⟩ 1 B := assign_path i1 (congrArg some (show s table=(t:ℤ) by simpa [s] using base))
    (boundedPath_final p) (by change t≤B;omega)
  have fr (i : ℕ) (h : 27 ≤ i) : u i=m i :=
    (Function.update_of_ne (by dsimp [cursor];omega : i≠cursor) _ _).trans (Function.update_of_ne (by dsimp [current];omega : i≠current) _ _)
  obtain ⟨z,walk,endPtr,contents,unchanged⟩ := tableLoop_run P (pc+2) y B loop (y-1) 2 t u (by omega) (by decide)
    lo (by omega) (by omega) (by simp [s,u]) ((fr cutoff (by decide)).trans stop) (Function.update_self ..) (boundedPath_final q)
  rw [canonical_table y positive] at endPtr contents unchanged
  exact ⟨z,boundedPath_mono (boundedPath_trans p (boundedPath_trans q walk)) (by omega),endPtr,contents,
    fun i hi far=>(unchanged i hi far).trans (fr i hi)⟩
end ANTLocal.Ch15.SmoothPrimeTest
