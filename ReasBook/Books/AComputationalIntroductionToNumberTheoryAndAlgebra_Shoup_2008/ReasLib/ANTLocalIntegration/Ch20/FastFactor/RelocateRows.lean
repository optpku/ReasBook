/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.TableReload
import Mathlib.Tactic

/-! Stream the first `n` cells of each strided source row into a lower, packed
bank, without changing the source or charging a field operation. -/
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open ANTLocal.Computation.FieldRAM EDFMachine

def relocateAdvance : List NatCommand := [.constant 62 0,.constant 63 1,.add 90 90 92,.add 91 91 93,.sub 94 94 63]
def relocateRowsCode (e : ℕ) : ANTLocal.Computation.FieldRAM.Program :=
  [.branchNatEq 94 62 (e+18) (e+1)] ++ (tableMoveCode (e+1) 90 91 92 true ++
    ((relocateAdvance.map NatCommand.emit) ++ [.jump e]))

private structure RelocateAt {F : Type*} (s z : ANTLocal.Computation.FieldRAM.State F) (e D A n w count k : ℕ) : Prop where
  pc : z.pc=e
  live : z.status=.running
  zero : z.naturals 62=0
  dest : z.naturals 90=D+k*n
  source : z.naturals 91=A+k*w
  width : z.naturals 92=n
  stride : z.naturals 93=w
  remaining : z.naturals 94=count-k
  values : ∀ j < k, ∀ i < n, z.fields (D+j*n+i)=s.fields (A+j*w+i)
  frame : ∀ i, (i < D ∨ D+k*n ≤ i) → z.fields i=s.fields i
  regs : ∀ i, i ≠ 62 → i ≠ 63 → i ≠ 67 → i ≠ 68 → i ≠ 69 → i ≠ 90 → i ≠ 91 → i ≠ 94 → z.naturals i=s.naturals i
  ops : z.fieldOps=s.fieldOps
  space : z.fieldSpace ≤ max s.fieldSpace (max (D+count*n) (A+count*w))

attribute [local irreducible] run

set_option maxHeartbeats 500000 in
/-- Copy a bounded prefix of strided rows into a contiguous lower address
range. Only free field moves and natural-register operations occur. -/
theorem relocate_rows_run {F : Type*} [Field F] [Fintype F] (P : ANTLocal.Computation.FieldRAM.Program)
    (x : Input F) (t e D A n w count : ℕ) (fits : n ≤ w) (below : D+count*n ≤ A)
    (site : ∀ i < 18, P[e+i]?=(relocateRowsCode e)[i]?)
    (pc : (run P x t).pc=e) (live : (run P x t).status=.running) (zero : (run P x t).naturals 62=0)
    (rd : (run P x t).naturals 90=D) (rs : (run P x t).naturals 91=A)
    (rn : (run P x t).naturals 92=n) (rw' : (run P x t).naturals 93=w) (rc : (run P x t).naturals 94=count) :
    ∃ ticks, let s := run P x t
             let z := run P x (t+ticks)
             z.pc=e+18 ∧ z.status=.running ∧ (∀ j < count, ∀ i < n, z.fields (D+j*n+i)=s.fields (A+j*w+i)) ∧
             (∀ i, (i < D ∨ D+count*n ≤ i) → z.fields i=s.fields i) ∧
             z.fieldOps=s.fieldOps ∧ z.fieldSpace ≤ max s.fieldSpace (max (D+count*n) (A+count*w)) ∧
             z.naturals 62=0 ∧
             ∀ i, i ≠ 62 → i ≠ 63 → i ≠ 67 → i ≠ 68 → i ≠ 69 → i ≠ 90 → i ≠ 91 → i ≠ 94 → z.naturals i=s.naturals i := by
  obtain ⟨first,tail⟩ := @table_placed_parts _ P _ _ e (show ∀ j < (relocateRowsCode e).length,_ from site)
  obtain ⟨move,tail⟩ := table_placed_parts tail
  obtain ⟨inc,jump⟩ := table_placed_parts tail
  have f0 : P[e]?=some (.branchNatEq 94 62 (e+18) (e+1)) := first 0 (by simp)
  have fj : P[e+17]?=some (.jump e) := jump 0 (by simp)
  let s := run P x t
  have loop (k : ℕ) (hk : k ≤ count) : ∃ v, RelocateAt s (run P x (t+v)) e D A n w count k := by
    induction k with
    | zero =>
      refine ⟨0,pc,live,zero,?_,?_,rn,rw',?_,by simp,fun _ _ => rfl,fun _ _ _ _ _ _ _ _ _ => rfl,rfl,le_max_left _ _⟩ <;>
        simpa using ‹_›
    | succ k ih =>
      obtain ⟨v,h⟩ := ih (by omega)
      let T := t+v
      let u := run P x T
      have dn := Nat.mul_le_mul_right n hk
      have ww := Nat.mul_le_mul_right w hk
      rw [Nat.succ_mul] at dn ww
      have G : run P x (T+1)={u with pc:=e+1} := by
        rw [run];simp [u,T,step,h.pc,h.live,h.remaining,h.zero,show count-k ≠ 0 by omega,f0]
      have mv := table_move_run P x (T+1) (e+1) 90 91 92 (D+k*n) (A+k*w) n true
        (by decide) (by decide) (by decide) (fun _ => Or.inl (by omega)) move
        (by rw [G]) (by rw [G];exact h.live) (by rw [G];exact h.dest) (by rw [G];exact h.source) (by rw [G];exact h.width)
      let V := (T+1+5)+(6*n+1)
      let z := run P x V
      have R r (hr : 69 < r) : z.naturals r=u.naturals r :=
        (mv.regs r (by omega) (by omega) (by omega) (by omega) (by omega)).trans (by rw [G])
      have controls := table_controls_run P x relocateAdvance V (e+12) inc mv.pc mv.live
      change run P x (V+5)=_ at controls
      have J : run P x (V+6)={run P x (V+5) with pc:=e} := by
        rw [run,controls];have zp : z.pc=e+12 := mv.pc
        have zl : z.status=.running := mv.live
        change step P (controlState relocateAdvance z)={controlState relocateAdvance z with pc:=e}
        simp [step,controlState,relocateAdvance,NatCommand.apply,zp,zl,fj]
      have off : t+(V+6-t)=V+6 := by dsimp [V,T];omega
      refine ⟨V+6-t,?_⟩;rw [off,J,controls]
      refine ⟨rfl,mv.live,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · rfl
      · have d0 := (R 90 (by decide)).trans h.dest;have n0 := (R 92 (by decide)).trans h.width
        change (controlState relocateAdvance z).naturals 90=_
        simp [controlState,relocateAdvance,NatCommand.apply,NatCommand.effect,d0,n0,Nat.succ_mul,Nat.add_assoc]
      · have a0 := (R 91 (by decide)).trans h.source;have w0 := (R 93 (by decide)).trans h.stride
        change (controlState relocateAdvance z).naturals 91=_
        simp [controlState,relocateAdvance,NatCommand.apply,NatCommand.effect,a0,w0,Nat.succ_mul,Nat.add_assoc]
      · exact (R 92 (by decide)).trans h.width
      · exact (R 93 (by decide)).trans h.stride
      · have u0 := (R 94 (by decide)).trans h.remaining
        change (controlState relocateAdvance z).naturals 94=_
        simp [controlState,relocateAdvance,NatCommand.apply,NatCommand.effect,u0,Nat.sub_sub]
      · intro j hj i hi
        change z.fields (D+j*n+i)=_
        by_cases cur : j=k
        · subst j
          have read : z.fields (D+k*n+i)=(run P x (T+1)).fields (A+k*w+i) := by simpa using mv.out i hi
          exact read.trans ((by rw [G] : (run P x (T+1)).fields (A+k*w+i)=u.fields (A+k*w+i)).trans
            (h.frame _ (Or.inr (by omega))))
        · have prev := Nat.mul_le_mul_right n (show j+1 ≤ k by omega)
          rw [Nat.succ_mul] at prev
          exact (mv.frame _ (Or.inl (by omega))).trans ((by rw [G] : (run P x (T+1)).fields (D+j*n+i)=u.fields _).trans
            (h.values j (by omega) i hi))
      · intro i outside
        change z.fields i=_
        rw [Nat.succ_mul] at outside
        exact (mv.frame i (by omega)).trans ((by rw [G] : (run P x (T+1)).fields i=u.fields i).trans (h.frame i (by omega)))
      · intro i j62 j63 j67 j68 j69 j90 j91 j94
        change (controlState relocateAdvance z).naturals i=_
        simp only [controlState,relocateAdvance,List.foldl_cons,List.foldl_nil,NatCommand.apply,NatCommand.effect,
          Function.update_of_ne j62, Function.update_of_ne j63, Function.update_of_ne j90,
          Function.update_of_ne j91,Function.update_of_ne j94]
        exact (mv.regs i j62 j63 j67 j68 j69).trans ((by rw [G] : (run P x (T+1)).naturals i=u.naturals i).trans
          (h.regs i j62 j63 j67 j68 j69 j90 j91 j94))
      · exact mv.ops.trans ((by rw [G] : (run P x (T+1)).fieldOps=u.fieldOps).trans h.ops)
      · have room := mv.space
        rw [G] at room
        simp only [if_true] at room
        change z.fieldSpace ≤ _
        change z.fieldSpace ≤ max u.fieldSpace (max (D+k*n+n) (A+k*w+n)) at room
        have prev : u.fieldSpace ≤ max s.fieldSpace (max (D+count*n) (A+count*w)) := h.space
        omega
  obtain ⟨tt,h⟩ := loop count le_rfl
  have exitState : run P x ((t+tt)+1)={run P x (t+tt) with pc:=e+18} := by
    rw [run];simp [step,h.pc,h.live,h.zero,h.remaining,f0]
  refine ⟨tt+1,?_⟩;dsimp only;rw [←Nat.add_assoc t,exitState]
  exact ⟨rfl,h.live,h.values,h.frame,h.ops,h.space,h.zero,h.regs⟩

end ANTLocal.Ch20.FastFactor
