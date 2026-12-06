/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFParitySolve
import Mathlib.Tactic

/-! Apply the finite parity solver to the precise book relation rows.
The last column of each source row represents the shift. The appended
identity columns identify which relations to multiply. -/
@[expose] public section
namespace AntStatements.Ch15.SEFParityRows
open ANTLocal.IntRAM ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open scoped BigOperators

def entryBit (x : ℤ) : Bool := decide ((x : ZMod 2) ≠ 0)
theorem modTwo_entryBit (x : ℤ) : modTwo (entryBit x)=(x : ZMod 2) := by
  unfold entryBit
  generalize h : (x : ZMod 2)=z
  fin_cases z <;> decide

def augmented {n d : ℕ} (entries : Fin n → Fin d → ℤ) (i j : ℕ) : Bool :=
  if ir : i<n then
    if jc : j<d then entryBit (entries ⟨i,ir⟩ ⟨j,jc⟩)
    else decide (j=d+i)
  else false

def matrixBase : ℕ := 16
def flagsBase (n d : ℕ) := matrixBase+(d+n)*n
def capacity (n d : ℕ) := flagsBase n d+n+d+n+1

/-- A staging layout for an already collected exponent matrix. The
solver's actual signed integer registers and row-major bits are specified
here; preparing the exponent rows by trial division is a separate phase. -/
def prepared {n d : ℕ} (entries : Fin n → Fin d → ℤ) : Memory := fun j =>
  if j=4 then ((16+(d+n)*n:ℕ):ℤ)
  else if j=8 then ((d+n:ℕ):ℤ)
  else if j=10 then 16 else if j=11 then ((16+(d+n)*n:ℕ):ℤ)
  else if j=12 then (d:ℤ)
  else if 16 ≤ j ∧ j<16+(d+n)*n then encodeBit (augmented entries ((j-16)/(d+n)) ((j-16)%(d+n)))
  else 0

theorem own : Occurs (solverCode 0) 0 solver := by
  intro i
  change _ = (ANTLocal.RandomIntRAM.deterministicCode ((solverCode 0).map _)).getD _ _
  simp [ANTLocal.RandomIntRAM.deterministicCode,List.map_map,Function.comp_def]

theorem inputs {n d : ℕ} (entries : Fin n → Fin d → ℤ) :
    SolverConfig (prepared entries) 16 (flagsBase n d) d 0 (d+n) n ∧
    MatrixData (prepared entries) 16 (flagsBase n d) (d+n) n (augmented entries) (fun _ => false) ∧
    StoreBound (capacity n d) (prepared entries) := by
  let w:=d+n
  have cfg : SolverConfig (prepared entries) 16 (flagsBase n d) d 0 (d+n) n := by
    constructor <;> simp [prepared, flagsBase, matrixBase]
  refine ⟨cfg,⟨?_,?_⟩,?_⟩
  · intro i hi j hj
    have hs := Nat.mul_le_mul_left w (show i+1 ≤ n from hi)
    rw [Nat.mul_succ] at hs
    have low : 16 ≤ 16+w*i+j := by omega
    have top : 16+w*i+j < 16+w*n := by change j<w at hj;omega
    have rest : 16+w*i+j-16=w*i+j := by omega
    change (if 16+w*i+j=4 then _ else _) = _
    simp only [show 16+w*i+j ≠ 4 by omega,show 16+w*i+j ≠ 8 by omega,
      show 16+w*i+j ≠ 10 by omega,show 16+w*i+j ≠ 11 by omega,show 16+w*i+j ≠ 12 by omega,
      if_false, if_pos (And.intro low top), rest, w]
    rw [Nat.mul_add_div (by change 0<w;omega),Nat.div_eq_of_lt hj,Nat.add_zero,
      Nat.mul_add_mod,Nat.mod_eq_of_lt hj]
  · intro i hi
    have low : 16 ≤ flagsBase n d+i := by dsimp [flagsBase,matrixBase];omega
    have nt : ¬ (16 ≤ flagsBase n d+i ∧ flagsBase n d+i < 16+(d+n)*n) := by dsimp [flagsBase,matrixBase];omega
    simp [prepared,show flagsBase n d+i ≠ 4 by omega,show flagsBase n d+i ≠ 8 by omega,
      show flagsBase n d+i ≠ 10 by omega,show flagsBase n d+i ≠ 11 by omega,show flagsBase n d+i ≠ 12 by omega,nt,encodeBit]
  · intro j
    unfold prepared
    have hb (b : Bool) : (encodeBit b).natAbs ≤ capacity n d := by
      cases b <;> dsimp [encodeBit,capacity,flagsBase,matrixBase] <;> omega
    have hc (x : ℕ) (hx : x ≤ capacity n d) : (x:ℤ).natAbs ≤ capacity n d := hx
    split_ifs <;> first
      | exact hb _
      | apply hc; dsimp [capacity,flagsBase,matrixBase]; omega


/-- The support is identified by a pointer returned by the fixed
39-instruction solver on the integer exponent matrix. -/
def MachineSupport {n d : ℕ} (entries : Fin n → Fin d → ℤ) (J : Finset (Fin n)) : Prop :=
  ∃ (z : Memory) (addr : ℕ),
    BoundedPath (solverCode 0) ⟨0,prepared entries⟩ ⟨39,z⟩
      ((10+7*n+(10+6*(d+n))*n)*d+4*n+4) (16+(d+n)*n+n+d+n+1) ∧
    z 3=(addr:ℤ) ∧ (∀ k : Fin n, k∈J ↔ z (addr+k.val)=1)

/-- Existence includes both the actual checked RAM execution and the
integer-even witness needed by SEF's multiplicative reconstruction. -/
theorem machineSupport_exists {n d : ℕ} (dim : d<n) (entries : Fin n → Fin d → ℤ) :
    ∃ J : Finset (Fin n), MachineSupport entries J ∧ J.Nonempty ∧ ∀ j, Even (∑ k ∈ J, entries k j) := by
  obtain ⟨cfg,data,safe⟩ := inputs entries
  have iden (i : ℕ) (hi : i<n) (j : ℕ) (hj : j<n) : augmented entries i (d+j)=decide (i=j) := by
    simp [augmented,hi,show ¬d+j<d by omega,eq_comm]
  have parity (i : Fin n) (j : Fin d) : modTwo (augmented entries i.val j.val)=(entries i j : ZMod 2) := by
    simpa only [augmented,dif_pos i.isLt,dif_pos j.isLt,Fin.eta] using modTwo_entryBit (entries i j)
  obtain ⟨z,addr,J,path,ptr,nonempty,atAddr,even,_⟩ := solver_run (solverCode 0) 0 (capacity n d) 16
    (flagsBase n d) d (d+n) n (prepared entries) (augmented entries) entries own safe cfg data iden parity
    (by decide) (by dsimp [flagsBase,matrixBase];omega) dim le_rfl
    (by dsimp [capacity,flagsBase,matrixBase];omega) (by dsimp [capacity];omega)
    (by dsimp [capacity];omega) (.inl le_rfl)
  exact ⟨J,⟨z,addr,path,ptr,atAddr⟩,nonempty,even⟩

noncomputable def selectedSupport {n d : ℕ} (dim : d<n) (entries : Fin n → Fin d → ℤ) : Finset (Fin n) :=
  Classical.choose (machineSupport_exists dim entries)

theorem selectedSupport_spec {n d : ℕ} (dim : d<n) (entries : Fin n → Fin d → ℤ) :
    MachineSupport entries (selectedSupport dim entries) ∧ (selectedSupport dim entries).Nonempty ∧
      ∀ j, Even (∑ k ∈ selectedSupport dim entries, entries k j) :=
  Classical.choose_spec (machineSupport_exists dim entries)

private theorem final_le {P : Program} {origin : State} {x y : Memory} {nx ny stop : ℕ}
    (halt : P.getD stop .halt=.halt) (rx : run P origin nx=some ⟨stop,x⟩)
    (ry : run P origin ny=some ⟨stop,y⟩) (order : nx≤ny) : x=y := by
  obtain ⟨diff,rfl⟩ := Nat.exists_eq_add_of_le order
  rw [ANT.Ch4.AdaptiveDivision.euclid_run_add,rx] at ry
  change run P ⟨stop,x⟩ diff=some ⟨stop,y⟩ at ry
  cases diff with
  | zero => cases ry;rfl
  | succ diff =>
    have no : ∀ k, run P ⟨stop,x⟩ (k+1)=none := by
      intro k
      induction k with
      | zero => change step P ⟨stop,x⟩=none;unfold step;rw [halt]
      | succ k ih => rw [run,ih];rfl
    rw [no] at ry
    contradiction

/-- Any witness read from this machine agrees with every other witness
read from the same input, even when the path certificates use different
fuel bounds. In particular, selecting a mathematically named support
does not introduce additional randomness. -/
theorem machineSupport_unique {n d : ℕ} {entries : Fin n → Fin d → ℤ} {I J : Finset (Fin n)}
    (left : MachineSupport entries I) (right : MachineSupport entries J) : I=J := by
  obtain ⟨u,addr,⟨nu,_,ru,_⟩,pu,su⟩ := left
  obtain ⟨v,ptr,⟨nv,_,rv,_⟩,pv,sv⟩ := right
  have halted : (solverCode 0).getD 39 .halt=.halt := rfl
  have same : u=v := (le_total nu nv).elim (final_le halted ru rv) (fun h => (final_le halted rv ru h).symm)
  subst v
  have eq : addr=ptr := by exact_mod_cast pu.symm.trans pv
  subst ptr
  ext k
  exact (su k).trans (sv k).symm

end AntStatements.Ch15.SEFParityRows
