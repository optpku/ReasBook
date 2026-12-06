/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLPacketGeometry
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLPackedRow
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLArchivedRow
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEDLPacket
open SEDLElim SEDLRowPack SEDLTrialMachine

/-- The high workspace starts beyond the arithmetic banks. -/
theorem Geometry.table_layout (l : Geometry) (y : ℕ) (hi : stop l.w ≤ l.T) :
    TableLayout l.w (l.k+1) (l.k+2) l.tab l.flags (l.bound y) := by
  constructor
  · unfold Geometry.w;omega
  · change stop l.w ≤ l.tab
    apply hi.trans
    dsimp [Geometry.tab,Geometry.r,Geometry.H,Geometry.S,Geometry.zero,Geometry.Q];omega
  · dsimp [beyond,Geometry.flags];rw [Nat.mul_assoc]
  · dsimp [Geometry.bound,Geometry.finish];omega

theorem Geometry.row_layout (l : Geometry) (y i : ℕ) (hi : stop l.w ≤ l.T) (index : i<l.k+1) :
    RowLayout (l.bound y) l.k l.w l.r (rowBase l.tab l.w (l.k+2) i) (l.flags+i)
      l.Q l.S (l.S+l.s) l.s l.s := by
  have table:=l.table_layout y hi
  have end_:=start_room table index
  have span : (l.k+2)*(2*l.w)=l.k*(2*l.w)+2*l.w+2*l.w := by ring
  have h0 : 259 ≤ l.T := by unfold stop at hi;omega
  have h1 : l.r+l.k=l.tab := rfl
  have h2 : l.tab ≤ rowBase l.tab l.w (l.k+2) i := Nat.le_add_right _ _
  have h3 : 2*(l.w+1)+1 ≤ l.T := by unfold stop at hi;omega
  have hf := table.endFlags
  have hr : l.S+l.s+l.s ≤ l.r := by dsimp [Geometry.r,Geometry.H];omega
  have hq : l.Q+l.w ≤ l.S := Nat.le_add_right _ _
  have start : l.T ≤ l.Q := Nat.le_add_right _ _
  rw [span] at end_
  constructor <;> (first | exact .inl (by omega) | exact .inr (by omega) | (repeat' constructor <;> omega))

theorem Geometry.external (l : Geometry) (hi : stop l.w ≤ l.T) :
    External l.w l.H l.k l.r l.tab l.Q l.S (l.S+l.s) l.s l.s := by
  have A : l.T ≤ l.Q := Nat.le_add_right ..
  have B : l.Q+l.w ≤ l.S := Nat.le_add_right ..
  have C : l.S+l.s+l.s ≤ l.H := Nat.le_add_right ..
  have D : l.H+771=l.r := rfl
  exact ⟨by omega,.inl (by omega),le_rfl,⟨by omega,.inl (by omega)⟩,⟨by omega,.inl (by omega)⟩,⟨by omega,.inl (by omega)⟩⟩

theorem Geometry.read_room (l : Geometry) (y i : ℕ) (small : i < l.k) :
    l.tab+i*(2*l.w)+(l.k+1)*((l.k+2)*(2*l.w))+l.w ≤ l.bound y := by
  have h := Nat.mul_le_mul_right (2*l.w) (Nat.le_of_lt small)
  have cap : i*(2*l.w)+l.w ≤ (l.k+2)*(2*l.w) := by rw [Nat.add_mul];omega
  have count := Nat.mul_assoc (l.k+1) (l.k+2) (2*l.w)
  dsimp [Geometry.bound,Geometry.finish,Geometry.flags]
  omega

/-- All addresses are cubic in the input archive and the decoded cutoff; this
form composes with the unary decoder's bound for every elapsed prefix. -/
theorem Geometry.cap_polynomial (l : Geometry) (y : ℕ) (vk : l.v ≤ l.T) (sk : l.s ≤ l.T) (kk : l.k ≤ y+1) :
    l.bound y ≤ 2048*(l.T+y+1)^3 := by
  let X:=l.T+y+1
  have pos : 1 ≤ X := Nat.succ_pos _
  have k : l.k ≤ X := by dsimp [X];omega
  have t : l.T ≤ X := by dsimp [X];omega
  have yy : y ≤ X := by dsimp [X];omega
  have v := vk.trans t
  have s := sk.trans t
  have w : l.w ≤ 2*X := by dsimp [Geometry.w];omega
  have tab : l.tab ≤ 800*X := by
    dsimp [Geometry.tab,Geometry.r,Geometry.H,Geometry.S,Geometry.zero,Geometry.Q];omega
  have prod:=Nat.mul_le_mul (Nat.mul_le_mul (show l.k+1 ≤ 2*X by omega) (show l.k+2 ≤ 3*X by omega))
    (Nat.mul_le_mul_left 2 w)
  have cub : X ≤ X^3 := by
    have sq:=Nat.mul_le_mul_left X pos
    have cb:=Nat.mul_le_mul_left (X*X) pos
    nlinarith
  have extra:=Nat.mul_le_mul (show l.k+2 ≤ 3*X by omega) (Nat.mul_le_mul_left 2 w)
  have scale:=Nat.mul_le_mul_left (X*X) pos
  change l.finish+(l.k+2)*(2*l.w)+l.T+2*y ≤ 2048*X^3
  dsimp [Geometry.finish,Geometry.flags];nlinarith

end ANTLocal.Ch15.SEDLPacket
