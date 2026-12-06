/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLRowLoop
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEDLElim
open AKS.IntProgram.Cyclic CRT.BitRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety
def bank (w j:ℕ):ℕ:=260+j*w
def envelope (w:ℕ) :=1000+200*w
def stopAt (w:ℕ) := 5265+1000*w

def rowBase (table w ncols i:ℕ):ℕ :=table+i*(ncols*(2*w))
def beyond (table w ncols nr:ℕ):ℕ :=table+nr*(ncols*(2*w))

private theorem blockApart {a b w len:ℕ} (idx:j<len) (away:a+len≤b ∨ b+2*w≤a):
    Outside (a+j) b (2*w) := by rcases away with h|h <;> unfold Outside <;> omega

private theorem coreGeometry {x y w B:ℕ}
    (wp:1≤w) (big:259≤x ∧ 259≤y) (fits:x+w≤B ∧ y+2*w≤B)
    (t1:x+w≤bank w 16 ∨ bank w 16+2*w≤x)
    (t2:y+2*w≤bank w 16 ∨ bank w 16+2*w≤y)
    (bound:stopAt w≤B):
    CoefficientLayout x y (bank w 14) (bank w 16) (bank w 4) w (envelope w) (stopAt w) B := by
  unfold bank envelope stopAt at *
  refine ⟨⟨⟨big.1,big.2,by omega,fits.1,fits.2,by omega,t1,t2⟩,by omega,by omega,Or.inl (by omega)⟩,
    ⟨by omega,by omega⟩,⟨by omega,by omega⟩,⟨by omega,by omega⟩,
    ⟨by omega,by omega,by omega,Or.inr (by omega),Or.inl (by omega)⟩,Or.inl (by omega),wp,by omega,by omega,by omega⟩

private theorem withinRow {r cols w i:ℕ} (hi:i<cols) :
    colAddr r w i + 2*w ≤ r+cols*(2*w) := by
  have m:=Nat.mul_le_mul_right (2*w) (show i+1≤cols by omega)
  rw [Nat.succ_mul i] at m
  unfold colAddr
  omega

theorem realRowGeometry {w L B cols row pr c:ℕ}
    (wp:1≤w) (lim:L=stopAt w) (hB:L≤B) (pos:c<cols)
    (high:L≤row ∧ L≤pr)
    (fits:row+cols*(2*w)≤B ∧ pr+cols*(2*w)≤B ∧ cols≤B)
    (distinct:row+cols*(2*w)≤pr ∨ pr+cols*(2*w)≤row) :
    RowGeometry (colAddr pr w c) row (bank w 12) pr (bank w 14) (bank w 16) (bank w 4)
      w (envelope w) (stopAt w) B cols := by
  subst L
  have sep:bank w 16+2*w≤stopAt w:=by unfold bank stopAt;omega
  have nroom:bank w 12+w≤bank w 16:=by unfold bank;omega
  have nout:bank w 12+w≤bank w 14:=by unfold bank;omega
  have rm:bank w 4+w≤bank w 12:=by unfold bank;omega
  have outtmp:bank w 14+2*w≤bank w 16:=by unfold bank;omega
  have posT:259≤bank w 4:=by unfold bank;omega
  have getP:=withinRow (r:=pr) (w:=w) pos
  have ppos:pr≤colAddr pr w c:=Nat.le_add_right _ _
  have separateP : colAddr pr w c+w≤row ∨ row+cols*(2*w)≤colAddr pr w c:=by rcases distinct with h|h <;> omega
  have cf (i:ℕ) (hi:i<cols) :
      CellGeometry (colAddr pr w c) (colAddr row w i) (bank w 12) (colAddr pr w i)
        (bank w 14) (bank w 16) (bank w 4) w (envelope w) (stopAt w) B := by
    have pa:=withinRow (r:=pr) (w:=w) hi
    have ra:=withinRow (r:=row) (w:=w) hi
    have ylo:pr≤colAddr pr w i:=Nat.le_add_right _ _
    have xlo:row≤colAddr row w i:=Nat.le_add_right _ _
    refine ⟨coreGeometry wp ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ (.inr (by omega)) (.inr (by omega)) hB,
      coreGeometry wp ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ (.inl nroom) (.inr (by omega)) hB,
      by omega,by omega,.inr (by omega),?_,?_,?_,?_⟩
    · intro j hj
      exact ⟨.inr (by omega),.inl (by omega),.inl (by omega)⟩
    · intro j hj;exact .inr (by omega)
    · intro j hj;exact ⟨.inl (by omega),.inl (by omega)⟩
    · intro j hj;exact .inr (by omega)
  refine ⟨cf,⟨by omega,by omega,by omega,by omega,by omega,by omega,posT⟩,⟨fits.2.2,fits.1,fits.2.1⟩,?_,?_,?_⟩
  · intro j hj
    refine ⟨⟨?_,Or.inr (by omega),Or.inr (by omega)⟩,
      ⟨Or.inl (by omega),Or.inl (by omega),Or.inl (by omega)⟩,
      ⟨Or.inl (by omega),Or.inl (by omega),Or.inl (by omega)⟩⟩
    rcases separateP with h|h
    · exact .inl (by omega)
    · exact .inr (by omega)
  · intro i hi j hj
    have r:=withinRow (r:=pr) (w:=w) hi
    have ylo:pr≤colAddr pr w i:=Nat.le_add_right _ _
    refine ⟨?_,Or.inr (by omega),Or.inr (by omega)⟩
    rcases distinct with h|h
    · exact .inr (by omega)
    · exact .inl (by omega)
  · intro i hi j hj
    have xlo:row≤colAddr row w i:=Nat.le_add_right _ _
    exact ⟨.inr (by omega),.inr (by omega)⟩

end ANTLocal.Ch15.SEDLElim
