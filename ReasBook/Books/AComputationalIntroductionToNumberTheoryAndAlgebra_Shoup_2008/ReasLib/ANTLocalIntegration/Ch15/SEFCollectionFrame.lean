/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFCollectionLayout
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEFCollection
open ANTLocal.IntRAM (Memory)
open ANTLocal.Ch15.SEFProduct
open AntStatements.Ch15.SEFParityRows (entryBit encodeBit)
open CRT.BitRAM (NaturalWord)

def Archived (t y w i j : ℕ) :=
  (exponents t y ≤ j ∧ j<eAddr t y i) ∨ (roots t y ≤ j ∧ j<aAddr t y w i) ∨
    (matrix t y w ≤ j ∧ j<mAddr t y w i)

theorem cell_lt {i l j width : ℕ} (hi : i<l) (hj : j<width) : i*width+j<l*width := by
  have h:=Nat.mul_le_mul_right width (show i+1≤l from hi)
  rw [Nat.add_mul,one_mul] at h;omega

theorem History.frame {t n y w d H m z} (h : History t n y w d H m)
    (frame : ∀ j, Archived t y w H.length j → z j=m j) : History t n y w d H z := by
  refine ⟨h.fits,?_,?_,?_,?_⟩
  · intro i hi;exact (h.root i hi).transport (fun j hj=>frame _ (.inr (.inl (by
      have hh:=cell_lt hi hj;dsimp [aAddr];omega))))
  · intro i hi j hj
    exact (frame _ (.inl (by have hh:=cell_lt hi hj;dsimp [eAddr];omega))).trans (h.value i hi j hj)
  · intro i hi j hj
    have c : j<rowWidth y := by dsimp [rowWidth];omega
    exact (frame _ (.inr (.inr (by have hh:=cell_lt hi c;dsimp [mAddr];omega)))).trans (h.parity i hi j hj)
  · intro i hi j hj
    have c : columns y+j<rowWidth y := by dsimp [rowWidth];omega
    exact (frame _ (.inr (.inr (by have hh:=cell_lt hi c;dsimp [mAddr];omega)))).trans (h.diag i hi j hj)

theorem History.append_root {t n y w d H m} (h : History t n y w d H m) (a : ℕ) (lt : H.length<rowCount y)
    (aw : NaturalWord m (aAddr t y w H.length) w a)
    (row : ∀ j<columns y, m (eAddr t y H.length+j)=(coefficient n y a d j:ℤ))
    (bits : ∀ j<columns y, m (mAddr t y w H.length+j)=encodeBit (entryBit (coefficient n y a d j:ℤ)))
    (diag : ∀ j<rowCount y, m (mAddr t y w H.length+columns y+j)=encodeBit (decide (H.length=j))) :
    History t n y w d (H++[a]) m := by
  have index (i : ℕ) (hi : i<(H++[a]).length) : i<H.length ∨ i=H.length := by simp only [List.length_append,List.length_singleton] at hi;omega
  have same (i : ℕ) (hi : i<H.length) : (H++[a])[i]'(by simp;omega)=H[i] := List.getElem_append_left hi
  have last : (H++[a])[H.length]'(by simp)=a := by simp
  refine ⟨by simp;omega,?_,?_,?_,?_⟩
  · intro i hi
    rcases index i hi with old|rfl
    · rw [same i old];exact h.root i old
    · rw [last];exact aw
  · intro i hi j hc
    rcases index i hi with old|rfl
    · rw [same i old];exact h.value i old j hc
    · rw [last];exact row j hc
  · intro i hi j hc
    rcases index i hi with old|rfl
    · rw [same i old];exact h.parity i old j hc
    · rw [last];exact bits j hc
  · intro i hi j hc
    rcases index i hi with old|rfl
    · exact h.diag i old j hc
    · exact diag j hc

theorem History.afterAttempt {t n y w d H m z} (h : History t n y w d H m) (top : binaryStop w ≤ t)
    (saved : SEFProposal.Saved w y (eAddr t y H.length) m z) : History t n y w d H z := by
  apply h.frame
  intro j mem
  have room : eAddr t y H.length + columns y ≤ roots t y := by
    have hh:=Nat.mul_le_mul_right (columns y) (show H.length+1≤rowCount y+1 by have := h.fits;omega)
    rw [Nat.add_mul,one_mul] at hh;dsimp [eAddr,roots];omega
  have re : t ≤ roots t y := by dsimp [roots,exponents];omega
  have mr : roots t y ≤ matrix t y w := by dsimp [matrix];omega
  rcases mem with je|jr|jm
  · exact saved j (.inr (by dsimp [exponents] at je;omega)) (.inl je.2)
  · exact saved j (.inr (by omega)) (.inr (by change _+columns y ≤ _;omega))
  · exact saved j (.inr (by omega)) (.inr (by change _+columns y ≤ _;omega))

theorem Counters.afterAttempt {t y w i m z f} (c : Counters t y w i m) (top : binaryStop w ≤ f)
    (saved : SEFProposal.Saved w y f m z) : Counters t y w i z := by
  have reg (j : ℕ) (l:202 ≤ j) (u:j<259) := saved j (.inl ⟨l,u⟩) (.inl (by dsimp [binaryStop] at top;omega))
  exact ⟨(reg 202 (by decide) (by decide)).trans c.root,(reg 204 (by decide) (by decide)).trans c.index,
    (reg 205 (by decide) (by decide)).trans c.d,(reg 206 (by decide) (by decide)).trans c.row,
    (reg 207 (by decide) (by decide)).trans c.count⟩

end ANTLocal.Ch15.SEFCollection
