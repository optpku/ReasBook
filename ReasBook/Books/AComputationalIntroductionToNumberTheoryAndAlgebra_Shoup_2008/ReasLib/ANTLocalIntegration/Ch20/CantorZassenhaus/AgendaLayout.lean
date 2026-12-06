/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.BandTables
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.BandInput
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.CantorZassenhaus
open Polynomial ANTLocal.Computation EDFMachine Berlekamp Berlekamp.Handoff Berlekamp.SfdTransfer
namespace Agenda

def bandsH (w : ℕ) := 8193+64*w
def bandsA (w : ℕ) := 300*w+1
def yieldH (w : ℕ) := 8193+80*w
def yieldA (w : ℕ) := 320*w+1
def capacity (C d : ℕ) := 2*((8*C+400000)*(d+1))

structure Regs {F : Type*} (s : State F) (w q nbs todo h a nh na : ℕ) : Prop where
  width : s.naturals wWord=w
  card : s.naturals qWord=q
  bookCount : s.naturals blocksWord=nbs
  count : s.naturals todoWord=todo
  readH : s.naturals bandH=h
  readA : s.naturals bandA=a
  writeH : s.naturals outputH=yieldH w+2*nh
  writeA : s.naturals outputA=yieldA w+2*na
  words : s.naturals outWords=nh
  cells : s.naturals outCells=na

/-- The saved squarefree table has stride four, while degree bands and the
accumulated output have stride two. Their occupied intervals are disjoint. -/
structure Layers {F : Type*} [Field F] (s : State F) (w h a : ℕ) (book todo ys : List (F[X]×ℕ)) : Prop where
  bookH : ∀ i,i<2*book.length → s.naturals (Tag.heldH w+4*i)=(blockHeaders book)[i]?.getD 0
  bookA : ∀ i,i<(blockData book).length → s.fields (Tag.heldA w+4*i)=(blockData book)[i]?.getD 0
  bands : Tables s h a (blockHeaders todo) (blockData todo)
  output : Tables s (yieldH w) (yieldA w) (blockHeaders ys) (blockData ys)

structure Windows {F : Type*} [Field F] (w h a : ℕ) (todo ys : List (F[X]×ℕ)) : Prop where
  oddH : h%2=1
  oddA : a%2=1
  hbase : bandsH w≤h
  hend : h+2*(blockHeaders todo).length ≤ bandsH w+4*w
  abase : bandsA w≤a
  aend : a+2*(blockData todo).length ≤ bandsA w+4*w
  yhead : (blockHeaders ys).length≤2*w
  ydata : (blockData ys).length≤2*w

theorem Tables.move {F : Type*} [Field F] {s z : State F} {h a : ℕ} {hs : List ℕ} {fs : List F}
    (t : Tables s h a hs fs)
    (n : ∀ i, i<hs.length → z.naturals (h+2*i)=s.naturals (h+2*i))
    (f : ∀ i, i<fs.length → z.fields (a+2*i)=s.fields (a+2*i)) : Tables z h a hs fs :=
  ⟨fun i hi => (n i hi).trans (t.words i hi),fun i hi => (f i hi).trans (t.fields i hi)⟩

theorem Tables.drop {F : Type*} [Field F] {s : State F} {h a : ℕ} {g : F[X]} {k : ℕ} {rest : List (F[X]×ℕ)}
    (t : Tables s h a (blockHeaders ((g,k)::rest)) (blockData ((g,k)::rest))) :
    Tables s (h+4) (a+2*(g.natDegree+1)) (blockHeaders rest) (blockData rest) := by
  have hd : blockHeaders ((g,k)::rest)=(g.natDegree+1)::k::blockHeaders rest:=rfl
  have fd : blockData ((g,k)::rest)=polynomialCoefficients g++blockData rest:=rfl
  have l:(polynomialCoefficients g).length=g.natDegree+1:=by simp [polynomialCoefficients]
  constructor
  · intro i hi
    have rd:=t.words (2+i) (by rw [hd];simp only [List.length_cons];omega)
    rw [hd,show 2+i=i+2 by omega,List.getElem?_cons_succ,List.getElem?_cons_succ] at rd
    exact (show h+4+2*i=h+2*(i+2) by omega) ▸ rd
  · intro i hi
    have rd:=t.fields (g.natDegree+1+i) (by rw [fd,List.length_append,l];omega)
    rw [fd,List.getElem?_append_right (by omega),l,Nat.add_sub_cancel_left] at rd
    exact (show a+2*(g.natDegree+1)+2*i=a+2*(g.natDegree+1+i) by omega) ▸ rd

theorem Tables.head {F : Type*} [Field F] {s : State F} {h a : ℕ} {g : F[X]} {k : ℕ} {rest : List (F[X]×ℕ)}
    (t : Tables s h a (blockHeaders ((g,k)::rest)) (blockData ((g,k)::rest))) :
    s.naturals h=g.natDegree+1 ∧ s.naturals (h+2)=k ∧
      ∀ i,i<g.natDegree+1 → s.fields (a+2*i)=g.coeff i := by
  have hd : blockHeaders ((g,k)::rest)=(g.natDegree+1)::k::blockHeaders rest:=rfl
  have fd : blockData ((g,k)::rest)=polynomialCoefficients g++blockData rest:=rfl
  refine ⟨by simpa [hd] using t.words 0 (by simp [hd]),by simpa [hd] using t.words 1 (by simp [hd]),?_⟩
  intro i hi
  have small : i<(polynomialCoefficients g).length:=by simpa [polynomialCoefficients] using hi
  have val:=t.fields i (by rw [fd,List.length_append];omega)
  rw [fd,List.getElem?_append_left small] at val
  simpa only [polynomialCoefficients,List.getElem?_ofFn,dif_pos hi,Option.getD_some] using val

theorem Tables.join {F : Type*} [Field F] {s : State F} {h a : ℕ} {ha hb : List ℕ} {fa fb : List F}
    (l : Tables s h a ha fa) (r : Tables s (h+2*ha.length) (a+2*fa.length) hb fb) :
    Tables s h a (ha++hb) (fa++fb) := by
  constructor
  · intro i hi
    by_cases small:i<ha.length
    · rw [List.getElem?_append_left small];exact l.words i small
    · rw [List.getElem?_append_right (by omega)]
      have j:=r.words (i-ha.length) (by simp only [List.length_append] at hi;omega)
      rwa [show h+2*ha.length+2*(i-ha.length)=h+2*i by omega] at j
  · intro i hi
    by_cases small:i<fa.length
    · rw [List.getElem?_append_left small];exact l.fields i small
    · rw [List.getElem?_append_right (by omega)]
      have j:=r.fields (i-fa.length) (by simp only [List.length_append] at hi;omega)
      rwa [show a+2*fa.length+2*(i-fa.length)=a+2*i by omega] at j

theorem field_room (C D a : ℕ) (fit : a≤304*(D+1)+1) :
    a+2*operandLimit (D+1)+1 ≤ capacity C D := by
  unfold operandLimit capacity
  nlinarith [Nat.zero_le (C*(D+1)), Nat.mul_le_mul_left (D+1) (show 1≤D+1 by omega)]

theorem book_above (w : ℕ) (positive : 0<w) : yieldA w+4*w<Tag.heldA w := by
  unfold yieldA Tag.heldA archiveField
  omega

end Agenda
end ANTLocal.Ch20.CantorZassenhaus
