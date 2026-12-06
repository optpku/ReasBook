/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.AgendaLayout
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.CantorZassenhaus.Agenda
open Polynomial ANTLocal.Computation EDFMachine Berlekamp Berlekamp.Handoff Berlekamp.SfdTransfer

def Durable (i : ℕ) : Prop := i%2=1 ∧ (149 < i ∧ i < 171 ∨ 181 < i)
theorem Regs.frame {F : Type*} {s z : State F} {w q nbs todo h a nh na : ℕ}
    (p : Regs s w q nbs todo h a nh na) (keep : ∀ i,Durable i → z.naturals i=s.naturals i) :
    Regs z w q nbs todo h a nh na := by
  rcases p with ⟨w,q,b,t,h,a,x,y,n,m⟩
  constructor <;> first
    | exact (keep _ (by unfold Durable;decide)).trans w
    | exact (keep _ (by unfold Durable;decide)).trans q
    | exact (keep _ (by unfold Durable;decide)).trans b
    | exact (keep _ (by unfold Durable;decide)).trans t
    | exact (keep _ (by unfold Durable;decide)).trans h
    | exact (keep _ (by unfold Durable;decide)).trans a
    | exact (keep _ (by unfold Durable;decide)).trans x
    | exact (keep _ (by unfold Durable;decide)).trans y
    | exact (keep _ (by unfold Durable;decide)).trans n
    | exact (keep _ (by unfold Durable;decide)).trans m

private theorem durable_high {j : ℕ} (odd : j%2=1) (big : 181 < j) : Durable j := ⟨odd,.inr big⟩

theorem Layers.frame {F : Type*} [Field F] {s z : State F} {w h a : ℕ}
    {book rest ys : List (F[X]×ℕ)}
    (l : Layers s w h a book rest ys) (win : Windows w h a rest ys)
    (nr : ∀ i,Durable i → z.naturals i=s.naturals i)
    (fr : ∀ i,z.fields (2*i+1)=s.fields (2*i+1)) : Layers z w h a book rest ys := by
  have fields (j : ℕ) (odd : j%2=1) : z.fields j=s.fields j := by simpa only [show 2*(j/2)+1=j by omega] using fr (j/2)
  have hs:=win.oddH;have ha:=win.oddA;have hb:=win.hbase
  unfold bandsH at hb
  refine ⟨?_,?_,Tables.move l.bands ?_ ?_,Tables.move l.output ?_ ?_⟩
  · intro i hi
    exact (nr _ (by apply durable_high <;> unfold Tag.heldH archiveNat <;> omega)).trans (l.bookH i hi)
  · intro i hi
    exact (fields _ (by unfold Tag.heldA;omega)).trans (l.bookA i hi)
  · intro i hi;exact nr _ (durable_high (by omega) (by omega))
  · intro i hi;exact fields _ (by omega)
  · intro i hi;exact nr _ (by apply durable_high <;> unfold yieldH <;> omega)
  · intro i hi;exact fields _ (by unfold yieldA;omega)

theorem Layers.append {F : Type*} [Field F] {s z : State F} {w h a : ℕ}
    {book rest ys more : List (F[X]×ℕ)}
    (l : Layers s w h a book rest ys) (win : Windows w h a rest ys) (wp : 0<w) (count : book.length≤w)
    (fit : (blockData ys).length+(blockData more).length≤2*w)
    (nr : ∀ i,i%2=0 ∨ 149 < i → (∀ j<(blockHeaders more).length,i≠yieldH w+2*(blockHeaders ys).length+2*j) →
      z.naturals i=s.naturals i)
    (fr : ∀ i,(∀ j<(blockData more).length,i≠yieldA w+2*(blockData ys).length+2*j) →
      z.fields i=s.fields i)
    (copied : Tables z (yieldH w+2*(blockHeaders ys).length) (yieldA w+2*(blockData ys).length)
      (blockHeaders more) (blockData more)) : Layers z w h a book rest (ys++more) := by
  have hn:=win.hend;have ha:=win.aend;have base:=win.hbase;have far:=book_above w wp
  unfold bandsH at hn base
  unfold bandsA at ha
  unfold yieldA at far
  have b (i) (hi : i<(blockHeaders rest).length) : (h+2*i)%2=0 ∨ 149 < h+2*i := .inr (by omega)
  have tail:=Tables.move l.bands (fun i hi=>nr _ (b i hi) (by unfold yieldH;omega))
    (fun i hi=>fr _ (by unfold yieldA;omega))
  have old:=Tables.move l.output (fun i hi=>nr _ (.inr (by unfold yieldH;omega)) (by omega))
    (fun i hi=>fr _ (by omega))
  refine ⟨?_,?_,tail,?_⟩
  · intro i hi
    exact (nr _ (.inr (by unfold Tag.heldH archiveNat;omega)) (by unfold yieldH Tag.heldH archiveNat;omega)).trans (l.bookH i hi)
  · intro i hi
    exact (fr _ (by unfold yieldA;omega)).trans (l.bookA i hi)
  · simpa only [blockHeaders,blockData,List.map_append,List.flatten_append] using Tables.join old copied

theorem Windows.drop {F : Type*} [Field F] {w h a : ℕ} {g : F[X]} {k : ℕ} {rest ys more : List (F[X]×ℕ)}
    (win : Windows w h a ((g,k)::rest) ys) (nfit : (blockHeaders (ys++more)).length≤2*w)
    (sfit : (blockData (ys++more)).length≤2*w) : Windows w (h+4) (a+2*(g.natDegree+1)) rest (ys++more) := by
  obtain ⟨oh,oa,hb,hn,ab,an,_,_⟩:=win
  change h+2*((blockHeaders rest).length+1+1) ≤ _ at hn
  change a+2*(polynomialCoefficients g++blockData rest).length ≤ _ at an
  rw [List.length_append,show (polynomialCoefficients g).length=g.natDegree+1 by simp [polynomialCoefficients]] at an
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,nfit,sfit⟩
end ANTLocal.Ch20.CantorZassenhaus.Agenda
