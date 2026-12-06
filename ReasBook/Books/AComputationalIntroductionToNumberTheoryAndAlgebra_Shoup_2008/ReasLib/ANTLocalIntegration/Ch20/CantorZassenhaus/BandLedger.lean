/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.AgendaFrame
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.CantorZassenhaus.Agenda
open Polynomial ANTLocal.Computation EDFMachine Berlekamp Berlekamp.Handoff Berlekamp.SfdTransfer

structure MathState {F : Type*} [Field F] (R : F[X]) (todo ys : List (F[X]×ℕ)) : Prop where
  pending : ∀ b∈todo,Band b.1 b.2
  certified : ∀ p∈ys,p.1.Monic ∧ Irreducible p.1 ∧ p.2=1
  reconstruct : (ys.map Prod.fst).prod*(todo.map Prod.fst).prod=R

theorem MathState.degree {F : Type*} [Field F] {R : F[X]} {todo ys : List (F[X]×ℕ)} (s : MathState R todo ys) :
    RadicalProduct.degSum (ys.map Prod.fst)+RadicalProduct.degSum (todo.map Prod.fst)=R.natDegree ∧
    (blockHeaders ys).length≤2*(RadicalProduct.degSum (ys.map Prod.fst)) ∧
    (blockData ys).length≤2*(RadicalProduct.degSum (ys.map Prod.fst)) := by
  let ps:=ys.map Prod.fst
  have prime (p) (hp:p∈ps) : p.Monic ∧ Irreducible p := by
    obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp
    exact ⟨(s.certified q hq).1,(s.certified q hq).2.1⟩
  obtain ⟨monY,yDeg,ylen,ybytes⟩:=Tag.prime_dimensions ps prime
  obtain ⟨monT,tDeg,_,_⟩:=band_dimensions todo s.pending
  have sum:=congrArg Polynomial.natDegree s.reconstruct
  rw [natDegree_mul monY.ne_zero monT.ne_zero,yDeg,tDeg] at sum
  have length : (blockData ys).length=RadicalProduct.widthSum ps := by
    simpa only [blockData,ps,List.map_map,Function.comp_def] using Tag.width_eq ps
  rw [length,Tag.length_headers]
  exact ⟨sum,Nat.mul_le_mul_left 2 (by simpa only [ps,List.length_map] using ylen),ybytes⟩

theorem MathState.finish {F : Type*} [Field F] {R : F[X]} {ys : List (F[X]×ℕ)}
    (s : MathState R [] ys) (sr : Squarefree R) :
    (ys.map Prod.fst).prod=R ∧ (∀ p∈ys.map Prod.fst,p.Monic ∧ Irreducible p) ∧
      (ys.map Prod.fst).Nodup := by
  have prod : (ys.map Prod.fst).prod=R := by simpa using s.reconstruct
  have good (p) (hp:p∈ys.map Prod.fst) : p.Monic ∧ Irreducible p := by
    obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hp
    exact ⟨(s.certified b hb).1,(s.certified b hb).2.1⟩
  exact ⟨prod,good,collected_nodup _ sr prod good⟩

theorem MathState.advance {F : Type*} [Field F] {R g : F[X]} {k : ℕ} {rest ys more : List (F[X]×ℕ)}
    (valid : MathState R ((g,k)::rest) ys)
    (got : ∀ z∈more,z.1.Monic ∧ Irreducible z.1 ∧ z.1.natDegree=k ∧ z.2=1)
    (prod : (more.map Prod.fst).prod=g) : MathState R rest (ys++more) := by
  refine ⟨fun b hb=>valid.pending b (List.mem_cons_of_mem _ hb),?_,?_⟩
  · intro y hy
    rcases List.mem_append.mp hy with old|new
    · exact valid.certified _ old
    · exact ⟨(got _ new).1,(got _ new).2.1,(got _ new).2.2.2⟩
  · simpa only [List.map_append,List.prod_append,prod,mul_assoc,List.map_cons,List.prod_cons] using
      (show (ys.map Prod.fst).prod*(g*(rest.map Prod.fst).prod)=R from valid.reconstruct)

theorem MathState.sizes {F : Type*} [Field F] {R : F[X]} {todo ys : List (F[X]×ℕ)} (m : MathState R todo ys)
    {w : ℕ} (cap : R.natDegree≤w) :
    (blockHeaders ys).length≤2*w ∧ (blockData ys).length≤2*w ∧
      (blockHeaders todo).length≤2*w ∧ (blockData todo).length≤2*w := by
  obtain ⟨sum,heads,data⟩:=m.degree
  obtain ⟨_,rel,n,bytes⟩:=band_dimensions todo m.pending
  refine ⟨by omega,by omega,?_,by omega⟩
  rw [Tag.length_headers];omega

end ANTLocal.Ch20.CantorZassenhaus.Agenda
