/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.SourceDiscreteLog
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace AntStatements.Ch11
attribute [local instance] Classical.propDecidable

structure SourceFloydState (G : Type*) (q : ℕ) where
  index : ℕ
  slowExponent : ZMod q
  fastExponent : ZMod q
  slow : G
  fast : G

def sourceFloydMap {G : Type*} [CommGroup G] {q : ℕ} (γ α : G) (F : G → ZMod q) (b : G) : G :=
  b * α * γ ^ (F b).val

def sourceFloydAdvance {G : Type*} [CommGroup G] {q : ℕ}
    (γ α : G) (F : G → ZMod q) (a : ZMod q × G) : ZMod q × G :=
  (a.1 + F a.2, sourceFloydMap γ α F a.2)

def sourceFloydInitial {G : Type*} [CommGroup G] {q : ℕ}
    (γ α : G) (F : G → ZMod q) : SourceFloydState G q :=
  ⟨1,0,F α,α,sourceFloydMap γ α F α⟩

def sourceFloydStep {G : Type*} [CommGroup G] {q : ℕ}
    (γ α : G) (F : G → ZMod q) (a : SourceFloydState G q) : SourceFloydState G q :=
  let s := sourceFloydAdvance γ α F (a.slowExponent,a.slow)
  let t := sourceFloydAdvance γ α F (sourceFloydAdvance γ α F (a.fastExponent,a.fast))
  ⟨a.index+1,s.1,t.1,s.2,t.2⟩

def sourceFloydStateAt {G : Type*} [CommGroup G] {q : ℕ}
    (γ α : G) (F : G → ZMod q) (n : ℕ) : SourceFloydState G q :=
  (sourceFloydStep γ α F)^[n] (sourceFloydInitial γ α F)

end AntStatements.Ch11
