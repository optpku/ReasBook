/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Definition_11_6_1_DiffieHellmanProblem

/-! The algebraic relation between public discrete logarithms and the Diffie–Hellman answer. -/

@[expose] public section

namespace DiscreteLog

def discreteLogToDiffieHellman {G : Type u} [CommGroup G] (P : DiffieHellmanProblem G)
    (L : ℕ) : G := P.betaKey ^ L

theorem discreteLogToDiffieHellman_apply {G : Type u} [CommGroup G] (P : DiffieHellmanProblem G)
    (L : ℕ) : discreteLogToDiffieHellman P L = P.betaKey ^ L := rfl

theorem diffieHellmanFromLog {G : Type u} [CommGroup G] (P : DiffieHellmanProblem G) (L : ℕ)
    (hL : P.alphaKey = P.gamma ^ L) : IsDiffieHellmanAnswer P (discreteLogToDiffieHellman P L) :=
  ⟨L, hL, rfl⟩

theorem remark_11_6_1_solver_bridge {G : Type u} [CommGroup G] (P : DiffieHellmanPresentation G)
    (L : ℕ) (hL : P.toProblem.alphaKey = P.toProblem.gamma ^ L) :
    discreteLogToDiffieHellman P.toProblem L = DiffieHellmanProblem.present P := by
  sorry

def isCorrectDiscreteLogSolver {G : Type u} [CommGroup G]
    (s : DiffieHellmanProblem G → ℕ) (P : DiffieHellmanProblem G) : Prop :=
  P.alphaKey = P.gamma ^ s P

def diffieHellmanSolverOfDiscreteLog {G : Type u} [CommGroup G]
    (s : DiffieHellmanProblem G → ℕ) (P : DiffieHellmanProblem G) : G :=
  discreteLogToDiffieHellman P (s P)

def isCorrectDiffieHellmanSolver {G : Type u} [CommGroup G]
    (κ : DiffieHellmanProblem G → G) (P : DiffieHellmanProblem G) : Prop :=
  IsDiffieHellmanAnswer P (κ P)

theorem isCorrectDiffieHellmanSolver_of_discreteLog {G : Type u} [CommGroup G]
    (s : DiffieHellmanProblem G → ℕ) (P : DiffieHellmanProblem G)
    (h : isCorrectDiscreteLogSolver s P) :
    isCorrectDiffieHellmanSolver (diffieHellmanSolverOfDiscreteLog s) P :=
  diffieHellmanFromLog P (s P) h

theorem remark_11_6_1_discreteLog_solver_reduces {G : Type u} [CommGroup G]
    (P : DiffieHellmanProblem G) (s : DiffieHellmanProblem G → ℕ)
    (h : isCorrectDiscreteLogSolver s P) :
    isCorrectDiffieHellmanSolver (diffieHellmanSolverOfDiscreteLog s) P :=
  isCorrectDiffieHellmanSolver_of_discreteLog s P h

end DiscreteLog
