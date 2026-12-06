/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLDescriptorStore
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLControl

/-! Concrete initialization tape shared by the five-field entry and
the collector. The low input ports are provided by the packet allocator. -/
@[expose] public section
namespace ANTLocal.Ch15.SEDLRowPack
open ANTLocal.IntRAM AKS.IntProgram
open ANTLocal.Ch15.SEDLElim.Control

/-- Ports 230–239 hold the five successive address/length pairs. Ports
240–250 contain T,Q,w,zero,S,H,raw,k,table,flags,flags+k+1. -/
def descriptorMath : List Cmd :=
  [cp 245 258,plus 244 233 200,plus 200 233 201,plus 201 231 202,⟨203,.mul,.lit 2,.adr 242⟩,
   put 204 260,⟨205,.mul,.lit 20,.adr 242⟩,offset 205 205 260,plus 205 203 206,plus 206 203 207,
   plus 207 203 208,plus 208 203 209,plus 209 203 210,plus 210 203 211,plus 211 203 212,
   plus 212 203 213,plus 213 203 214,put 218 1,put 219 0]

def rowPairs : List (ℕ × ℕ) :=
  [(232,247),(233,246),(234,248),(235,244),(236,233),(237,200),(238,233),(239,249),
   (243,203),(244,241),(245,242),(247,230),(255,250)]
def jobPairs : List (ℕ × ℕ) :=
  [(205,236),(206,237),(207,244),(208,233),(209,238),(210,239),(211,200),(212,233),
   (213,201),(214,231),(215,241),(216,233)]
def corePairs : List (ℕ × ℕ) :=
  [(227,205),(228,206),(229,207),(230,208),(223,204),(231,242),(232,203),(240,219),(241,218),(242,204),
   (235,210),(236,211),(237,212),(238,213),(239,214),(251,240),(252,241),(253,246)]
def gatePairs : List (ℕ × ℕ) :=
  [(0,244),(1,202),(243,244),(244,200),(245,201),(246,241),(247,230),(248,243),(249,233),(250,231)]
def shifted (n : ℕ) (xs : List (ℕ × ℕ)) := xs.map (fun x=>(n+x.1,x.2))
def descriptorPairs := rowPairs ++ shifted 260 (jobPairs++corePairs) ++ shifted 520 gatePairs
def installDescriptors : Program := tape descriptorMath ++ storePairs descriptorPairs

set_option maxRecDepth 8192

theorem descriptor_length : installDescriptors.length=125 := rfl
theorem descriptor_keys : (descriptorPairs.map Prod.fst).Nodup := by decide
theorem descriptor_range : ∀ x∈descriptorPairs, x.1≤770 ∧ x.2<257 := by decide

end ANTLocal.Ch15.SEDLRowPack
