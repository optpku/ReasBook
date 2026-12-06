/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFCompleteCollection
import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEFCollection
open ANTLocal.IntRAM (Memory)
open ANTLocal.RandomIntRAM
open SEFCheckpoints
open scoped ENNReal
attribute [local instance] Classical.propDecidable

def GoodRows (n y d:ℕ) (H:List ℕ):Prop:=∀a∈H,SEFProduct.acceptPair a d n y
theorem append_good {n y d a:ℕ} {H:List ℕ} (old:GoodRows n y d H) (good:SEFProduct.acceptPair a d n y):GoodRows n y d (H++[a]):=by
  intro b h;simp only [List.mem_append,List.mem_singleton] at h;rcases h with h|rfl;exact old b h;exact good
/-- Fill all remaining rows before taking the next stage at the exit PC.
The terminal continuation can inspect both the archived operands and
the augmented matrix. -/
theorem valid_fixed_law {P : Program} {pc t n y w B d : ℕ} {ref : Memory}
    (env : Inputs P pc t n y w B) (fit : d<2^w)
    [Fintype (fixedGood w n y d)] [Nonempty (fixedGood w n y d)]
    (f : State→ℝ≥0∞) (progress : Progressing P f) (liveValue : ∀s:State,s.status=.running→f s=0)
    (tail : List ℕ→ℝ≥0∞)
    (exit : ∀ H:List ℕ,H.length=rowCount y→GoodRows n y d H→∀s,Holding (done pc) t n y w B d H ref s→potential P f s=tail H) :
    ∀ (k:ℕ) (H:List ℕ), H.length+k=rowCount y → GoodRows n y d H → ∀s,
      Holding (if k=0 then done pc else fixed pc) t n y w B d H ref s →
      potential P f s=remainingMean w n y d tail k H := by
  intro k
  induction k with
  | zero => intro H count good s ready;exact exit H (by omega) good s (by simpa using ready)
  | succ k ih =>
    intro H count old s ready
    have fresh:H.length<rowCount y:=by omega
    change potential P f s=mean (PMF.uniformOfFintype (fixedGood w n y d)) (fun x=>remainingMean w n y d tail k (H++[x.val.val]))
    apply fixed_law H env fit fresh f progress liveValue (fun x=>remainingMean w n y d tail k (H++[x.val])) _ s (by simpa using ready)
    intro x good z ok
    have same : (if H.length+1<rowCount y then fixed pc else done pc)=(if k=0 then done pc else fixed pc) := by
      split_ifs <;>omega
    apply ih (H++[x.val]) (by simp;omega) (append_good old good) z (same ▸ ok)

theorem valid_fixed_time {P : Program} {pc t n y w B d : ℕ} {ref : Memory}
    (env : Inputs P pc t n y w B) (fit : d<2^w) (R:ℝ≥0∞)
    (exit : ∀ H:List ℕ,H.length=rowCount y→GoodRows n y d H→∀s,Holding (done pc) t n y w B d H ref s→potential P clockValue s≤clockValue s+R) :
    ∀ (k:ℕ) (H:List ℕ), H.length+k=rowCount y → GoodRows n y d H → ∀s,
      Holding (if k=0 then done pc else fixed pc) t n y w B d H ref s →
      potential P clockValue s≤clockValue s+(k:ℝ≥0∞)*perRow w n y d+R := by
  intro k
  induction k with
  | zero => intro H count good s ready;simpa using exit H (by omega) good s (by simpa using ready)
  | succ k ih =>
    intro H count old s ready
    have fresh:H.length<rowCount y:=by omega
    have h:=fixed_time H env fit fresh ((k:ℝ≥0∞)*perRow w n y d+R) (ref:=ref) (by
      intro x good z ok
      have same : (if H.length+1<rowCount y then fixed pc else done pc)=(if k=0 then done pc else fixed pc) := by
        split_ifs <;>omega
      simpa [add_assoc] using ih (H++[x.val]) (by simp;omega) (append_good old good) z (same ▸ ok)) s (by simpa using ready)
    calc _ ≤ clockValue s+perRow w n y d+((k:ℝ≥0∞)*perRow w n y d+R) := h
         _ = _ := by rw [Nat.cast_succ,add_mul,one_mul];ac_rfl
end ANTLocal.Ch15.SEFCollection
