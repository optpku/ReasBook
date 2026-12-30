/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FieldsTriple
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LoadedSweep

/-! A whole matrix update reads both indices. The adjacent comparisons
are assembled in full, then one program per dimension chooses the first
violation, emits the continuation bit and writes the resulting matrix. -/
namespace FlatnessBits.SwapLoop
open Conforti96 RationalSweep RationalAdjacent PrintedRun MatrixWrite RestoreSize Polynomial
open SweepCharge (cap)
variable {n : ℕ} (B : RationalBasis n)

def step (xs : Bits) : Option (Bits × Bool × ℕ) := do
  let (U,[],r) ← decode n xs | none
  let (V,t) ← LoadedSweep.run B U n
  let (ys,b,u) ← FieldsTriple.run B V
  return (ys,b,r+t+u)

def loop : ℕ → Bits → Option (Bits × ℕ × ℕ)
  | 0, _ => none
  | m+1, xs => do
    let (ys,again,t) ← step B xs
    if again then
      let (zs,s,u) ← loop m ys
      return (zs,s+1,t+u)
    else return (ys,0,t)

def arith (U : Change n) := LoadedSweep.cost B U n

theorem arith_bound (U : Change n) (g : Polynomial ℕ) (hg : SweepCharge.Bounds g) :
    arith B U ≤ cap g B.encodingSize (WordPrinted.debit B U) :=
  SweepCharge.combine g _ (LoadedSweep.bound B U g hg n)
    (Nat.zero_le (cap g B.encodingSize (WordAdjacent.cost B (sweep B U n))))

theorem last (U : Change n) (h : pick B (sweep B U n) = none) :
    step B (enc U) = some (enc (sweep B U n),false,
      readCost U + arith B U + FieldsTriple.cost B (sweep B U n)) := by
  simp only [step,(read_cost U).1,LoadedSweep.execution,FieldsTriple.stopped _ _ h,
    Option.bind_eq_bind,Option.bind_some,Option.pure_def,arith]

theorem next (U : Change n) (i : Fin (n-1)) (h : pick B (sweep B U n) = some i) :
    step B (enc U) = some (enc (interchange (sweep B U n) i),true,
      readCost U + arith B U + FieldsTriple.cost B (sweep B U n)) := by
  simp only [step,(read_cost U).1,LoadedSweep.execution,FieldsTriple.exchanged _ _ _ h,
    Option.bind_eq_bind,Option.bind_some,Option.pure_def,arith]

def overhead (l w : ℕ) (p : Polynomial ℕ) := 4*w + p.eval (l+w)

theorem simulate (g : Polynomial ℕ) (hg₀ : SweepCharge.Bounds g) (p : Polynomial ℕ) (hp' : ∀ V : Change n,
    FieldsTriple.cost B V ≤ p.eval (B.encodingSize + matrixSize V)) (w : ℕ) (size : ∀ (V : Change n) (hv : IsUnit V.det),
    phi B V ≤ phi B 1 → basis_reduction_condition_i (B.basisAfterUnimodular V hv) →
      matrixSize V ≤ w)
    (m : ℕ) (U : Change n) (hu : IsUnit U.det) (hp : phi B U ≤ phi B 1)
    (hs : matrixSize U ≤ w) {W : Change n} {s : ℕ}
    (he : PrintedRun.loop B m U = some (W,s)) :
    ∃ t, loop B m (enc U) = some (enc W,s,t) ∧ (enc W).length < t ∧
      t ≤ cap g B.encodingSize (WordPrinted.total B m U) + m * overhead B.encodingSize w p := by
  induction m generalizing U s with
  | zero => simp [PrintedRun.loop] at he
  | succ m ih =>
    obtain ⟨hv,hg,hc⟩ := complete B U hu
    have hv' : phi B (sweep B U n) ≤ phi B 1 := by
      rwa [← invariant B U _ hu hv hg]
    have hsize := size _ hv hv' hc
    have hr := (read_cost U).2
    rw [MatrixWrite.length] at hr
    have hout := (hp' (sweep B U n)).trans (evalMono p (Nat.add_le_add_left hsize B.encodingSize))
    have ha := arith_bound B U g hg₀
    rw [PrintedRun.loop] at he
    rw [WordPrinted.total,Nat.succ_mul m]
    cases h : pick B (sweep B U n) with
    | none =>
      have e : (sweep B U n,0) = (W,s) := by simpa [h] using he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      refine ⟨readCost U + arith B U + FieldsTriple.cost B (sweep B U n),by rw [loop,last B U h]; rfl,?_,?_⟩
      · exact (FieldsTriple.longer _ _ h).trans_le (Nat.le_add_left _ _)
      · simp only [Nat.add_zero,overhead]
        omega
    | some i =>
      let V := interchange (sweep B U n) i
      cases hrun : PrintedRun.loop B m V with
      | none => unfold V at hrun; simp [h,hrun] at he
      | some r =>
        obtain ⟨Z,k⟩ := r
        have e : (Z,k+1) = (W,s) := by
          unfold V at hrun
          simpa [h,hrun] using he
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        obtain ⟨ht,hd⟩ := (PrintedRun.step B U hu i h).progress
        have hV : matrixSize V ≤ w := by
          unfold V
          rwa [WordPrintedLimit.swap_size]
        obtain ⟨t,ht',hl,hb⟩ := ih V ht (by unfold V; omega) hV hrun
        have hsum := SweepCharge.cap_add g B.encodingSize (WordPrinted.debit B U) (WordPrinted.total B m V)
        refine ⟨readCost U + arith B U + FieldsTriple.cost B (sweep B U n) + t,?_,
          hl.trans_le (Nat.le_add_left _ _),?_⟩
        · unfold V at ht'
          simp [loop,next B U i h,ht']
        · dsimp only
          unfold V overhead at *
          omega

end FlatnessBits.SwapLoop
