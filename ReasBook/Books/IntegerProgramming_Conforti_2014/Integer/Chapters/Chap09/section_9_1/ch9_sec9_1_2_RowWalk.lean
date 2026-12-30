/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RowCursor
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FirstFlag

/-! Advance a running unary address on the actual system bits. The
cursor and final first-true search are finite machine executions. The
host calls each row program, and collects the resulting bits. -/
namespace FlatnessBits.RowWalk
open RowAccess Polynomial
abbrev Test := Bits → Option (Bool × ℕ)

def collect (test : Test) : ℕ → Bits → Option (Bits × ℕ)
  | 0,_ => some ([],0)
  | m+1,xs => do
    let (flag,t) ← test xs
    let (ys,u) ← RowCursor.advance xs
    let (tail,v) ← collect test m ys
    return (flag::tail,t+u+v)

def scan (test : Test) (m : ℕ) (xs : Bits) : Option (Option (Fin m) × ℕ) := do
  let (ys,t) ← RowCursor.start xs
  let (flags,u) ← collect test m ys
  let (bs,v) ← RoutedValues.compute FirstFlag.routine flags
  return (FirstFlag.decode m bs,t+u+v)

theorem collect_spec (test : Test) (xs : Bits) (k : ℕ) {m : ℕ} (start : ℕ)
    (f : Fin m → Bool) (hlen : start + m ≤ xs.length)
    (h : ∀ i : Fin m, ∃ t, test (indexed (start+i.val) xs) = some (f i, t) ∧ t ≤ k) :
    ∃ t, collect test m (indexed start xs) = some (List.ofFn f,t) ∧
      t ≤ m*(k+6*xs.length+6) := by
  induction m generalizing start with
  | zero => exact ⟨0,by simp [collect],Nat.zero_le _⟩
  | succ m ih =>
    obtain ⟨t,ht,hb⟩ := h 0
    simp only [Fin.val_zero,Nat.add_zero] at ht
    obtain ⟨u,hu,hc⟩ := RowCursor.advance_spec start xs
    have htail (i : Fin m) : ∃ t, test (indexed (start+1+i.val) xs) =
        some (f i.succ, t) ∧ t ≤ k := by
      simpa only [Fin.val_succ,show start+(i.val+1) = start+1+i.val by omega] using h i.succ
    obtain ⟨v,hv,hd⟩ := ih (start+1) (fun i ↦ f i.succ) (by omega) htail
    refine ⟨t+u+v,?_,?_⟩
    · rw [collect,ht,List.ofFn_succ]
      simp only [Option.bind_eq_bind,Option.bind_some,hu,hv,Option.pure_def]
    · rw [indexed,List.length_append,SignedSum.frame_size,List.length_replicate] at hc
      rw [Nat.succ_mul]
      omega

def limit (m x k : ℕ) := 2*x+4 + m*(k+6*x+6) + (2*m+2)

theorem scan_spec (test : Test) (xs : Bits) (k : ℕ) {m : ℕ} (f : Fin m → Bool)
    (hlen : m ≤ xs.length)
    (h : ∀ i : Fin m, ∃ t, test (indexed i.val xs) = some (f i, t) ∧ t ≤ k) :
    ∃ t, scan test m xs = some ((List.finRange m).find? f,t) ∧ t ≤ limit m xs.length k := by
  obtain ⟨t,ht,hb⟩ := RowCursor.start_spec xs
  obtain ⟨u,hu,hc⟩ := collect_spec test xs k 0 f (by omega) (by simpa using h)
  obtain ⟨v,hv,_,hd⟩ := BitRoutine.measured (FirstFlag.emits f)
  change v ≤ 2*(List.ofFn f).length+2 at hd
  rw [List.length_ofFn] at hd
  refine ⟨t+u+v,?_,Nat.add_le_add (Nat.add_le_add hb hc) hd⟩
  simp only [scan,ht,hu,RoutedValues.compute,hv,Option.bind_eq_bind,Option.bind_some,
    Option.pure_def,FirstFlag.decode_spec]

noncomputable def envelope (p : Polynomial ℕ) := 2*X+4 + X*(p+6*X+6) + (2*X+2)

theorem dominates (m x : ℕ) (p : Polynomial ℕ) (h : m ≤ x) :
    limit m x (p.eval x) ≤ (envelope p).eval x := by
  simp only [limit,envelope,eval_add,eval_mul,eval_X,eval_ofNat]
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _)

end FlatnessBits.RowWalk
