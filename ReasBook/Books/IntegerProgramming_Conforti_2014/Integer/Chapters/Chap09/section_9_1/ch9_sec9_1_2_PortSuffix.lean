/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RawRecord

namespace FlatnessBits.PortSuffix
open ReadDigits FrameCursor Polynomial SystemReader
variable {k : ℕ}

/-- The entry address left by the system reader determines the number
of path fields. Write that count in unary, then the entire remaining tape. -/
def ladder : ℕ → Program
  | 0 => [.emit false 1, .pop false 4 2 3, .emit false 1, .emit true 1,
          .halt, .halt, .halt, .halt]
  | i+1 => ladder i ++ [.emit true (entry i), .halt, .halt]

theorem size (i : ℕ) : (ladder i).length = 8+3*i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [ladder, ih, Nat.mul_succ, Nat.add_assoc]

theorem copy (xs acc : Bits) :
    trace (ladder 0) (2*xs.length+2) ⟨1,xs,[],acc⟩ =
      some (acc.reverse ++ xs,[],2*xs.length+2) := by
  induction xs generalizing acc with
  | nil => rw [List.append_nil]; rfl
  | cons b xs ih =>
    rw [List.length_cons, show 2*(xs.length+1)+2 = 2*xs.length+2+2 by omega]
    have h := ih (b::acc)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append] at h
    have step {s u : Config} {i : Instr} {f c : ℕ} {o : Bits}
        (hi : (ladder 0)[s.pc]? = some i) (ha : advance s i = some u)
        (he : trace (ladder 0) f u = some (o,[],c)) :
        trace (ladder 0) (f+1) s = some (o,[],c+1) := by
      rw [trace,hi]
      simp only [Option.bind_eq_bind, Option.bind_some, ha, he]
      rfl
    cases b
    · exact step (i := .pop false 4 2 3) rfl (u := ⟨2,xs,[],acc⟩) rfl
        (step (i := .emit false 1) rfl rfl h)
    · exact step (i := .pop false 4 2 3) rfl (u := ⟨3,xs,[],acc⟩) rfl
        (step (i := .emit true 1) rfl rfl h)

theorem output (i j : ℕ) (hj : j ≤ i) (xs acc : Bits) :
    trace (ladder i) (2*xs.length+3+j) ⟨entry j,xs,[],acc⟩ =
      some (acc.reverse ++ (List.replicate j true ++ false :: xs),[],2*xs.length+3+j) := by
  induction i generalizing j acc with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hj
    have h := copy xs (false::acc)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at h
    change (do let (a,s,t) ← trace (ladder 0) (2*xs.length+2) ⟨1,xs,[],false::acc⟩
               pure (a,s,t+1)) = _
    rw [h]; rfl
  | succ i ih =>
    rw [ladder]
    rcases Nat.eq_or_lt_of_le hj with rfl|h
    · have get : (ladder i ++ [.emit true (entry i), .halt, .halt])[entry (i+1)]? =
          some (.emit true (entry i)) := by
        rw [entry, ← size]
        exact RawRecord.offset (j := 0) rfl
      have e := extend (ladder i) [.emit true (entry i), .halt, .halt] _ _
        (ih i le_rfl (true::acc))
      rw [List.reverse_cons,List.append_assoc,List.singleton_append] at e
      rw [← Nat.add_assoc, trace]
      simp only [get, Option.bind_eq_bind, Option.bind_some, advance, e,
        List.replicate_succ, List.cons_append]
      rfl
    · exact extend _ _ _ _ (ih j (by omega) acc)

def cont (k : ℕ) :=
  (ladder (PathSlice.count 0 k)).map (ProgramChain.shift (RawRecord.pre false k).length)

def reader (k : ℕ) : BitRoutine where
  code := RawRecord.pre false k ++ cont k
  fuel := fun n => 16*n+3+PathSlice.count 0 k
  polynomial := ⟨16*X+3+C (PathSlice.count 0 k), by intro n; simp⟩

def port (d k : ℕ) (xs : Bits) := List.replicate (PathSlice.count d k) true ++ false :: xs

theorem execution (s : Input) (hn : s.n ≤ k) (xs : Bits) :
    ∃ c, s.encode.length ≤ c ∧ c ≤ 16*s.encode.length ∧
      run (reader k).code (s.encode ++ xs) ((reader k).fuel (s.encode ++ xs).length) =
        some (port s.n k xs,2*xs.length+3+PathSlice.count s.n k+c) := by
  obtain ⟨c,hc,hl,hu⟩ := RawRecord.system_skipWith false (cont k) s hn
  have h := QueueBoot.relocated (RawRecord.pre false k) (ladder (PathSlice.count 0 k))
    ⟨entry (PathSlice.count s.n k),xs,[],[]⟩ (2*xs.length+3+PathSlice.count s.n k)
  rw [output _ _ (cap s.n k)] at h
  simp only [ProgramChain.move, RawRecord.pre_len, List.reverse_nil, List.nil_append] at h
  have e := hc xs (RawRecord.keep _) (f := 2*xs.length+3+PathSlice.count s.n k)
    (c := 2*xs.length+3+PathSlice.count s.n k) (o := port s.n k xs) (ys := [])
    (by simpa only [cont,RawRecord.pre_len,RawRecord.exit,port,Bool.false_eq_true,if_false] using h)
  refine ⟨c,hl,hu,run_mono (f := 2*xs.length+3+PathSlice.count s.n k+c) ?_ ?_⟩
  · change run (RawRecord.pre false k ++ cont k) _ _ = _
    rw [run, ← projection, e]; rfl
  · simp only [reader,List.length_append]
    have := cap s.n k
    omega

end FlatnessBits.PortSuffix
