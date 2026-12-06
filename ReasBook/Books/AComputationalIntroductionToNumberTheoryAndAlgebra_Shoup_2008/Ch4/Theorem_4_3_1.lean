/-
Authors: Yankun Wang
-/

module
public import Mathlib.Data.List.GetD
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Theorem_4_2_2

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch4.Theorem_4_3_1
import Mathlib.Tactic.IntervalCases

/-! This chapter entry re-exports its original declarations from `ReasLib.ANTLocalIntegration.Ch4.Theorem_4_3_1`. -/

#check @ANT.Ch4.inverseMod
#check @ANT.Ch4.inverseMod_spec
#check @ANT.Ch4.modular_inverse_algorithm

@[expose] public section

namespace ANT.Ch4
open ANTLocal ANTLocal.IntRAM

private theorem inverse_trace_length (a b : ℕ) : 2 ≤ (Euclid.trace a b).length := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    by_cases zero : b=0
    · subst b;rw [Euclid.trace];simp
    · rw [Euclid.trace,dif_neg zero,List.length_cons,List.length_map]
      have := ih (a%b) (Nat.mod_lt _ (Nat.pos_of_ne_zero zero)) b
      omega

private theorem inverse_row_step (a b : ℕ) (hb : 0<b) :
    let y := Euclid.result b (a%b)
    Euclid.result a b=⟨y.r,y.t,y.s-(a/b:ℕ)*y.t⟩ := by
  let F (z : Euclid.Row) : Euclid.Row := ⟨z.r,z.t,z.s-(a/b:ℕ)*z.t⟩
  have trace : Euclid.trace a b=⟨a,1,0⟩ :: (Euclid.trace b (a%b)).map F := by
    rw [Euclid.trace,dif_neg (Nat.ne_of_gt hb)]
  have step : Euclid.divisions a b=Euclid.divisions b (a%b)+1 := by
    unfold Euclid.divisions;rw [trace,List.length_cons,List.length_map]
    have := inverse_trace_length b (a%b);omega
  change (Euclid.trace a b).getD (Euclid.divisions a b) ⟨0,0,0⟩=F (Euclid.result b (a%b))
  rw [trace,step]
  change ((Euclid.trace b (a%b)).map F).getD (Euclid.divisions b (a%b)) ⟨0,0,0⟩=_
  rw [show (⟨0,0,0⟩:Euclid.Row)=F ⟨0,0,0⟩ by simp [F],List.getD_map]
  rfl

private theorem inverse_zero_row (a : ℕ) : Euclid.result a 0=⟨a,1,0⟩ := by
  unfold Euclid.result Euclid.row Euclid.divisions
  rw [Euclid.trace]
  simp

/-- The actual last nonzero row of the concrete recursive EEA satisfies
both half-size coefficient bounds used to normalize the modular inverse. -/
theorem inverse_final_coefficient_bounds (a b : ℕ) (positive : 0<b) (smaller : b<a) :
    let v := Euclid.result a b
    2*v.s.natAbs ≤ b ∧ 2*v.t.natAbs ≤ a := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    dsimp only
    rw [inverse_row_step a b positive]
    let r := a%b
    have lower : r<b := Nat.mod_lt _ positive
    by_cases done : r=0
    · change a%b=0 at done
      rw [done,inverse_zero_row]
      simp;omega
    · let v := Euclid.result b r
      obtain ⟨cs,ct⟩ := ih r lower b (Nat.pos_of_ne_zero done) lower
      change 2*v.s.natAbs ≤ r at cs
      change 2*v.t.natAbs ≤ b at ct
      refine ⟨ct,?_⟩
      change 2*(v.s-(a/b:ℕ)*v.t).natAbs ≤ a
      have triangle := Int.natAbs_sub_le v.s ((a/b:ℕ)*v.t)
      rw [Int.natAbs_mul,Int.natAbs_natCast] at triangle
      have scaled := Nat.mul_le_mul_left (a/b) ct
      have total : r+(a/b)*b=a := by rw [Nat.mul_comm, Nat.mod_add_div]
      nlinarith

/-- Concrete postprocessing for the source's inverse algorithm, including
modulus one: a negative Bézout coefficient needs exactly one addition of n
and a nonnegative coefficient is already the canonical representative. -/
theorem inverse_single_correction (n b : ℕ) (hn : 0<n) (hb : b<n) :
    let t := (Euclid.result n b).t
    2*t.natAbs ≤ n ∧ inverseMod n b=(if t<0 then t+(n:ℤ) else t) := by
  let t := (Euclid.result n b).t
  have half : 2*t.natAbs ≤ n := by
    by_cases h : b=0
    · subst b; simp [t,inverse_zero_row]
    · exact (inverse_final_coefficient_bounds n b (Nat.pos_of_ne_zero h) hb).2
  refine ⟨half,?_⟩
  change t%(n:ℤ)=(if t<0 then t+n else t)
  have strict : -(n:ℤ)<t ∧ t<(n:ℤ) := by omega
  by_cases negative : t<0
  · have reduced : (t+(n:ℤ))%(n:ℤ)=t%(n:ℤ) := by rw [Int.add_emod];simp
    rw [if_pos negative,← reduced]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  · rw [if_neg negative]
    exact Int.emod_eq_of_lt (by omega) strict.2

end ANT.Ch4

namespace ANT.Ch4
open ANTLocal ANTLocal.IntRAM

/-- Flag and canonical representative produced by the textbook's last,
constant number of arithmetic steps on the concrete extended-Euclid row. -/
def inverseRowAnswer (n b : ℕ) : Option ℤ :=
  let v := Euclid.result n b
  if v.r=1 then some (if v.t<0 then v.t+(n:ℤ) else v.t) else none

/-- The row test rejects exactly the noninvertible inputs. On success the
single-correction value is the inverse; on failure no integer, even outside
the canonical interval, can satisfy the inverse congruence. -/
theorem inverse_row_answer_spec (n b : ℕ) (hn : 0<n) (hb : b<n) :
    if Nat.Coprime b n then
      inverseRowAnswer n b=some (inverseMod n b) ∧
        0 ≤ inverseMod n b ∧ inverseMod n b<n ∧ Int.ModEq n ((b:ℤ)*inverseMod n b) 1
    else inverseRowAnswer n b=none ∧ ∀ x : ℤ, ¬Int.ModEq n ((b:ℤ)*x) 1 := by
  simp only [inverseRowAnswer]
  rw [Euclid.result_gcd _ _ hb.le, Nat.gcd_comm n b]
  by_cases cop : Nat.Coprime b n
  · rw [if_pos cop,if_pos (show Nat.gcd b n=1 from cop)]
    exact ⟨congrArg some (inverse_single_correction n b hn hb).2.symm,inverseMod_spec n b hn hb cop⟩
  · rw [if_neg cop,if_neg (show Nat.gcd b n≠1 from cop)]
    refine ⟨rfl,?_⟩
    intro x inv
    let d := Nat.gcd b n
    have dn : (d:ℤ) ∣ (n:ℤ) := by exact_mod_cast Nat.gcd_dvd_right b n
    have db : (d:ℤ) ∣ (b:ℤ) := by exact_mod_cast Nat.gcd_dvd_left b n
    have delta : (d:ℤ) ∣ 1-(b:ℤ)*x := dvd_trans dn (Int.modEq_iff_dvd.mp inv)
    have product : (d:ℤ) ∣ (b:ℤ)*x := dvd_mul_of_dvd_left db x
    have one : (d:ℤ) ∣ 1 := by simpa only [sub_add_cancel] using dvd_add delta product
    have h : d ∣ 1 := by exact_mod_cast one
    exact cop (Nat.dvd_one.mp h)

end ANT.Ch4

namespace ANT.Ch4.InverseReadout

open ANTLocal ANTLocal.IntRAM

/-- The end of the modular inverse algorithm. The last extended-Euclidean
row is in cells 5 and 6 and its modulus is in cell 4. Cell 7 receives the
success flag. A successful inverse is written to cell 8; the failure
branch never reads or changes that cell. -/
def code (pc : ℕ) : Program :=
  [.arithmetic .add (.constant 0) (.constant 0) (.direct 7),
   .branch .ne (.direct 6) (.constant 1) (pc + 6),
   .arithmetic .add (.constant 1) (.constant 0) (.direct 7),
   .arithmetic .add (.direct 5) (.constant 0) (.direct 8),
   .branch .ge (.direct 8) (.constant 0) (pc + 6),
   .arithmetic .add (.direct 8) (.direct 4) (.direct 8)]

private def changeCell (m : Memory) (i : ℕ) (x : ℤ) :=
  Function.update m i x

private theorem bounded_store {m : Memory} {bound i : ℕ} {val : ℤ}
    (hm : ∀ j, (m j).natAbs ≤ bound) (v : val.natAbs ≤ bound) :
    ∀ j, (changeCell m i val j).natAbs ≤ bound := by
  intro j
  by_cases h : j = i
  · subst j; simpa [changeCell] using v
  · simpa [changeCell, Function.update_of_ne h] using hm j

/-- The actual modular-inverse readout runs in two to six instructions.
It rejects nonunits without changing the inverse cell. For units it
writes the unique nonnegative inverse. No cell exceeds the incoming
bound on the modulus, coefficient, and other data. -/
theorem inverse_readout_run (P : Program) (pc n b bound : ℕ) (m : Memory)
    (hn : 0 < n) (hb : b < n)
    (loc : ∀ i < (code pc).length, P.getD (pc + i) .halt = (code pc).getD i .halt)
    (hnat : m 4 = n) (ht : m 5 = (Euclid.result n b).t) (hr : m 6 = (Euclid.result n b).r)
    (safe : ∀ i, (m i).natAbs ≤ bound) (room : 1 ≤ bound) :
    ∃ ticks ≤ 6, ∃ out, run P ⟨pc, m⟩ ticks = some ⟨pc + 6, out⟩ ∧
      (if Nat.Coprime b n then out 7 = 1 ∧ out 8 = inverseMod n b else out 7 = 0 ∧ out 8 = m 8) ∧
      (∀ i, i ≠ 7 → i ≠ 8 → out i = m i) ∧
      ∀ elapsed ≤ ticks, ∀ v, run P ⟨pc, m⟩ elapsed = some v → ∀ i, (v.memory i).natAbs ≤ bound := by
  let t := (Euclid.result n b).t
  have nB : n ≤ bound := by simpa [hnat] using safe 4
  have tB : t.natAbs ≤ bound := by simpa [ht, t] using safe 5
  have eGcd : m 6 = Nat.gcd b n := by rw [hr, Euclid.result_gcd _ _ hb.le, Nat.gcd_comm]
  have spec := inverse_single_correction n b hn hb
  change 2 * t.natAbs ≤ n ∧ inverseMod n b = (if t < 0 then t + (n:ℤ) else t) at spec
  let z := changeCell m 7 0
  let s := changeCell z 7 1
  let v := changeCell s 8 t
  let w := changeCell v 8 (t + n)
  have I0 : P.getD pc .halt = (code pc).getD 0 .halt := by simpa using loc 0 (by simp [code])
  have I1 := loc 1 (by simp [code])
  have I2 := loc 2 (by simp [code])
  have I3 := loc 3 (by simp [code])
  have I4 := loc 4 (by simp [code])
  have I5 := loc 5 (by simp [code])
  have R1 : run P ⟨pc, m⟩ 1 = some ⟨pc + 1, z⟩ := by
    change step P ⟨pc, m⟩ = _
    rw [step, I0]
    simp [code, IntRAM.read, address, arithmetic, z, changeCell]
  have Zb : ∀ i, (z i).natAbs ≤ bound := bounded_store safe (by simp)
  by_cases cop : Nat.Coprime b n
  · have G : Nat.gcd b n = 1 := cop
    have R2 : run P ⟨pc, m⟩ 2 = some ⟨pc + 2, z⟩ := by
      rw [run, R1]
      change step P ⟨pc + 1, z⟩ = _
      rw [step, I1]
      simp [code, IntRAM.read, comparison, z, changeCell, eGcd, G]
    have R3 : run P ⟨pc, m⟩ 3 = some ⟨pc + 3, s⟩ := by
      rw [run, R2]
      change step P ⟨pc + 2, z⟩ = _
      rw [step, I2]
      simp [code, IntRAM.read, address, arithmetic, s, changeCell]
    have R4 : run P ⟨pc, m⟩ 4 = some ⟨pc + 4, v⟩ := by
      rw [run, R3]
      change step P ⟨pc + 3, s⟩ = _
      rw [step, I3]
      simp [code, IntRAM.read, address, arithmetic, v, s, z, changeCell, ht, t]
    have Sb : ∀ i, (s i).natAbs ≤ bound := bounded_store Zb (by simpa)
    have Vb : ∀ i, (v i).natAbs ≤ bound := bounded_store Sb tB
    have through : ∀ elapsed ≤ 4, ∀ u, run P ⟨pc, m⟩ elapsed = some u →
        ∀ i, (u.memory i).natAbs ≤ bound := by
      intro elapsed he u path
      interval_cases elapsed
      · cases path; exact safe
      · rw [R1] at path; cases path; exact Zb
      · rw [R2] at path; cases path; exact Zb
      · rw [R3] at path; cases path; exact Sb
      · rw [R4] at path; cases path; exact Vb
    by_cases neg : t < 0
    · have inv : inverseMod n b = t + n := by simpa [neg] using spec.2
      have interval := inverseMod_spec n b hn hb cop
      have abs : (t + (n:ℤ)).natAbs ≤ bound := by
        rw [inv] at interval
        omega
      have Wb : ∀ i, (w i).natAbs ≤ bound := bounded_store Vb abs
      have R5 : run P ⟨pc, m⟩ 5 = some ⟨pc + 5, v⟩ := by
        rw [run, R4]
        change step P ⟨pc + 4, v⟩ = _
        rw [step, I4]
        simp [code, IntRAM.read, comparison, v, changeCell, neg.not_ge]
      have R6 : run P ⟨pc, m⟩ 6 = some ⟨pc + 6, w⟩ := by
        rw [run, R5]
        change step P ⟨pc + 5, v⟩ = _
        rw [step, I5]
        simp [code, IntRAM.read, arithmetic, address, w, v, s, z, changeCell, hnat]
      refine ⟨6, le_rfl, w, R6, by rw [if_pos cop]; simp [w, v, s, z, changeCell, inv], ?_, ?_⟩
      · intro i i7 i8; simp [w, v, s, z, changeCell, Function.update_of_ne i7, Function.update_of_ne i8]
      · intro elapsed le u path
        by_cases h : elapsed ≤ 4
        · exact through _ h _ path
        · have rem : elapsed = 5 ∨ elapsed = 6 := by omega
          obtain rfl | rfl := rem
          · rw [R5] at path; cases path; exact Vb
          · rw [R6] at path; cases path; exact Wb
    · have inv : inverseMod n b = t := by simpa [neg] using spec.2
      have R5 : run P ⟨pc, m⟩ 5 = some ⟨pc + 6, v⟩ := by
        rw [run, R4]
        change step P ⟨pc + 4, v⟩ = _
        rw [step, I4]
        simp [code, IntRAM.read, comparison, v, changeCell, Int.le_of_not_gt neg]
      refine ⟨5, by decide, v, R5, by rw [if_pos cop]; simp [v, s, z, changeCell, inv], ?_, ?_⟩
      · intro i i7 i8; simp [v, s, z, changeCell, Function.update_of_ne i7, Function.update_of_ne i8]
      · intro elapsed le u path
        by_cases h : elapsed ≤ 4
        · exact through _ h _ path
        · have eq : elapsed = 5 := by omega
          subst elapsed
          rw [R5] at path; cases path; exact Vb
  · have G : Nat.gcd b n ≠ 1 := cop
    have R2 : run P ⟨pc, m⟩ 2 = some ⟨pc + 6, z⟩ := by
      rw [run, R1]
      change step P ⟨pc + 1, z⟩ = _
      rw [step, I1]
      simp [code, IntRAM.read, comparison, z, changeCell, eGcd, G]
    refine ⟨2, by decide, z, R2, by simp [cop, z, changeCell], ?_, ?_⟩
    · intro i i7 i8; simp [z, changeCell, Function.update_of_ne i7]
    · intro elapsed le u path
      interval_cases elapsed
      · cases path; exact safe
      · rw [R1] at path; cases path; exact Zb
      · rw [R2] at path; cases path; exact Zb

end ANT.Ch4.InverseReadout

namespace ANT.Ch4.ScalarInverse

open ANTLocal ANTLocal.IntRAM

def setup : Program :=
  [.arithmetic .add (.direct 4) (.constant 0) (.direct 5),
   .arithmetic .add (.direct 0) (.constant 0) (.direct 6),
   .arithmetic .add (.direct 8) (.constant 0) (.direct 4)]

/-- Scalar extended Euclid, the inverse epilogue, and a final halt.
The initial cells store the two Euclidean rows and the modulus in cell 8. -/
def code : Program :=
  ScalarExtendedEuclid.code 0 ++ setup ++ InverseReadout.code 18 ++ [.halt]

private def Bounded (m : Memory) (B : ℕ) : Prop :=
  ∀ i, (m i).natAbs ≤ B

private theorem bound_update {m : Memory} {i B : ℕ} {y : ℤ}
    (hm : Bounded m B) (hy : y.natAbs ≤ B) :
    Bounded (Function.update m i y) B := by
  intro j
  by_cases eq : j = i
  · subst j
    simpa using hy
  · simpa [Function.update_of_ne eq] using hm j

private theorem add_run (P : Program) (s : State) (t u : ℕ) :
    run P s (t+u) = (run P s t).bind (fun x => run P x u) := by
  induction u with
  | zero => cases run P s t <;> rfl
  | succ u ih => rw [Nat.add_succ, run, ih]; simp [run, Option.bind_assoc]

private theorem setup_run (m : Memory) (B : ℕ) (safe : Bounded m B) :
    ∃ after, run code ⟨15, m⟩ 3 = some ⟨18, after⟩ ∧
      after 4 = m 8 ∧ after 5 = m 4 ∧ after 6 = m 0 ∧ after 8 = m 8 ∧
      ∀ e ≤ 3, ∀ v, run code ⟨15, m⟩ e = some v → Bounded v.memory B := by
  let u := Function.update m 5 (m 4)
  let v := Function.update u 6 (m 0)
  let w := Function.update v 4 (m 8)
  have at15 : code.getD 15 .halt = .arithmetic .add (.direct 4) (.constant 0) (.direct 5) := by decide
  have at16 : code.getD 16 .halt = .arithmetic .add (.direct 0) (.constant 0) (.direct 6) := by decide
  have at17 : code.getD 17 .halt = .arithmetic .add (.direct 8) (.constant 0) (.direct 4) := by decide
  have h1 : run code ⟨15, m⟩ 1 = some ⟨16, u⟩ := by
    change step code ⟨15, m⟩ = _
    simp only [step, show (⟨15, m⟩ : State).pc = 15 by rfl, at15]
    simp [IntRAM.read, arithmetic, address, u]
  have h2 : run code ⟨15, m⟩ 2 = some ⟨17, v⟩ := by
    rw [run, h1]
    change step code ⟨16, u⟩ = _
    simp only [step, show (⟨16, u⟩ : State).pc = 16 by rfl, at16]
    simp [IntRAM.read, arithmetic, address, u, v]
  have h3 : run code ⟨15, m⟩ 3 = some ⟨18, w⟩ := by
    rw [run, h2]
    change step code ⟨17, v⟩ = _
    simp only [step, show (⟨17, v⟩ : State).pc = 17 by rfl, at17]
    simp [IntRAM.read, arithmetic, address, u, v, w]
  have uB : Bounded u B := bound_update safe (safe 4)
  have vB : Bounded v B := bound_update uB (safe 0)
  have wB : Bounded w B := bound_update vB (safe 8)
  refine ⟨w, h3, by simp [w], by simp [u, v, w], by simp [u, v, w], by simp [u, v, w], ?_⟩
  intro e he f hf
  interval_cases e
  · cases hf; exact safe
  · rw [h1] at hf; cases hf; exact uB
  · rw [h2] at hf; cases hf; exact vB
  · rw [h3] at hf; cases hf; exact wB

/-- With scalar-size input, the actual machine combines extended Euclid
with the textbook's single-correction inverse, or rejects a nonunit.
Execution ends at the halt instruction, and all intermediate cell
values fit the given scalar capacity. -/
theorem computes (n b B : ℕ) (m : Memory) (hn : 0 < n) (hb : b < n)
    (capacity : (max 1 n) * (max 1 n) ≤ B)
    (input : ScalarExtendedEuclid.StateRows m ⟨n, 1, 0⟩ ⟨b, 0, 1⟩)
    (modulus : m 8 = n) (safe : ∀ i, (m i).natAbs ≤ B) :
    ∃ ticks ≤ 30 * b.size + 25, ∃ out,
      run code ⟨0, m⟩ ticks = some ⟨24, out⟩ ∧ step code ⟨24, out⟩ = none ∧
      (if Nat.Coprime b n then out 7 = 1 ∧ out 8 = inverseMod n b
        else out 7 = 0 ∧ out 8 = m 8) ∧
      ∀ e ≤ ticks, ∀ v, run code ⟨0, m⟩ e = some v → ∀ i, (v.memory i).natAbs ≤ B := by
  let eeaTicks := 15 * Euclid.divisions n b + 1
  have eeaLocation : ∀ i < (ScalarExtendedEuclid.code 0).length,
      code.getD (0+i) .halt = (ScalarExtendedEuclid.code 0).getD i .halt := by
    intro i hi
    change i < 15 at hi
    interval_cases i <;> rfl
  obtain ⟨eea, last, hE, rows, _, _, _, unchanged, Ebounded⟩ :=
    ScalarExtendedEuclid.executes code 0 n b B m eeaLocation hb.le capacity input safe
  change run code ⟨0, m⟩ eeaTicks = some ⟨15, eea⟩ at hE
  obtain ⟨prepared, hS, p4, p5, p6, p8, Sbounded⟩ := setup_run eea B (Ebounded _ le_rfl _ hE)
  have readoutLocation : ∀ i < (InverseReadout.code 18).length,
      code.getD (18+i) .halt = (InverseReadout.code 18).getD i .halt := by
    intro i hi
    change i < 6 at hi
    interval_cases i <;> decide
  have fit : max 1 n ≤ B :=
    (Nat.le_mul_of_pos_right _ (by omega : 0 < max 1 n)).trans capacity
  have room : 1 ≤ B := (le_max_left 1 n).trans fit
  have invariant : eea 8 = m 8 := unchanged 8 le_rfl
  obtain ⟨readTicks, ht, out, hR, answer, _, Rbounded⟩ :=
    InverseReadout.inverse_readout_run code 18 n b B prepared hn hb readoutLocation
      (p4.trans (invariant.trans modulus)) (p5.trans rows.prevT) (p6.trans rows.prevR)
      (Sbounded 3 le_rfl _ hS) room
  have hcost : eeaTicks ≤ 30 * b.size + 16 :=
    ScalarExtendedEuclid.instruction_count_le n b hb.le
  have beforeRead : run code ⟨0, m⟩ (eeaTicks+3) = some ⟨18, prepared⟩ := by
    rw [add_run, hE]
    exact hS
  have stop : code.getD 24 .halt = .halt := by decide
  refine ⟨eeaTicks+3+readTicks, by omega, out, ?_, by simp only [step, show (⟨24, out⟩ : State).pc = 24 by rfl, stop], ?_, ?_⟩
  · rw [add_run, beforeRead]
    exact hR
  · simpa only [p8, invariant] using answer
  · intro e he v path
    by_cases first : e ≤ eeaTicks
    · exact Ebounded e first v path
    · by_cases mid : e ≤ eeaTicks+3
      · have times : e = eeaTicks + (e-eeaTicks) := by omega
        rw [times, add_run, hE] at path
        exact Sbounded _ (by omega) _ path
      · have times : e = (eeaTicks+3) + (e-(eeaTicks+3)) := by omega
        rw [times, add_run, beforeRead] at path
        exact Rbounded _ (by omega) _ path

end ANT.Ch4.ScalarInverse

end
