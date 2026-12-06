/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Theorem_9_4_1
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRNSampling
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Theorem_9_3_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomIntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch4.Theorem_4_2_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch4.Algorithm_4_5_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Euclid
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.List.OfFn
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Notation_4_5_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Definition_4_5_1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.List.GetD
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Example_4_5_1
import Mathlib.FieldTheory.Finite.Basic

/-! # Theorem 4 5 1: source-faithful local Statement stage.
Any conjectural or cost-model premises are explicit; proofs may remain sorry. -/

@[expose] public section

open ANTLocal ANTLocal.IntRAM

namespace ANT.Ch4




/-- Accept exactly the nontrivial square among the two possible trial-square residues.
The input is the ordinary one-integer encoding of its positive representative. -/
def rootTrialSquareTestProgram : Program :=
  [.arithmetic .div (.constant 1) (.direct 2) (.direct 3),
   .arithmetic .sub (.constant 1) (.direct 3) (.direct 3),
   .arithmetic .add (.constant 1) (.constant 0) (.direct 2),
   .halt]

/-- On a positive representative, the digit-count header is one exactly for the value one.
The three arithmetic instructions return its complement as a signed serialized integer. -/
theorem rootTrialSquareTestProgram_executes (n : ℕ) (hn : 0 < n) :
    Executes rootTrialSquareTestProgram [(n : ℤ)] [if n = 1 then 0 else 1] 4 1 1 := by
  let ds := Nat.digits 2 n
  let m := inputMemory [(n : ℤ)]
  have hser : serialize [(n : ℤ)] = [1, 0, (ds.length : ℤ)] ++ ds.map Int.ofNat := by
    simp [serialize, serializeInteger, binaryDigits, hn.ne', ds]
  have hlen : (serialize [(n : ℤ)]).length = ds.length + 3 := by rw [hser]; simp
  have hm0 : m 0 = 1 := by simp [m, inputMemory, hser]
  have hm1 : m 1 = 0 := by simp [m, inputMemory, hser]
  have hm2 : m 2 = ds.length := by simp [m, inputMemory, hser]
  have hpos : 0 < ds.length := by
    dsimp [ds]
    rw [Nat.length_digits _ _ (by decide) hn.ne']
    omega
  have hshort : ds.length = 1 ↔ n = 1 := by
    have h := Nat.digits_length_le_iff (k := 1) (by decide : 1 < 2) n
    change ds.length ≤ 1 ↔ _ at h
    simp only [pow_one] at h
    omega
  let q : ℤ := if n = 1 then 1 else 0
  let flag : ℤ := if n = 1 then 0 else 1
  have hq : Int.fdiv 1 (ds.length : ℤ) = q := by
    by_cases h : n = 1
    · simp [q, h, hshort.mpr h]
    · have hlarge : (1 : ℤ) < ds.length := by omega
      rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega), Int.ediv_eq_zero_of_lt (by decide) hlarge]
      simp [q,h]
  have hflag : 1 - q = flag := by by_cases h : n = 1 <;> simp [q,flag,h]
  let m₁ := Function.update m 3 q
  let m₂ := Function.update m₁ 3 flag
  let m₃ := Function.update m₂ 2 1
  have h1 : run rootTrialSquareTestProgram ⟨0,m⟩ 1 = some ⟨1,m₁⟩ := by
    simp [run, step, rootTrialSquareTestProgram, IntRAM.read, arithmetic, address, hm2,
      show ds ≠ [] by intro h; simp [h] at hpos, hq, m₁]
  have h2 : run rootTrialSquareTestProgram ⟨0,m⟩ 2 = some ⟨2,m₂⟩ := by
    rw [run, h1]
    simp [step, rootTrialSquareTestProgram, IntRAM.read, arithmetic, address, m₂, m₁, hflag]
  have h3 : run rootTrialSquareTestProgram ⟨0,m⟩ 3 = some ⟨3,m₃⟩ := by
    rw [run, h2]
    rfl
  have hmBound (cell : ℕ) : (m cell).natAbs ≤ (serialize [(n : ℤ)]).length + 1 := by
    rw [hlen]
    by_cases hc : cell < (serialize [(n : ℤ)]).length
    · change ((serialize [(n : ℤ)]).getD cell 0).natAbs ≤ _
      rw [← List.getElem_eq_getD (h := hc)]
      have hmem := List.getElem_mem hc
      generalize (serialize [(n : ℤ)])[cell] = z at hmem ⊢
      rw [hser, List.mem_append] at hmem
      rcases hmem with header | digit
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at header
        rcases header with rfl | rfl | rfl <;> simp <;> omega
      · obtain ⟨v, hd, rfl⟩ := List.mem_map.mp digit
        have hd2 := Nat.digits_lt_base (by decide : 1 < 2) hd
        change v ≤ _
        omega
    · simp [m, inputMemory, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (Nat.le_of_not_gt hc)]
  let B := (serialize [(n : ℤ)]).length + 1
  have updateBound (mem : Memory) (hmem : ∀ i, (mem i).natAbs ≤ B)
      (i : ℕ) (x : ℤ) (hx : x.natAbs ≤ 1) : ∀ j, ((Function.update mem i x) j).natAbs ≤ B := by
    intro j
    by_cases he : j = i
    · subst j
      simp only [Function.update_self]
      exact hx.trans (by dsimp [B]; omega)
    · simpa [Function.update_of_ne he] using hmem j
  have hb1 := updateBound m hmBound 3 q (by by_cases h : n = 1 <;> simp [q,h])
  have hb2 := updateBound m₁ hb1 3 flag (by by_cases h : n = 1 <;> simp [flag,h])
  have hb3 := updateBound m₂ hb2 2 1 (by decide)
  refine ⟨3, ⟨3,m₃⟩, rfl, h3, rfl, ?_, ?_⟩
  · have hOut : serialize [flag] = [1,0,1,flag] := by
      by_cases h : n = 1 <;> simp [flag,h,serialize,serializeInteger,binaryDigits]
    intro i hi
    change i < (serialize [flag]).length at hi
    change m₃ i = (serialize [flag]).getD i 0
    rw [hOut] at hi ⊢
    change i < 4 at hi
    interval_cases i <;> simp [m₃,m₂,m₁,hm0,hm1]
  · intro elapsed he state hs i
    change run rootTrialSquareTestProgram ⟨0,m⟩ elapsed = some state at hs
    have bound : (state.memory i).natAbs ≤ B := by
      interval_cases elapsed
      · change some (⟨0,m⟩ : State) = some state at hs
        cases Option.some.inj hs
        exact hmBound i
      · rw [h1] at hs
        cases Option.some.inj hs
        exact hb1 i
      · rw [h2] at hs
        cases Option.some.inj hs
        exact hb2 i
      · rw [h3] at hs
        cases Option.some.inj hs
        exact hb3 i
    dsimp [B] at bound
    simp only [one_mul, pow_one]
    omega

/-- The branch flag on the actual residue of a sampled unit agrees with the source's
test for a square root of minus one. The four instructions include HALT. -/
theorem rootTrialSquareTestProgram_trial {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    (gamma : (ZMod p)ˣ) :
    let u := (rootTrial p gamma)^2
    ComputesWithin rootTrialSquareTestProgram [(((u : ZMod p).val : ℕ) : ℤ)]
      [if u = -1 then 1 else 0] 4 1 1 := by
  let u := (rootTrial p gamma)^2
  have hp := (Fact.out : p.Prime)
  have hp2 := hp.two_le
  letI : Fact (1 < p) := ⟨hp.one_lt⟩
  have hcard : Nat.card (ZMod p)ˣ = p-1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hs : u ^ 2 = 1 := by
    change ((gamma ^ ((p-1)/4)) ^ 2) ^ 2 = 1
    rw [← pow_mul, ← pow_mul, show (p-1)/4 * (2 * 2) = p-1 by omega,
      ← hcard, pow_card_eq_one']
  have hs' := congrArg Units.val hs
  change (u : ZMod p)^2 = 1 at hs'
  have hn : (-1 : ZMod p) ≠ 1 := by
    have htwo : (2 : ZMod p) ≠ 0 := by
      rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have := Nat.le_of_dvd (by decide : 0 < 2) hd
      omega
    intro h
    exact htwo (by linear_combination -h)
  have hpos := ZMod.val_pos.mpr u.ne_zero
  have he := rootTrialSquareTestProgram_executes (u : ZMod p).val hpos
  refine ⟨4, by norm_num, ?_⟩
  change Executes _ [((u : ZMod p).val : ℤ)] [if u = -1 then 1 else 0] _ _ _
  rcases sq_eq_one_iff.mp hs' with h | h
  · have hu : u = 1 := Units.ext h
    have hn' : u ≠ -1 := by intro hu'; exact hn (by simpa [hu'] using h)
    simpa [hn',h,ZMod.val_one] using he
  · have hu : u = -1 := Units.ext h
    have hne : (u : ZMod p).val ≠ 1 := by
      intro hval
      apply hn
      exact h.symm.trans (ZMod.val_injective p (hval.trans (ZMod.val_one p).symm))
    rw [if_pos hu]
    rwa [if_neg hne] at he

/-- Move the upper binary digits of the first argument down two positions. Cells 0 and 1
hold the read and write pointers, and cell 2 holds the one-past-the-end read address. -/
def rootTrialExponentProgram : Program :=
  [.arithmetic .add (.direct 2) (.constant 3) (.direct 2),
   .arithmetic .add (.constant 5) (.constant 0) (.direct 0),
   .arithmetic .add (.constant 3) (.constant 0) (.direct 1),
   .branch .eq (.direct 0) (.direct 2) 8,
   .arithmetic .add (.indirect 0) (.constant 0) (.indirect 1),
   .arithmetic .add (.direct 0) (.constant 1) (.direct 0),
   .arithmetic .add (.direct 1) (.constant 1) (.direct 1),
   .branch .eq (.constant 0) (.constant 0) 3,
   .arithmetic .sub (.direct 2) (.constant 5) (.direct 2),
   .arithmetic .add (.constant 0) (.constant 0) (.direct 1),
   .arithmetic .add (.constant 1) (.constant 0) (.direct 0),
   .halt]

private def memBound (B : ℕ) (m : Memory) := ∀ i, (m i).natAbs ≤ B

private theorem memBound_update {B : ℕ} {m : Memory} (hm : memBound B m)
    (i : ℕ) (z : ℤ) (hz : z.natAbs ≤ B) : memBound B (Function.update m i z) := by
  intro j
  by_cases h : j = i
  · simpa [h] using hz
  · simpa [Function.update_of_ne h] using hm j

private structure CheckedExponentRun (initial : Memory) (B fuel pc : ℕ) (m : Memory) : Prop where
  reached : run rootTrialExponentProgram ⟨0, initial⟩ fuel = some ⟨pc,m⟩
  bounded : memBound B m
  earlier : ∀ t ≤ fuel, ∀ s, run rootTrialExponentProgram ⟨0,initial⟩ t = some s →
    memBound B s.memory

private theorem CheckedExponentRun.next {initial m m' : Memory} {B fuel pc pc' : ℕ}
    (h : CheckedExponentRun initial B fuel pc m)
    (hs : step rootTrialExponentProgram ⟨pc,m⟩ = some ⟨pc',m'⟩) (hb : memBound B m') :
    CheckedExponentRun initial B (fuel+1) pc' m' := by
  have hr : run rootTrialExponentProgram ⟨0,initial⟩ (fuel+1) = some ⟨pc',m'⟩ := by
    rw [run,h.reached]
    exact hs
  refine ⟨hr,hb,?_⟩
  intro t ht s he
  by_cases le : t ≤ fuel
  · exact h.earlier t le s he
  · have eq : t = fuel+1 := by omega
    rw [eq,hr] at he
    cases Option.some.inj he
    exact hb

/-- For every two natural-number inputs with the first at least four, materialize its
quotient by four in standard signed binary format. Each copied bit takes five instructions.
The second input can have arbitrary binary length. -/
theorem rootTrialExponentProgram_executes_and_preserves (p g : ℕ) (hp : 4 ≤ p) :
    Executes rootTrialExponentProgram [(p : ℤ), (g : ℤ)] [(p / 4 : ℕ)]
      (8 + 5 * (binaryDigits (p / 4)).length) 1 1 ∧
    ∀ s, run rootTrialExponentProgram ⟨0, inputMemory [(p : ℤ), (g : ℤ)]⟩
      (7 + 5 * (binaryDigits (p / 4)).length) = some s →
      ∀ a, 3 + (binaryDigits p).length ≤ a →
        s.memory a = inputMemory [(p : ℤ), (g : ℤ)] a := by
  let input : List ℤ := [(p : ℤ),(g : ℤ)]
  let ds := (binaryDigits (p / 4)).map Int.ofNat
  let N := ds.length
  let B := (serialize input).length + 1
  let m := inputMemory input
  have hp0 : 0 < p := by omega
  have hq : 0 < p / 4 := by omega
  have hdigits : binaryDigits p = p % 2 :: (p / 2) % 2 :: binaryDigits (p / 4) := by
    simp only [binaryDigits, if_neg hp0.ne', if_neg hq.ne']
    rw [Nat.digits_def' (by decide) hp0, Nat.digits_def' (by decide) (show 0 < p/2 by omega)]
    simp [Nat.div_div_eq_div_mul]
  have hser : serialize input = [2, 0, (N : ℤ)+2, (p%2 : ℕ), ((p/2)%2 : ℕ)] ++
      ds ++ serializeInteger g := by
    simp [input,serialize,serializeInteger,hdigits,ds,N]
    omega
  have hout : serialize [((p/4 : ℕ) : ℤ)] = [1,0,(N : ℤ)] ++ ds := by
    dsimp only [N,ds]
    generalize p / 4 = q
    simp [serialize,serializeInteger]
  have hN : N + 5 ≤ B := by
    dsimp [B]
    rw [hser]
    simp [N]
    omega
  have hmem2 : m 2 = (N : ℤ) + 2 := by simp [m,inputMemory,hser]
  have horig (j : ℕ) (hj : j < N) : m (5+j) = ds.getD j 0 := by
    dsimp only [m,inputMemory]
    rw [hser]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (show j < ds.length from hj),
      Nat.add_comm 5 j]
  have hdBound (n : ℕ) (z : ℕ) (hz : z ∈ binaryDigits n) : z ≤ 1 := by
    by_cases h : n = 0
    · simp [binaryDigits,h] at hz
      omega
    · have := Nat.digits_lt_base (by decide : 1 < 2) (by simpa [binaryDigits,h] using hz)
      omega
  have hm : memBound B m := by
    intro i
    change ((serialize input).getD i 0).natAbs ≤ B
    by_cases hi : i < (serialize input).length
    · rw [← List.getElem_eq_getD (h := hi)]
      have hz := List.getElem_mem hi
      generalize (serialize input)[i] = z at hz ⊢
      rw [hser, List.mem_append, List.mem_append] at hz
      rcases hz with (header | digit) | tail
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at header
        rcases header with rfl | rfl | rfl | rfl | rfl <;>
          simp [Int.natAbs_of_nonneg] <;> omega
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp digit
        have := hdBound _ _ hv
        change v ≤ B
        omega
      · have htail : serializeInteger (g : ℤ) =
            [0, ((binaryDigits g).length : ℤ)] ++ (binaryDigits g).map Int.ofNat := by
          simp [serializeInteger]
        have hg : (binaryDigits g).length ≤ B := by
          dsimp only [B]
          rw [hser, htail]
          simp
          omega
        rw [htail, List.mem_append] at tail
        rcases tail with header | digit
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at header
          rcases header with rfl | rfl <;> simp <;> omega
        · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp digit
          have := hdBound _ _ hv
          change v ≤ B
          omega
    · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt hi)]
  have start : CheckedExponentRun m B 0 0 m := by
    refine ⟨rfl,hm,?_⟩
    intro t ht s hu
    have he : t = 0 := by omega
    subst t
    cases Option.some.inj hu
    exact hm
  let init₂ := Function.update m 2 ((N : ℤ)+5)
  let init₀ := Function.update init₂ 0 5
  let init₁ := Function.update init₀ 1 3
  have in1 : CheckedExponentRun m B 1 1 init₂ := by
    apply start.next
    · simp [step,rootTrialExponentProgram,IntRAM.read,arithmetic,address,hmem2,init₂]
      ring
    · apply memBound_update hm
      change N + 5 ≤ B
      exact hN
  have in2 : CheckedExponentRun m B 2 2 init₀ :=
    in1.next (by rfl) (memBound_update in1.bounded 0 5 (by change 5 ≤ B; omega))
  have in3 : CheckedExponentRun m B 3 3 init₁ :=
    in2.next (by rfl) (memBound_update in2.bounded 1 3 (by change 3 ≤ B; omega))
  have loop (i : ℕ) (hi : i ≤ N) : ∃ mem : Memory,
      CheckedExponentRun m B (3+5*i) 3 mem ∧
      mem 0 = (5+i : ℕ) ∧ mem 1 = (3+i : ℕ) ∧ mem 2 = (N+5 : ℕ) ∧
      (∀ j < i, mem (3+j) = ds.getD j 0) ∧
      (∀ j, i ≤ j → mem (5+j) = m (5+j)) := by
    induction i with
    | zero =>
      refine ⟨init₁,in3,?_,?_,?_,by simp,?_⟩
      · simp [init₁,init₀]
      · simp [init₁]
      · simp [init₁,init₀,init₂]
      · intro j _
        simp [init₁,init₀,init₂,show 5+j ≠ 1 by omega,show 5+j ≠ 2 by omega,
          show 5+j ≠ 0 by omega]
    | succ i ih =>
      obtain ⟨mem,chk,h0,h1,h2,out,src⟩ := ih (by omega)
      have hn : mem 0 ≠ mem 2 := by rw [h0,h2]; omega
      have c0 : CheckedExponentRun m B (3+5*i+1) 4 mem :=
        chk.next (by simp [step,rootTrialExponentProgram,IntRAM.read,comparison,hn]) chk.bounded
      let v := ds.getD i 0
      let md := Function.update mem (3+i) v
      let ms := Function.update md 0 ((5+(i+1) : ℕ) : ℤ)
      let mt := Function.update ms 1 ((3+(i+1) : ℕ) : ℤ)
      have hv : mem (5+i) = v := (src i le_rfl).trans (horig i (by omega))
      have c1 : CheckedExponentRun m B (3+5*i+2) 5 md := by
        apply c0.next
        · simp [step,rootTrialExponentProgram,IntRAM.read,arithmetic,address,h0,h1,md,hv,
              show (0 : ℤ) ≤ 5 + i by omega,show (0 : ℤ) ≤ 3 + i by omega,
              show ((5 : ℤ)+i).toNat = 5+i by omega,show ((3 : ℤ)+i).toNat = 3+i by omega]
        · apply memBound_update chk.bounded
          rw [← hv]
          exact chk.bounded _
      have c2 : CheckedExponentRun m B (3+5*i+3) 6 ms := by
        apply c1.next
        · simp [step,rootTrialExponentProgram,IntRAM.read,arithmetic,address,ms,md,
            show 0 ≠ 3+i by omega,h0]
          ring
        · apply memBound_update c1.bounded
          change 5+(i+1) ≤ B
          omega
      have c3 : CheckedExponentRun m B (3+5*i+4) 7 mt := by
        apply c2.next
        · simp [step,rootTrialExponentProgram,IntRAM.read,arithmetic,address,mt,ms,md,
            show 1 ≠ 3+i by omega,h1]
          ring
        · apply memBound_update c2.bounded
          change 3+(i+1) ≤ B
          omega
      have c4 : CheckedExponentRun m B (3+5*i+5) 3 mt := c3.next (by rfl) c3.bounded
      refine ⟨mt,?_,?_,?_,?_,?_,?_⟩
      · convert c4 using 1 <;> omega
      · simp [mt,ms]
      · simp [mt]
      · simp [mt,ms,md, show 2 ≠ 3+i by omega,h2]
      · intro j hj
        by_cases hji : j = i
        · subst j
          simp [mt,ms,md,show 3+i ≠ 1 by omega,show 3+i ≠ 0 by omega,v]
        · simpa [mt,ms,md,show 3+j ≠ 1 by omega,show 3+j ≠ 0 by omega,
            hji, Function.update_of_ne (show 3+j ≠ 3+i by omega)] using out j (by omega)
      · intro j hj
        simpa [mt,ms,md,show 5+j ≠ 1 by omega,show 5+j ≠ 0 by omega,
          show 5+j ≠ 3+i by omega] using src j (by omega)
  obtain ⟨mem,chk,h0,h1,h2,out,tail⟩ := loop N le_rfl
  have hsame : mem 0 = mem 2 := by rw [h0,h2]; omega
  have c0 : CheckedExponentRun m B (3+5*N+1) 8 mem :=
    chk.next (by simp [step,rootTrialExponentProgram,IntRAM.read,comparison,hsame]) chk.bounded
  let final₂ := Function.update mem 2 (N : ℤ)
  let final₁ := Function.update final₂ 1 0
  let final₀ := Function.update final₁ 0 1
  have c1 : CheckedExponentRun m B (3+5*N+2) 9 final₂ := by
    apply c0.next
    · simp [step,rootTrialExponentProgram,IntRAM.read,arithmetic,address,final₂,h2]
    · apply memBound_update chk.bounded
      change N ≤ B
      omega
  have c2 : CheckedExponentRun m B (3+5*N+3) 10 final₁ :=
    c1.next (by rfl) (memBound_update c1.bounded 1 0 (by simp))
  have c3 : CheckedExponentRun m B (3+5*N+4) 11 final₀ :=
    c2.next (by rfl) (memBound_update c2.bounded 0 1 (by change 1 ≤ B; omega))
  constructor
  · refine ⟨3+5*N+4, ⟨11,final₀⟩,?_, c3.reached,rfl,?_,?_⟩
    · change 8+5*(binaryDigits (p/4)).length = _
      simp [N,ds]
      omega
    · intro i hi
      rw [hout] at hi ⊢
      change final₀ i = _
      rcases i with _ | _ | _ | j
      · simp [final₀]
      · simp [final₀,final₁]
      · simp [final₀,final₁,final₂]
      · change final₀ (j+3) = ds.getD j 0
        have hj : j < N := by simp [N] at hi ⊢; omega
        simpa [final₀,final₁,final₂,show j+3 ≠ 0 by omega,show j+3 ≠ 1 by omega,
          show j+3 ≠ 2 by omega, show 3+j ≠ 1 by omega, show 3+j ≠ 2 by omega, Nat.add_comm j 3] using out j hj
    · intro t ht s hs i
      have hz := c3.earlier t ht s hs i
      change (s.memory i).natAbs ≤ (serialize input).length + 1 at hz
      change (s.memory i).natAbs ≤ 1 * ((serialize input).length+t+1)^1
      simp only [one_mul,pow_one]
      omega
  · intro s hrun a ha
    have he : 7 + 5 * (binaryDigits (p / 4)).length = 3+5*N+4 := by simp [N,ds]; omega
    rw [he,c3.reached] at hrun
    cases Option.some.inj hrun
    have hstart : 3 + (binaryDigits p).length = 5 + N := by
      rw [hdigits]
      simp [N,ds]
      omega
    let j := a - 5
    have haj : a = 5+j := by dsimp [j]; omega
    have hj : N ≤ j := by dsimp [j]; omega
    change final₀ a = m a
    rw [haj]
    simpa [final₀,final₁,final₂,show 5+j ≠ 0 by omega,show 5+j ≠ 1 by omega,
      show 5+j ≠ 2 by omega] using tail j hj

/-- From the genuine pair of inputs, produce the source's modular-power exponent in time
linear in the bit length of the modulus. -/
theorem rootTrialExponentProgram_trial {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    (gamma : (ZMod p)ˣ) :
    ComputesWithin rootTrialExponentProgram [(p : ℤ), ((gamma : ZMod p).val : ℤ)]
      [(((p-1)/4 : ℕ) : ℤ)] (13 * (bitLength p : ℝ)) 1 1 := by
  have hp := (Fact.out : p.Prime).two_le
  have hlarge : 4 ≤ p := by omega
  have heq : (p-1)/4 = p/4 := by omega
  rw [heq]
  have hlen : (binaryDigits (p/4)).length ≤ bitLength (p : ℤ) := by
    have hq : p/4 ≠ 0 := by omega
    simp only [binaryDigits,if_neg hq,bitLength,Int.natAbs_natCast]
    refine le_trans ?_ (le_max_right _ _)
    exact (Nat.digits_length_le_iff (by decide) _).mpr
      (lt_of_le_of_lt (Nat.div_le_self ..) (Nat.lt_size_self p))
  have hbit : 1 ≤ bitLength (p : ℤ) := le_max_left _ _
  refine ⟨_,?_,(rootTrialExponentProgram_executes_and_preserves p _ hlarge).1⟩
  exact_mod_cast (show 8 + 5 * (binaryDigits (p/4)).length ≤ 13 * bitLength (p : ℤ) by omega)

/-- A binary digit, extended by zero beyond the usual representation. -/
private def columnBit (a i : ℕ) : ℕ := a / 2 ^ i % 2

/-- One column in a binary addition with a one-bit multiplier and a carry. -/
private theorem column_add_step (a p e c z i : ℕ) (he : e ≤ 1) (hc : c ≤ 1)
    (h : z / 2 ^ i = a / 2 ^ i + e * (p / 2 ^ i) + c) :
    let t := columnBit a i + e * columnBit p i + c
    t % 2 = columnBit z i ∧ t / 2 ≤ 1 ∧
      z / 2 ^ (i+1) = a / 2 ^ (i+1) + e * (p / 2 ^ (i+1)) + t/2 := by
  dsimp only [columnBit]
  rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
    ← Nat.div_div_eq_div_mul]
  rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl <;> simp at h ⊢ <;> omega

private theorem binaryDigits_getD (a i : ℕ) :
    (binaryDigits a).getD i 0 = columnBit a i := by
  by_cases h : a = 0
  · subst a
    cases i <;> simp [binaryDigits, columnBit, List.getD]
  · simpa [binaryDigits,h,columnBit] using Nat.getD_digits a i (by decide : 2 ≤ 2)

/-- The data registers contain only pointers, a loop counter, or single-bit carry data.
Each twelve-instruction loop copies one column of a + (a mod 2) p. Its low bit is
discarded and its final carry supplies the last bit of the modular half. -/
def modularHalfColumns : Program :=
  [.branch .eq (.direct 3) (.constant 0) 13,
   .arithmetic .mul (.indirect 0) (.direct 4) (.direct 6),
   .arithmetic .add (.direct 6) (.indirect 1) (.direct 6),
   .arithmetic .add (.direct 6) (.direct 5) (.direct 6),
   .arithmetic .div (.direct 6) (.constant 2) (.direct 5),
   .arithmetic .mul (.direct 5) (.constant 2) (.direct 7),
   .arithmetic .sub (.direct 6) (.direct 7) (.indirect 2),
   .arithmetic .add (.direct 0) (.constant 1) (.direct 0),
   .arithmetic .add (.direct 1) (.constant 1) (.direct 1),
   .arithmetic .add (.direct 2) (.constant 1) (.direct 2),
   .arithmetic .sub (.direct 3) (.constant 1) (.direct 3),
   .branch .eq (.constant 0) (.constant 0) 0,
   .halt,
   .arithmetic .add (.direct 5) (.constant 0) (.indirect 2),
   .halt]

private abbrev columnBound (B : ℕ) (mem : Memory) := ∀ j, (mem j).natAbs ≤ B

private theorem columnBound_set {B : ℕ} {mem : Memory} (h : columnBound B mem) (j : ℕ)
    (x : ℤ) (hx : x.natAbs ≤ B) : columnBound B (Function.update mem j x) := by
  intro i
  by_cases hi : i = j
  · simpa [hi] using hx
  · simpa [Function.update_of_ne hi] using h i

private structure ColumnRun (initial : Memory) (B t pc : ℕ) (mem : Memory) (code : Program := modularHalfColumns) : Prop where
  run_eq : run code ⟨0, initial⟩ t = some ⟨pc, mem⟩
  memory_bound : columnBound B mem
  prefix_bound : ∀ k ≤ t, ∀ s, run code ⟨0, initial⟩ k = some s →
    columnBound B s.memory

private theorem ColumnRun.next {code : Program} {initial m m' : Memory} {B t pc pc' : ℕ}
    (h : ColumnRun initial B t pc m code)
    (hs : step code ⟨pc,m⟩ = some ⟨pc',m'⟩) (hb : columnBound B m') :
    ColumnRun initial B (t+1) pc' m' code := by
  have he : run code ⟨0,initial⟩ (t+1) = some ⟨pc', m'⟩ := by
    rw [run, h.run_eq]
    exact hs
  refine ⟨he, hb, ?_⟩
  intro k hk s hs
  by_cases hle : k ≤ t
  · exact h.prefix_bound k hle s hs
  · have hk' : k = t+1 := by omega
    rw [hk', he] at hs
    cases Option.some.inj hs
    exact hb


private theorem ColumnRun.column {initial m : Memory} {B t : ℕ} (run0 : ColumnRun initial B t 0 m)
    (pa aa dst left e c u v : ℕ)
    (hpa : m 0 = pa) (haa : m 1 = aa) (hds : m 2 = dst) (hleft : m 3 = left)
    (he : m 4 = e) (hc : m 5 = c) (hu : m pa = u) (hv : m aa = v)
    (hP : 8 ≤ pa) (hA : 8 ≤ aa) (hD : 8 ≤ dst) (hleft0 : 0 < left)
    (hPB : pa + 1 ≤ B) (hAB : aa + 1 ≤ B) (hDB : dst + 1 ≤ B) (hLB : left ≤ B)
    (eb : e ≤ 1) (cb : c ≤ 1) (ub : u ≤ 1) (vb : v ≤ 1) :
    let total := u * e + v + c
    ∃ m', ColumnRun initial B (t + 12) 0 m' ∧
      m' 0 = (pa+1 : ℕ) ∧ m' 1 = (aa+1 : ℕ) ∧ m' 2 = (dst+1 : ℕ) ∧
      m' 3 = (left-1 : ℕ) ∧ m' 4 = (e : ℤ) ∧ m' 5 = (total/2 : ℕ) ∧
      ∀ j, 8 ≤ j → m' j = if j = dst then ((total % 2 : ℕ) : ℤ) else m j := by
  let product := u * e
  let part := product + v
  let total := part + c
  let q := total / 2
  let sub := 2*q
  let r := total % 2
  have hprod : product ≤ 1 := by dsimp [product]; nlinarith
  have hpart : part ≤ 2 := by dsimp [part]; omega
  have htotal : total ≤ 3 := by dsimp [total]; omega
  have hq : q ≤ 1 := by dsimp [q]; omega
  have hsub : sub ≤ 2 := by dsimp [sub]; omega
  have hr : r ≤ 1 := by dsimp [r]; omega
  have subEq : (total : ℤ) - (sub : ℤ) = (r : ℤ) := by dsimp [sub,q,r]; omega
  have divEq : Int.fdiv (total : ℤ) 2 = (q : ℤ) := by
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide)]
    exact (Int.natCast_ediv ..).symm
  have lsub : (left : ℤ) - 1 = ((left-1 : ℕ) : ℤ) := by omega
  have nz : (left : ℤ) ≠ 0 := by omega
  have ck1 : ColumnRun initial B (t+1) 1 m := by
    apply run0.next
    · simp [step, modularHalfColumns, IntRAM.read, arithmetic, address, comparison, hleft, hleft0.ne']
    · exact run0.memory_bound
  let m2 := Function.update m 6 ((product : ℕ) : ℤ)
  have ck2 : ColumnRun initial B (t+2) 2 m2 := by
    apply ck1.next
    · simp [step, modularHalfColumns, IntRAM.read, arithmetic, address, comparison, m2, hpa,hu,he,product]
    · apply columnBound_set ck1.memory_bound
      change product ≤ B
      omega
  let m3 := Function.update m2 6 ((part : ℕ) : ℤ)
  have ck3 : ColumnRun initial B (t+3) 3 m3 := by
    apply ck2.next
    · simp [step, modularHalfColumns, IntRAM.read, arithmetic, address, comparison, m3, m2, haa, hv, part, show aa ≠ 6 by omega]
    · apply columnBound_set ck2.memory_bound
      change part ≤ B
      omega
  let m4 := Function.update m3 6 ((total : ℕ) : ℤ)
  have ck4 : ColumnRun initial B (t+4) 4 m4 := by
    apply ck3.next
    · simp [step, modularHalfColumns, IntRAM.read, arithmetic, address, comparison, m4, m3, m2, hc, total]
    · apply columnBound_set ck3.memory_bound
      change total ≤ B
      omega
  let m5 := Function.update m4 5 ((q : ℕ) : ℤ)
  have ck5 : ColumnRun initial B (t+5) 5 m5 := by
    apply ck4.next
    · simp [step, modularHalfColumns, IntRAM.read, arithmetic, address, comparison, m5, m4, m3, m2, divEq]
    · apply columnBound_set ck4.memory_bound
      change q ≤ B
      omega
  let m6 := Function.update m5 7 ((sub : ℕ) : ℤ)
  have ck6 : ColumnRun initial B (t+6) 6 m6 := by
    apply ck5.next
    · simp [step, modularHalfColumns, IntRAM.read, arithmetic, address, comparison, m6, m5, m4, m3, m2, sub, mul_comm]
    · apply columnBound_set ck5.memory_bound
      change sub ≤ B
      omega
  let m7 := Function.update m6 dst ((r : ℕ) : ℤ)
  have ck7 : ColumnRun initial B (t+7) 7 m7 := by
    apply ck6.next
    · simp [step, modularHalfColumns, IntRAM.read, arithmetic, address, comparison, m7, m6, m5, m4, m3, m2, hds, subEq]
    · apply columnBound_set ck6.memory_bound
      change r ≤ B
      omega
  let m8 := Function.update m7 0 (((pa+1) : ℕ) : ℤ)
  have ck8 : ColumnRun initial B (t+8) 8 m8 := by
    apply ck7.next
    · simp [step, modularHalfColumns, IntRAM.read, arithmetic, address, comparison, m8, m7, m6, m5, m4, m3, m2, hpa, show 0 ≠ dst by omega]
    · apply columnBound_set ck7.memory_bound
      change (pa+1) ≤ B
      omega
  let m9 := Function.update m8 1 (((aa+1) : ℕ) : ℤ)
  have ck9 : ColumnRun initial B (t+9) 9 m9 := by
    apply ck8.next
    · simp [step, modularHalfColumns, IntRAM.read, arithmetic, address, comparison, m9, m8, m7, m6, m5, m4, m3, m2, haa, show 1 ≠ dst by omega]
    · apply columnBound_set ck8.memory_bound
      change (aa+1) ≤ B
      omega
  let m10 := Function.update m9 2 (((dst+1) : ℕ) : ℤ)
  have ck10 : ColumnRun initial B (t+10) 10 m10 := by
    apply ck9.next
    · simp [step, modularHalfColumns, IntRAM.read, arithmetic, address, comparison, m10, m9, m8, m7, m6, m5, m4, m3, m2, hds, show 2 ≠ dst by omega]
    · apply columnBound_set ck9.memory_bound
      change (dst+1) ≤ B
      omega
  let m11 := Function.update m10 3 (((left-1) : ℕ) : ℤ)
  have ck11 : ColumnRun initial B (t+11) 11 m11 := by
    apply ck10.next
    · simp [step, modularHalfColumns, IntRAM.read, arithmetic, address, comparison, m11, m10, m9, m8, m7, m6, m5, m4, m3, m2, hleft,lsub,show 3 ≠ dst by omega]
    · apply columnBound_set ck10.memory_bound
      change (left-1) ≤ B
      omega
  have ck12 : ColumnRun initial B (t+12) 0 m11 := by
    apply ck11.next
    · rfl
    · exact ck11.memory_bound
  refine ⟨m11, ck12, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [m11,m10,m9,m8]
  · simp [m11,m10,m9]
  · simp [m11,m10]
  · simp [m11]
  · simp [m11,m10,m9,m8,m7,m6,m5,m4,m3,m2, show 4 ≠ dst by omega,he]
  · simp [m11,m10,m9,m8,m7,m6,m5, show 5 ≠ dst by omega,q,total,part,product]
  · intro j hj
    by_cases eq : j = dst
    · subst j
      simp [m11,m10,m9,m8,m7,show dst ≠ 3 by omega,show dst ≠ 2 by omega,
        show dst ≠ 1 by omega,show dst ≠ 0 by omega,r,total,part,product]
    · simp [m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,eq,
        show j ≠ 0 by omega,show j ≠ 1 by omega,show j ≠ 2 by omega,
        show j ≠ 3 by omega,show j ≠ 5 by omega,show j ≠ 6 by omega,show j ≠ 7 by omega]

/-- Run on two disjoint, zero-extended little-endian input arrays. No register holds
either whole operand. At exit, addresses D+1 through D+w contain the w bits of
(a + (a mod 2) p)/2. -/
private theorem modularHalfColumns_run (p a w P A D B : ℕ) (mem : Memory)
    (wp : p < 2 ^ w) (ap : a < p)
    (P8 : 8 ≤ P) (A8 : 8 ≤ A) (D8 : 8 ≤ D) (Pd : P+w ≤ D) (Ad : A+w ≤ D)
    (Dh : D+w ≤ B) (hm : columnBound B mem)
    (ptrP : mem 0 = P) (ptrA : mem 1 = A) (ptrD : mem 2 = D) (count : mem 3 = w)
    (flag : mem 4 = (a % 2 : ℕ)) (carry : mem 5 = 0)
    (pBits : ∀ j < w, mem (P+j) = (columnBit p j : ℤ))
    (aBits : ∀ j < w, mem (A+j) = (columnBit a j : ℤ)) :
    ∃ final, run modularHalfColumns ⟨0,mem⟩ (12*w+2) = some ⟨14,final⟩ ∧
      (∀ j < w, final (D+1+j) = (columnBit ((a+(a%2)*p)/2) j : ℤ)) ∧
      (∀ t ≤ 12*w+2, ∀ s, run modularHalfColumns ⟨0,mem⟩ t = some s → columnBound B s.memory) := by
  let e := a % 2
  let z := a+e*p
  have eb : e ≤ 1 := by dsimp [e]; omega
  have base : ColumnRun mem B 0 0 mem := by
    refine ⟨rfl,hm,?_⟩
    intro k hk s hs
    have eq : k = 0 := by omega
    subst k
    cases Option.some.inj hs
    exact hm
  have loop (i : ℕ) (hi : i ≤ w) :
      ∃ m' c, ColumnRun mem B (12*i) 0 m' ∧ c ≤ 1 ∧
        z / 2^i = a / 2^i + e*(p / 2^i) + c ∧
        m' 0 = (P+i : ℕ) ∧ m' 1 = (A+i : ℕ) ∧ m' 2 = (D+i : ℕ) ∧
        m' 3 = (w-i : ℕ) ∧ m' 4 = (e : ℤ) ∧ m' 5 = (c : ℤ) ∧
        (∀ j < i, m' (D+j) = (columnBit z j : ℤ)) ∧
        (∀ j < w, m' (P+j) = (columnBit p j : ℤ) ∧ m' (A+j) = (columnBit a j : ℤ)) := by
    induction i with
    | zero =>
      simpa [z] using (show ∃ m' c, ColumnRun mem B 0 0 m' ∧ c ≤ 1 ∧ z = a+e*p+c ∧
          m' 0 = (P : ℤ) ∧ m' 1 = (A : ℤ) ∧ m' 2 = (D : ℤ) ∧ m' 3 = (w : ℤ) ∧
          m' 4 = (e : ℤ) ∧ m' 5 = (c : ℤ) ∧ ∀ j < w,
            m' (P+j) = (columnBit p j : ℤ) ∧ m' (A+j) = (columnBit a j : ℤ) from
        ⟨mem,0,base,by decide,by simp [z],ptrP,ptrA,ptrD,count,flag,carry,
          fun j hj ↦ ⟨pBits j hj,aBits j hj⟩⟩)
    | succ i ih =>
      obtain ⟨m', c, run0, cb, eq, hP, hA, hD, hL, he, hc, old, src⟩ := ih (by omega)
      have hb (x : ℕ) : columnBit x i ≤ 1 := by unfold columnBit; omega
      obtain ⟨m'', run', p', a', d', l', e', c', hiMem⟩ :=
        run0.column (P+i) (A+i) (D+i) (w-i) e c (columnBit p i) (columnBit a i)
          hP hA hD hL he hc (src i (by omega)).1 (src i (by omega)).2
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) eb cb (hb _) (hb _)
      obtain ⟨digit,qb,next⟩ := column_add_step a p e c z i eb cb eq
      rw [mul_comm (columnBit p i) e, add_comm (e*columnBit p i) (columnBit a i)] at c' hiMem
      refine ⟨m'',_,?_,qb,next,?_,?_,?_,?_,e',c',?_,?_⟩
      · convert run' using 1 <;> omega
      · simpa only [Nat.add_assoc] using p'
      · simpa only [Nat.add_assoc] using a'
      · simpa only [Nat.add_assoc] using d'
      · rw [l']
        congr 1
      · intro j hj
        rw [hiMem _ (by omega)]
        by_cases ji : j = i
        · subst j
          simp [digit]
        · rw [if_neg (by omega)]
          exact old j (by omega)
      · intro j hj
        rw [hiMem _ (by omega), hiMem (A+j) (by omega), if_neg (by omega), if_neg (by omega)]
        exact src j hj
  obtain ⟨mx,c,step0,cb,hq,hP,hA,hD,hL,he,hc,bits,src⟩ := loop w le_rfl
  have cc : z / 2 ^ w = c := by
    rw [Nat.div_eq_of_lt wp, Nat.div_eq_of_lt (ap.trans wp)] at hq
    simpa using hq
  have hz : mx 3 = 0 := by simpa using hL
  have stop : ColumnRun mem B (12*w+1) 13 mx :=
    step0.next (by simp [step,modularHalfColumns,IntRAM.read,comparison,hz]) step0.memory_bound
  let final := Function.update mx (D+w) (c : ℤ)
  have endRun : ColumnRun mem B (12*w+2) 14 final := by
    apply stop.next
    · simp [step,modularHalfColumns,IntRAM.read,arithmetic,address,final,hD,hc,
        show 0 ≤ (D : ℤ)+w by positivity, show ((D : ℤ)+w).toNat = D+w by omega]
    · apply columnBound_set stop.memory_bound
      change c ≤ B
      omega
  refine ⟨final,endRun.run_eq,?_,endRun.prefix_bound⟩
  intro j hj
  have bitEq : columnBit (z/2) j = columnBit z (j+1) := by
    simp only [columnBit,Nat.div_div_eq_div_mul,pow_succ, Nat.mul_comm (2:ℕ) (2^j)]
  change final (D+1+j) = (columnBit (z/2) j : ℤ)
  rw [bitEq,show D+1+j = D+(j+1) by omega]
  by_cases last : j+1 = w
  · rw [last]
    simp [final,columnBit,cc,Nat.mod_eq_of_lt (by omega : c<2)]
  · simpa [final, Function.update_of_ne (show D+(j+1) ≠ D+w by omega)] using bits (j+1) (by omega)

/-- Prepare the two digits arrays from the ordinary signed input [p,a]. The second
operand is last, so reads beyond its last digit return zero. Save both arrays
before reusing the low input addresses as registers. -/
def modularHalfSetup : Program :=
  [.arithmetic .add (.constant 3) (.constant 0) (.direct 0),
   .arithmetic .mul (.direct 2) (.constant 3) (.direct 1),
   .arithmetic .add (.direct 1) (.constant 32) (.direct 1),
   .arithmetic .mul (.direct 2) (.constant 2) (.direct 2),
   .arithmetic .add (.direct 2) (.constant 5) (.direct 2),
   .branch .eq (.direct 0) (.direct 2) 10,
   .arithmetic .add (.indirect 0) (.constant 0) (.indirect 1),
   .arithmetic .add (.direct 0) (.constant 1) (.direct 0),
   .arithmetic .add (.direct 1) (.constant 1) (.direct 1),
   .branch .eq (.constant 0) (.constant 0) 5,
   .arithmetic .sub (.direct 2) (.constant 5) (.direct 2),
   .arithmetic .div (.direct 2) (.constant 2) (.direct 3),
   .arithmetic .mul (.direct 3) (.constant 3) (.direct 0),
   .arithmetic .add (.direct 0) (.constant 32) (.direct 0),
   .arithmetic .add (.direct 0) (.direct 3) (.direct 1),
   .arithmetic .add (.direct 1) (.constant 2) (.direct 1),
   .arithmetic .add (.direct 1) (.direct 3) (.direct 2),
   .arithmetic .add (.direct 2) (.constant 1) (.direct 2),
   .arithmetic .add (.indirect 1) (.constant 0) (.direct 4),
   .arithmetic .add (.constant 0) (.constant 0) (.direct 5)]

private theorem modularHalfSetup_run (p a : ℕ) (wp : 0 < p) (ap : a < p) :
    let w := (binaryDigits p).length
    let P := 3*w+32
    let A := P+w+2
    let D := A+w+1
    let m := inputMemory [(p : ℤ),(a : ℤ)]
    ∃ mem, ColumnRun m (D+w) (10*w+26) 20 mem modularHalfSetup ∧
      mem 0 = (P : ℤ) ∧ mem 1 = (A : ℤ) ∧ mem 2 = (D : ℤ) ∧
      mem 3 = (w : ℤ) ∧ mem 4 = (a%2 : ℕ) ∧ mem 5 = 0 ∧
      (∀ j < w, mem (P+j) = (columnBit p j : ℤ)) ∧
      (∀ j < w, mem (A+j) = (columnBit a j : ℤ)) := by
  let m := inputMemory [(p : ℤ),(a : ℤ)]
  let w := (binaryDigits p).length
  let P := 3*w+32
  let A := P+w+2
  let D := A+w+1
  let B := D+w
  have wpos : 0 < w := by simp [w,binaryDigits,wp.ne',Nat.length_digits 2 p (by decide) wp.ne']
  have wfit : p < 2^w := (Nat.digits_length_le_iff (by decide) _).mp
    (by simp [w,binaryDigits,wp.ne'])
  have wa : (binaryDigits a).length ≤ w := by
    by_cases ha : a = 0
    · simp [ha,binaryDigits]; omega
    · simpa [binaryDigits,ha] using (Nat.digits_length_le_iff (k := w) (by decide : 1<2) a).mpr
        (ap.trans wfit)
  have hser : serialize [(p : ℤ),(a : ℤ)] =
      [2,0,(w : ℤ)] ++ ((binaryDigits p).map Int.ofNat ++
        ([0,((binaryDigits a).length : ℤ)] ++ (binaryDigits a).map Int.ofNat)) := by
    simp [serialize,serializeInteger,w]
  have header : m 2 = (w : ℤ) := by simp [m,inputMemory,hser]
  have pDigit (j : ℕ) (hj : j < w) : m (3+j) = (columnBit p j : ℤ) := by
    rw [←binaryDigits_getD]
    change (serialize [(p : ℤ),(a : ℤ)]).getD (3+j) 0 = _
    rw [hser,Nat.add_comm 3 j]
    change (((binaryDigits p).map Int.ofNat) ++ _).getD j 0 = _
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa [w] using hj :
      j < ((binaryDigits p).map Int.ofNat).length),List.getElem?_map]
    cases (binaryDigits p)[j]? <;> rfl
  have aDigit (j : ℕ) : m ((3+w+2)+j) = (columnBit a j : ℤ) := by
    rw [←binaryDigits_getD]
    change (serialize [(p : ℤ),(a : ℤ)]).getD _ 0 = _
    rw [hser,show (3+w+2)+j = (w+2+j)+3 by omega]
    change (((binaryDigits p).map Int.ofNat) ++ _).getD (w+2+j) 0 = _
    simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right
      (show ((binaryDigits p).map Int.ofNat).length ≤ w+2+j by simp [w]; omega),List.length_map]
    rw [show w+2+j-(binaryDigits p).length = j+2 by dsimp [w]; omega]
    change (((binaryDigits a).map Int.ofNat)[j]?).getD 0 = _
    simp only [List.getElem?_map]
    cases (binaryDigits a)[j]? <;> rfl
  have bge : 6*w+35 ≤ B := by dsimp [B,D,A,P]; omega
  have bounded : columnBound B m := by
    intro j
    by_cases hj0 : j < 3
    · interval_cases j <;> simp [m,inputMemory,hser] <;> omega
    · by_cases hjp : j < 3+w
      · rw [show j = 3+(j-3) by omega,pDigit _ (by omega)]
        change columnBit p (j-3) ≤ B
        dsimp [columnBit]; omega
      · by_cases hja : 3+w+2 ≤ j
        · rw [show j = (3+w+2)+(j-(3+w+2)) by omega,aDigit]
          change columnBit a (j-(3+w+2)) ≤ B
          dsimp [columnBit]; omega
        · have hh : j = 3+w ∨ j = 3+w+1 := by omega
          rcases hh with rfl | rfl <;> simp [m,inputMemory,hser,
            show 3+w=w+3 by omega,show w+3+1=(w+1)+3 by omega,
            List.getD_eq_getElem?_getD,List.getElem?_append_right, w] <;> omega
  have start : ColumnRun m B 0 0 m modularHalfSetup := by
    refine ⟨rfl,bounded,?_⟩
    intro k hk s hs
    have eq : k = 0 := by omega
    subst k
    cases Option.some.inj hs
    exact bounded
  let pre1 := Function.update m 0 ((3 : ℕ) : ℤ)
  have runpre1 : ColumnRun m B (1) 1 pre1 modularHalfSetup := by
    apply start.next
    · simp [step, modularHalfSetup, IntRAM.read, arithmetic, address, pre1,header,P] <;> ring
    · apply columnBound_set start.memory_bound
      change 3 ≤ B
      try dsimp only [P,A,D] at *
      omega
  let pre2 := Function.update pre1 1 ((3*w : ℕ) : ℤ)
  have runpre2 : ColumnRun m B (2) 2 pre2 modularHalfSetup := by
    apply runpre1.next
    · simp [step, modularHalfSetup, IntRAM.read, arithmetic, address, pre2,pre1,header,P] <;> ring
    · apply columnBound_set runpre1.memory_bound
      change 3*w ≤ B
      try dsimp only [P,A,D] at *
      omega
  let pre3 := Function.update pre2 1 ((P : ℕ) : ℤ)
  have runpre3 : ColumnRun m B (3) 3 pre3 modularHalfSetup := by
    apply runpre2.next
    · simp [step, modularHalfSetup, IntRAM.read, arithmetic, address, pre3,pre2,pre1,header,P] <;> ring
    · apply columnBound_set runpre2.memory_bound
      change P ≤ B
      try dsimp only [P,A,D] at *
      omega
  let pre4 := Function.update pre3 2 ((2*w : ℕ) : ℤ)
  have runpre4 : ColumnRun m B (4) 4 pre4 modularHalfSetup := by
    apply runpre3.next
    · simp [step, modularHalfSetup, IntRAM.read, arithmetic, address, pre4,pre3,pre2,pre1,header,P] <;> ring
    · apply columnBound_set runpre3.memory_bound
      change 2*w ≤ B
      try dsimp only [P,A,D] at *
      omega
  let pre5 := Function.update pre4 2 ((2*w+5 : ℕ) : ℤ)
  have runpre5 : ColumnRun m B (5) 5 pre5 modularHalfSetup := by
    apply runpre4.next
    · simp [step, modularHalfSetup, IntRAM.read, arithmetic, address, pre5,pre4,pre3,pre2,pre1,header,P] <;> ring
    · apply columnBound_set runpre4.memory_bound
      change 2*w+5 ≤ B
      try dsimp only [P,A,D] at *
      omega
  let L := 2*w+2
  have iter (i : ℕ) (hi : i ≤ L) : ∃ mem,
      ColumnRun m B (5+5*i) 5 mem modularHalfSetup ∧
      mem 0 = (3+i : ℕ) ∧ mem 1 = (P+i : ℕ) ∧ mem 2 = (2*w+5 : ℕ) ∧
      (∀ j < i, mem (P+j) = m (3+j)) ∧
      (∀ j < L, mem (3+j) = m (3+j)) := by
    induction i with
    | zero =>
      refine ⟨pre5,runpre5,?_,?_,?_,by simp,?_⟩
      · simp [pre5,pre4,pre3,pre2,pre1]
      · simp [pre5,pre4,pre3]
      · simp [pre5]
      · intro j _
        simp [pre5,pre4,pre3,pre2,pre1,show 3+j ≠ 0 by omega,show 3+j ≠ 1 by omega,
          show 3+j ≠ 2 by omega]
    | succ i ih =>
      obtain ⟨mem,ck,h0,h1,h2,prev,src⟩ := ih (by omega)
      have hn : mem 0 ≠ mem 2 := by rw [h0,h2]; dsimp [L] at hi; omega
      have k1 : ColumnRun m B (5+5*i+1) 6 mem modularHalfSetup :=
        ck.next (by simp [step,modularHalfSetup,IntRAM.read,comparison,hn]) ck.memory_bound
      let md := Function.update mem (P+i) (m (3+i))
      let ms := Function.update md 0 ((3+(i+1) : ℕ) : ℤ)
      let mt := Function.update ms 1 ((P+(i+1) : ℕ) : ℤ)
      have ps : 3 ≤ P := by dsimp [P]; omega
      have hv := src i (by omega)
      have k2 : ColumnRun m B (5+5*i+2) 7 md modularHalfSetup := by
        apply k1.next
        · simp [step,modularHalfSetup,IntRAM.read,arithmetic,address,h0,h1,md,hv,
            show (0 : ℤ) ≤ 3+i by omega,show (0 : ℤ) ≤ P+i by positivity,
            show ((3 : ℤ)+i).toNat = 3+i by omega,show ((P : ℤ)+i).toNat = P+i by omega]
        · exact columnBound_set ck.memory_bound _ _ (bounded _)
      have k3 : ColumnRun m B (5+5*i+3) 8 ms modularHalfSetup := by
        apply k2.next
        · simp [step,modularHalfSetup,IntRAM.read,arithmetic,address,ms,md,
            show 0 ≠ P+i by omega,h0]; ring
        · apply columnBound_set k2.memory_bound
          change 3+(i+1) ≤ B
          dsimp [L] at hi; omega
      have k4 : ColumnRun m B (5+5*i+4) 9 mt modularHalfSetup := by
        apply k3.next
        · simp [step,modularHalfSetup,IntRAM.read,arithmetic,address,mt,ms,md,
            show 1 ≠ P+i by omega,h1]; ring
        · apply columnBound_set k3.memory_bound
          change P+(i+1) ≤ B
          dsimp [P,L] at *; omega
      have k5 : ColumnRun m B (5+5*i+5) 5 mt modularHalfSetup := k4.next (by rfl) k4.memory_bound
      refine ⟨mt,?_,?_,?_,?_,?_,?_⟩
      · convert k5 using 1 <;> omega
      · simp [mt,ms]
      · simp [mt]
      · simp [mt,ms,md,show 2 ≠ P+i by omega,h2]
      · intro j hj
        by_cases e : j = i
        · subst j
          simp [mt,ms,md,show P+i ≠ 1 by omega,show P+i ≠ 0 by omega]
        · simpa [mt,ms,md, Function.update_of_ne (show P+j ≠ P+i by omega),
            show P+j ≠ 1 by omega,show P+j ≠ 0 by omega] using prev j (by omega)
      · intro j hj
        have hd : 3+j ≠ P+i := by dsimp [L,P] at *; omega
        simpa [mt,ms,md, Function.update_of_ne hd,
          show 3+j ≠ 1 by omega,show 3+j ≠ 0 by omega] using src j hj
  obtain ⟨mx,ck,h0,h1,h2,out,src⟩ := iter L le_rfl
  have heq : mx 0 = mx 2 := by rw [h0,h2]; dsimp [L]; omega
  let f := 5+5*L
  have exit : ColumnRun m B (f+1) 10 mx modularHalfSetup :=
    ck.next (by simp [step,modularHalfSetup,IntRAM.read,comparison,heq]) ck.memory_bound
  have ea (j : ℕ) (hj : j<w) : mx (A+j) = (columnBit a j : ℤ) := by
    have he := out (w+2+j) (by dsimp [L]; omega)
    rw [show A+j = P+(w+2+j) by dsimp [A]; omega, he,
      show 3+(w+2+j) = (3+w+2)+j by omega, aDigit]
  have ep (j : ℕ) (hj : j<w) : mx (P+j) = (columnBit p j : ℤ) := (out j (by dsimp [L]; omega)).trans (pDigit j hj)
  have e0 : mx A = (a%2 : ℕ) := by simpa [columnBit] using ea 0 wpos
  have dEq : Int.fdiv ((2*w : ℕ) : ℤ) 2 = (w : ℤ) := by
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide)]
    push_cast
    omega
  have A8 : 8 ≤ A := by dsimp [A,P]; omega
  have P8 : 8 ≤ P := by dsimp [P]; omega
  let post11 := Function.update mx 2 ((2*w : ℕ) : ℤ)
  have runpost11 : ColumnRun m B (f+2) 11 post11 modularHalfSetup := by
    apply exit.next
    · simp [step, modularHalfSetup, IntRAM.read, arithmetic, address, post11,h2] <;> ring
    · apply columnBound_set exit.memory_bound
      change 2*w ≤ B
      try dsimp only [P,A,D] at *
      omega
  let post12 := Function.update post11 3 ((w : ℕ) : ℤ)
  have runpost12 : ColumnRun m B (f+3) 12 post12 modularHalfSetup := by
    apply runpost11.next
    · simp [step, modularHalfSetup, IntRAM.read, arithmetic, address, post12,post11,h2,dEq] <;> ring
    · apply columnBound_set runpost11.memory_bound
      change w ≤ B
      try dsimp only [P,A,D] at *
      omega
  let post13 := Function.update post12 0 ((3*w : ℕ) : ℤ)
  have runpost13 : ColumnRun m B (f+4) 13 post13 modularHalfSetup := by
    apply runpost12.next
    · simp [step, modularHalfSetup, IntRAM.read, arithmetic, address, post13,post12,post11,h2] <;> ring
    · apply columnBound_set runpost12.memory_bound
      change 3*w ≤ B
      try dsimp only [P,A,D] at *
      omega
  let post14 := Function.update post13 0 ((P : ℕ) : ℤ)
  have runpost14 : ColumnRun m B (f+5) 14 post14 modularHalfSetup := by
    apply runpost13.next
    · simp [step, modularHalfSetup, IntRAM.read, arithmetic, address, post14,post13,post12,post11,h2,P] <;> ring
    · apply columnBound_set runpost13.memory_bound
      change P ≤ B
      try dsimp only [P,A,D] at *
      omega
  let post15 := Function.update post14 1 ((P+w : ℕ) : ℤ)
  have runpost15 : ColumnRun m B (f+6) 15 post15 modularHalfSetup := by
    apply runpost14.next
    · simp [step, modularHalfSetup, IntRAM.read, arithmetic, address, post15,post14,post13,post12,post11,h2] <;> ring
    · apply columnBound_set runpost14.memory_bound
      change P+w ≤ B
      try dsimp only [P,A,D] at *
      omega
  let post16 := Function.update post15 1 ((A : ℕ) : ℤ)
  have runpost16 : ColumnRun m B (f+7) 16 post16 modularHalfSetup := by
    apply runpost15.next
    · simp [step, modularHalfSetup, IntRAM.read, arithmetic, address, post16,post15,post14,post13,post12,post11,h2,A] <;> ring
    · apply columnBound_set runpost15.memory_bound
      change A ≤ B
      try dsimp only [P,A,D] at *
      omega
  let post17 := Function.update post16 2 ((A+w : ℕ) : ℤ)
  have runpost17 : ColumnRun m B (f+8) 17 post17 modularHalfSetup := by
    apply runpost16.next
    · simp [step, modularHalfSetup, IntRAM.read, arithmetic, address, post17,post16,post15,post14,post13,post12,post11,h2] <;> ring
    · apply columnBound_set runpost16.memory_bound
      change A+w ≤ B
      try dsimp only [P,A,D] at *
      omega
  let post18 := Function.update post17 2 ((D : ℕ) : ℤ)
  have runpost18 : ColumnRun m B (f+9) 18 post18 modularHalfSetup := by
    apply runpost17.next
    · simp [step, modularHalfSetup, IntRAM.read, arithmetic, address, post18,post17,post16,post15,post14,post13,post12,post11,h2,D] <;> ring
    · apply columnBound_set runpost17.memory_bound
      change D ≤ B
      try dsimp only [P,A,D] at *
      omega
  let post19 := Function.update post18 4 ((a%2 : ℕ) : ℤ)
  have runpost19 : ColumnRun m B (f+10) 19 post19 modularHalfSetup := by
    apply runpost18.next
    · simp [step, modularHalfSetup, IntRAM.read, arithmetic, address, post19,post18,post17,post16,post15,post14,post13,post12,post11,h2,e0,show A ≠ 2 by omega,show A ≠ 1 by omega,show A ≠ 0 by omega,show A ≠ 3 by omega] <;> ring
    · apply columnBound_set runpost18.memory_bound
      change a%2 ≤ B
      try dsimp only [P,A,D] at *
      omega
  let post20 := Function.update post19 5 ((0 : ℕ) : ℤ)
  have runpost20 : ColumnRun m B (f+11) 20 post20 modularHalfSetup := by
    apply runpost19.next
    · simp [step, modularHalfSetup, IntRAM.read, arithmetic, address, post20,post19,post18,post17,post16,post15,post14,post13,post12,post11,h2] <;> ring
    · apply columnBound_set runpost19.memory_bound
      change 0 ≤ B
      try dsimp only [P,A,D] at *
      omega
  change ∃ m', ColumnRun m B (10*w+26) 20 m' modularHalfSetup ∧
    m' 0 = (P : ℤ) ∧ m' 1 = (A : ℤ) ∧ m' 2 = (D : ℤ) ∧ m' 3 = (w : ℤ) ∧
    m' 4 = (a%2 : ℕ) ∧ m' 5 = 0 ∧ (∀ j < w, m' (P+j) = (columnBit p j : ℤ)) ∧
    (∀ j < w, m' (A+j) = (columnBit a j : ℤ))
  refine ⟨post20,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · convert runpost20 using 1 <;> dsimp [f,L] <;> omega
  · simp [post20,post19,post18,post17,post16,post15,post14]
  · simp [post20,post19,post18,post17,post16]
  · simp [post20,post19,post18]
  · simp [post20,post19,post18,post17,post16,post15,post14,post13,post12]
  · simp [post20,post19]
  · simp [post20]
  · intro j hj
    simpa [post20,post19,post18,post17,post16,post15,post14,post13,post12,post11,
      show P+j ≠ 0 by omega,show P+j ≠ 1 by omega,show P+j ≠ 2 by omega,
      show P+j ≠ 3 by omega,show P+j ≠ 4 by omega,show P+j ≠ 5 by omega] using ep j hj
  · intro j hj
    simpa [post20,post19,post18,post17,post16,post15,post14,post13,post12,post11,
      show A+j ≠ 0 by omega,show A+j ≠ 1 by omega,show A+j ≠ 2 by omega,
      show A+j ≠ 3 by omega,show A+j ≠ 4 by omega,show A+j ≠ 5 by omega] using ea j hj

private def moveJump (off : ℕ) : Instruction → Instruction
  | .branch op l r k => .branch op l r (off+k)
  | i => i

private def movePc (off : ℕ) (s : State) : State := ⟨off+s.pc, s.memory⟩

private def linkRAM (prefixCode tailCode : Program) : Program :=
  prefixCode ++ tailCode.map (moveJump prefixCode.length)

private theorem linkRAM_prefix_step {x y : State} {pre : Program} (tail : Program)
    (h : step pre x = some y) : step (linkRAM pre tail) x = some y := by
  have hi : x.pc < pre.length := by
    by_contra! hu
    simp [step,List.getD_eq_getElem?_getD,List.getElem?_eq_none hu] at h
  simpa only [step,linkRAM,List.getD_eq_getElem?_getD,List.getElem?_append_left hi] using h

private theorem linkRAM_prefix_run {x y : State} {pre : Program} (tail : Program) (t : ℕ)
    (h : run pre x t = some y) : run (linkRAM pre tail) x t = some y := by
  induction t generalizing y with
  | zero => exact h
  | succ t ih =>
    obtain ⟨s,he,hs⟩ := Option.bind_eq_some_iff.mp h
    rw [run,ih he]
    exact linkRAM_prefix_step tail hs

private theorem linkRAM_suffix_step (pre tail : Program) (x : State) :
    step (linkRAM pre tail) (movePc pre.length x) = (step tail x).map (movePc pre.length) := by
  have he : (linkRAM pre tail).getD (pre.length+x.pc) .halt =
      moveJump pre.length (tail.getD x.pc .halt) := by
    rw [linkRAM,List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left,List.getElem?_map,List.getD_eq_getElem?_getD]
    cases tail[x.pc]? <;> rfl
  unfold step
  change (match (linkRAM pre tail).getD (pre.length+x.pc) .halt with
    | .halt => none | .arithmetic op l r dst => _ | .branch op l r k => _) = _
  rw [he]
  cases hh : tail.getD x.pc .halt with
  | halt => rfl
  | arithmetic op l r dst =>
    cases hl : IntRAM.read x.memory l <;> cases hr : IntRAM.read x.memory r <;>
      simp [moveJump,movePc,hl,hr]
    rename_i a b
    cases hv : arithmetic op a b <;> cases hd : address x.memory dst <;>
      simp [hv,hd,movePc,Nat.add_assoc]
  | branch op l r k =>
    cases hl : IntRAM.read x.memory l <;> cases hr : IntRAM.read x.memory r <;>
      simp [moveJump,movePc,hl,hr]
    split <;> simp_all [movePc,Nat.add_assoc]

private theorem linkRAM_suffix_run (pre tail : Program) (x : State) (k : ℕ) :
    run (linkRAM pre tail) (movePc pre.length x) k = (run tail x k).map (movePc pre.length) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [run,run,ih]
    cases h : run tail x k with
    | none => rfl
    | some v => exact linkRAM_suffix_step pre tail v

private theorem ramRun_add (code : Program) (s : State) (a b : ℕ) :
    run code s (a+b) = (run code s a).bind (fun v ↦ run code v b) := by
  induction b with
  | zero => simp [run]
  | succ b ih =>
    rw [Nat.add_succ,run,ih]
    cases run code s a <;> rfl

/-- Read p and a from the ordinary signed binary input. The returned fixed-width
workspace is aligned for the next radix-two modular operation. -/
def modularHalfProgram : Program :=
  modularHalfSetup ++ modularHalfColumns.map fun
    | .branch op l r k => .branch op l r (modularHalfSetup.length+k)
    | i => i

/-- Montgomery division by two: from the actual encoded pair (p,a), the machine
returns a bounded, little-endian w-bit representative r with 2r congruent to a modulo p.
The step count includes the final halt, and the entire run has linear cell bounds. -/
theorem modularHalfProgram_run (p a : ℕ) (hp : p % 2 = 1) (ha : a < p) :
    let w := (binaryDigits p).length
    let r := (a + (a%2)*p)/2
    let base := 5*w+36
    r < p ∧ 2*r ≡ a [MOD p] ∧
    ∃ s, run modularHalfProgram ⟨0,inputMemory [(p : ℤ),(a : ℤ)]⟩ (22*w+28) = some s ∧
      modularHalfProgram.getD s.pc .halt = .halt ∧
      (∀ i < w, s.memory (base+i) = (((binaryDigits r).getD i 0 : ℕ) : ℤ)) ∧
      (∀ k ≤ 22*w+28, ∀ v, run modularHalfProgram ⟨0,inputMemory [(p : ℤ),(a : ℤ)]⟩ k = some v →
        ∀ j, (v.memory j).natAbs ≤ 6*w+35) := by
  let w := (binaryDigits p).length
  let P := 3*w+32
  let A := P+w+2
  let D := A+w+1
  let B := D+w
  let r := (a+(a%2)*p)/2
  have hp0 : 0 < p := by omega
  have sem : r < p ∧ 2*r ≡ a [MOD p] := by
    dsimp [r]
    rcases (show a%2 = 0 ∨ a%2 = 1 by omega) with h | h
    · rw [h]; simp only [zero_mul,add_zero]
      rw [show 2*(a/2)=a by omega]
      exact ⟨by omega, Nat.ModEq.refl _⟩
    · rw [h]; simp only [one_mul]
      rw [show 2*((a+p)/2)=a+p by omega]
      exact ⟨by omega, by simp [Nat.ModEq]⟩
  refine ⟨sem.1,sem.2,?_⟩
  let input := inputMemory [(p : ℤ),(a : ℤ)]
  obtain ⟨m,init,h0,h1,h2,h3,h4,h5,hpD,haD⟩ := modularHalfSetup_run p a hp0 ha
  have wfit : p < 2^w := (Nat.digits_length_le_iff (by decide) _).mp
    (by simp [w,binaryDigits,hp0.ne'])
  obtain ⟨res,core,bits,bounds⟩ := modularHalfColumns_run p a w P A D B m
    wfit ha (by dsimp [P]; omega) (by dsimp [A,P]; omega) (by dsimp [D,A,P]; omega)
    (by dsimp [D,A]; omega) (by dsimp [D]; omega) le_rfl init.memory_bound
    h0 h1 h2 h3 h4 h5 hpD haD
  let whole := linkRAM modularHalfSetup modularHalfColumns
  have first : run whole ⟨0,input⟩ (10*w+26) = some ⟨20,m⟩ :=
    linkRAM_prefix_run _ _ init.run_eq
  have splitTime : 22*w+28 = (10*w+26)+(12*w+2) := by omega
  have suffix (k : ℕ) : run whole ⟨20,m⟩ k =
      (run modularHalfColumns ⟨0,m⟩ k).map (movePc modularHalfSetup.length) :=
    linkRAM_suffix_run modularHalfSetup modularHalfColumns ⟨0,m⟩ k
  refine ⟨⟨34,res⟩,?_,by rfl,?_,?_⟩
  · change run whole ⟨0,input⟩ (22*w+28) = _
    rw [splitTime,ramRun_add,first]
    change run whole ⟨20,m⟩ (12*w+2) = _
    rw [suffix,core]
    rfl
  · intro i hi
    change res (5*w+36+i) = _
    rw [show 5*w+36+i = D+1+i by dsimp [D,A,P]; omega,bits i hi,binaryDigits_getD]
  · intro k hk v hv j
    change run whole ⟨0,input⟩ k = some v at hv
    change (v.memory j).natAbs ≤ 6*w+35
    have eqB : B = 6*w+35 := by dsimp [B,D,A,P]; omega
    rw [←eqB]
    by_cases early : k ≤ 10*w+26
    · have hs : ∃ u, run modularHalfSetup ⟨0,input⟩ k = some u := by
        have full := init.run_eq
        change run modularHalfSetup ⟨0,input⟩ (10*w+26) = _ at full
        rw [show 10*w+26 = k+(10*w+26-k) by omega,ramRun_add] at full
        exact (Option.bind_eq_some_iff.mp full).imp (fun _ h ↦ h.1)
      obtain ⟨u,hu⟩ := hs
      have he := linkRAM_prefix_run modularHalfColumns k hu
      rw [hv] at he
      cases Option.some.inj he
      exact init.prefix_bound k early v hu j
    · let i := k-(10*w+26)
      have kt : k=(10*w+26)+i := by dsimp [i]; omega
      rw [kt,ramRun_add,first] at hv
      change run whole ⟨20,m⟩ i = some v at hv
      rw [suffix] at hv
      cases hu : run modularHalfColumns ⟨0,m⟩ i with
      | none => simp [hu] at hv
      | some u =>
        rw [hu] at hv
        cases Option.some.inj hv
        change k ≤ 22*w+28 at hk
        exact bounds i (by omega) u hu j

/-- In the prime-modulus arithmetic of a root trial, the returned digits represent
the unique field element whose double is the input residue. -/
theorem modularHalfProgram_trial_residue {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) (x : ZMod p) :
    let w := bitLength (p : ℤ)
    ∃ (r : ℕ) (s : State), r < p ∧ (2 : ZMod p) * r = x ∧
      run modularHalfProgram ⟨0,inputMemory [(p : ℤ),(x.val : ℤ)]⟩ (22*w+28) = some s ∧
      modularHalfProgram.getD s.pc .halt = .halt ∧
      (∀ j < w, s.memory (5*w+36+j) = (((binaryDigits r).getD j 0 : ℕ) : ℤ)) ∧
      (∀ k ≤ 22*w+28, ∀ v, run modularHalfProgram ⟨0,inputMemory [(p : ℤ),(x.val : ℤ)]⟩ k =
        some v → ∀ j, (v.memory j).natAbs ≤ 6*w+35) := by
  have hp := (Fact.out : p.Prime)
  have hw : (binaryDigits p).length = bitLength (p : ℤ) := by
    simp only [binaryDigits,if_neg hp.ne_zero,Nat.digits_two_eq_bits,List.length_map,
      Nat.size_eq_bits_len,bitLength,Int.natAbs_natCast]
    exact (max_eq_right (Nat.size_pos.mpr hp.pos)).symm
  let r := (x.val+(x.val%2)*p)/2
  obtain ⟨hr,hcong,s,halts,atHalt,digits,bounds⟩ :=
    modularHalfProgram_run p x.val (by omega) (ZMod.val_lt x)
  have hz : (2 : ZMod p)*r = x := by
    have eq := (ZMod.natCast_eq_natCast_iff (2*r) x.val p).mpr hcong
    simpa using eq
  refine ⟨r,s,hr,hz,?_,atHalt,?_,?_⟩
  · simpa only [hw] using halts
  · simpa only [hw] using digits
  · simpa only [hw] using bounds


open scoped ENNReal

/-- Zero-based index of a unit among the nonzero residues of the prime field. -/
def rootUnitIndex {p : ℕ} (g : (ZMod p)ˣ) : ℕ := (g : ZMod p).val - 1

private theorem rootUnitIndex_lt {p : ℕ} [Fact p.Prime] (g : (ZMod p)ˣ) :
    rootUnitIndex g < p - 1 := by
  have h := ZMod.val_lt (g : ZMod p)
  have hpos := ZMod.val_pos.mpr g.ne_zero
  unfold rootUnitIndex
  omega

private theorem rootUnitIndex_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (rootUnitIndex (p := p)) := by
  intro a b eq
  apply Units.ext
  apply ZMod.val_injective p
  have ha := ZMod.val_pos.mpr a.ne_zero
  have hb := ZMod.val_pos.mpr b.ne_zero
  unfold rootUnitIndex at eq
  omega

/-- Starting from the encoded bound p−1, the actual fair-bit RN program chooses a
uniform zero-based unit index. Its expected instruction count is at most 83 times
the bit length of p−1, including rejection and output serialization. -/
theorem rootUnitSampler_computes {p : ℕ} [Fact p.Prime] :
    RandomIntRAM.ExpectedWithin AntStatements.Ch9.RN.program [((p - 1 : ℕ) : ℤ)]
      (fun out => ∃ y : ℕ, y < p - 1 ∧ out = [(y : ℤ)]) (83 * (p - 1).size : ℝ≥0∞) 41 2 ∧
    ∀ g : (ZMod p)ˣ,
      RandomIntRAM.outcomeProbability AntStatements.Ch9.RN.program RandomIntRAM.noOracles
        [((p - 1 : ℕ) : ℤ)] (fun out => out = [((rootUnitIndex g : ℕ) : ℤ)]) =
          ((p - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  have hm : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  have h := AntStatements.Ch9.RN.program_correct_of_finishes (p-1) hm
    (AntStatements.Ch9.RN.finish_accepted _ hm) (AntStatements.Ch9.RN.finish_rejected _ hm)
  exact ⟨h.1, fun g => h.2 _ (rootUnitIndex_lt g)⟩

/-- The program's actual output index belongs to the successful half of the
units with probability exactly one half; this is the sampling stage before modular
exponentiation and Euclidean recovery. -/
theorem rootUnitSampler_hit_probability {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) :
    RandomIntRAM.outcomeProbability AntStatements.Ch9.RN.program RandomIntRAM.noOracles
      [((p - 1 : ℕ) : ℤ)]
      (fun out => ∃ g : (ZMod p)ˣ, (rootTrial p g)^2 = -1 ∧ out = [(rootUnitIndex g : ℤ)]) =
        (2 : ℝ≥0∞)⁻¹ := by
  classical
  let Good := {g : (ZMod p)ˣ // (rootTrial p g)^2 = -1}
  letI : Fintype Good := Fintype.ofFinite Good
  let index : Good → ℕ := fun g => rootUnitIndex g.val
  have inj : Function.Injective index := fun a b h => Subtype.ext (rootUnitIndex_injective p h)
  let A := Finset.univ.image index
  have acard : A.card = (p-1)/2 := by
    rw [show A = Finset.univ.image index from rfl, Finset.card_image_of_injective _ inj,
      Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact rootTrial_success_card hp4
  have spec : (fun out : List ℤ => ∃ g : (ZMod p)ˣ, (rootTrial p g)^2 = -1 ∧ out = [(rootUnitIndex g : ℤ)]) =
      (fun out => ∃ i ∈ A, out = [(i : ℤ)]) := by
    funext out
    apply propext
    constructor
    · rintro ⟨g, hg, ho⟩
      exact ⟨_, Finset.mem_image.mpr ⟨(⟨g,hg⟩ : Good),Finset.mem_univ _,rfl⟩, ho⟩
    · rintro ⟨i,hi,ho⟩
      obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hi
      exact ⟨g.val,g.property,ho⟩
  rw [spec, RandomIntRAM.outcomeProbability_nat_finset]
  have hit (i : ℕ) (hi : i ∈ A) :
      RandomIntRAM.outcomeProbability AntStatements.Ch9.RN.program RandomIntRAM.noOracles
        [((p-1:ℕ):ℤ)] (fun out => out = [(i:ℤ)]) = ((p-1:ℕ):ℝ≥0∞)⁻¹ := by
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hi
    exact rootUnitSampler_computes.2 g.val
  rw [Finset.sum_congr rfl hit, Finset.sum_const, nsmul_eq_mul, acard]
  let k := (p-1)/2
  have hp := (Fact.out : p.Prime).two_le
  have hpos : 0 < k := by dsimp [k]; omega
  have hsplit : p-1 = k*2 := by dsimp [k]; omega
  change (k:ℝ≥0∞) * ((p-1 : ℕ):ℝ≥0∞)⁻¹ = _
  rw [hsplit,Nat.cast_mul,Nat.cast_ofNat,ENNReal.mul_inv (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)) (Or.inl (ENNReal.natCast_ne_top _)),
    ENNReal.mul_inv_cancel_left (by exact_mod_cast hpos.ne') (ENNReal.natCast_ne_top _)]

private theorem euclidTraceHead (a b : ℕ) : ∃ L, Euclid.trace a b = ⟨a, 1, 0⟩ :: L := by
  by_cases h : b = 0
  · subst b
    simp [Euclid.trace]
  · rw [Euclid.trace, dif_neg h]
    exact ⟨_, rfl⟩

private theorem euclidTraceFirstTwo (a b : ℕ)
    : ∃ L, Euclid.trace a b = ⟨a, 1, 0⟩ :: ⟨b, 0, 1⟩ :: L := by
  by_cases h : b = 0
  · subst b
    simp [Euclid.trace]
  · obtain ⟨L,hL⟩ := euclidTraceHead b (a % b)
    rw [Euclid.trace, dif_neg h, hL, List.map_cons]
    simp

private theorem effectiveThue_row_bound (k : ℕ) (hk : 0 < k) (b a : ℕ)
    (hba : b ≤ a) (hka : k ≤ a) (x y : ℤ) (hx : 0 ≤ x) (hy : 0 < y) :
    let j := effectiveThueIndex a b k
    let row := Euclid.row a b j
    let c := -row.s * x + row.t * y
    j < (Euclid.trace a b).length ∧ row.r < k ∧ 0 < |c| ∧
      (k : ℤ) * |c| ≤ (a : ℤ) * y + (b : ℤ) * x := by
  induction b using Nat.strong_induction_on generalizing a x y with
  | h b ih =>
    have ha : ¬ a < k := Nat.not_lt_of_ge hka
    by_cases hb : b < k
    · obtain ⟨L,hL⟩ := euclidTraceFirstTwo a b
      have hj : effectiveThueIndex a b k = 1 := by
        simp [effectiveThueIndex, hL, List.findIdx_cons, ha, hb]
      have hrow : Euclid.row a b 1 = ⟨b, 0, 1⟩ := by simp [Euclid.row, hL, List.getD]
      simp only [hj, hrow, hL, List.length_cons, neg_zero, zero_mul, one_mul, zero_add,
        abs_of_pos hy]
      refine ⟨by omega, hb, hy, ?_⟩
      have hkz : (k : ℤ) ≤ a := by exact_mod_cast hka
      nlinarith [mul_nonneg (show (0:ℤ) ≤ b by positivity) hx,
        mul_nonneg (sub_nonneg.mpr hkz) hy.le]
    · have hbpos : 0 < b := by omega
      let q : ℤ := (a / b : ℕ)
      let f : Euclid.Row → Euclid.Row := fun z ↦ ⟨z.r, z.t, z.s - q * z.t⟩
      have htrace : Euclid.trace a b = ⟨a, 1, 0⟩ :: (Euclid.trace b (a % b)).map f := by
        rw [Euclid.trace, dif_neg (Nat.ne_of_gt hbpos)]
      let i := effectiveThueIndex b (a % b) k
      let u := Euclid.row b (a % b) i
      have hij : effectiveThueIndex a b k = i + 1 := by
        simp [effectiveThueIndex, i, htrace, List.findIdx_cons, ha, List.findIdx_map, f,
          Function.comp_def]
      have hrow : Euclid.row a b (i+1) = f u := by
        unfold Euclid.row
        rw [htrace, List.getD_cons_succ]
        rw [show (⟨0, 0, 0⟩ : Euclid.Row) = f ⟨0, 0, 0⟩ by simp [f],
          List.getD_eq_getElem?_getD, List.getElem?_map, Option.getD_map]
        rfl
      have hmod := Nat.mod_lt a hbpos
      have hq : 0 < q := by dsimp [q]; exact_mod_cast Nat.div_pos hba hbpos
      obtain ⟨hi, hr, hc, hbound⟩ :=
        ih (a % b) hmod b hmod.le (by omega) y (x + q*y) hy.le
          (by nlinarith [mul_pos hq hy])
      change 0 < |(-u.s * y + u.t * (x + q*y))| at hc
      change (k : ℤ) * |(-u.s * y + u.t * (x + q*y))| ≤
          (b : ℤ) * (x + q*y) + (a % b : ℕ) * y at hbound
      have hcoeff : -(f u).s * x + (f u).t * y = -(-u.s * y + u.t * (x + q*y)) := by
        dsimp [f]
        ring
      have hdiv : ((a % b : ℕ) : ℤ) + (b : ℤ)*q = a := by
        dsimp [q]
        exact_mod_cast Nat.mod_add_div a b
      have heq : (b : ℤ) * (x + q*y) + (a % b : ℕ) * y = (a : ℤ)*y + (b : ℤ)*x := by
        rw [← hdiv]
        ring
      rw [heq] at hbound
      dsimp only
      rw [hij, hrow, hcoeff, abs_neg]
      refine ⟨?_, hr, hc, hbound⟩
      rw [htrace, List.length_cons, List.length_map]
      exact Nat.succ_lt_succ hi

/-- The effective Thue read-off exists within the actual Euclidean trace and
is the first row whose remainder is strictly below the chosen threshold. -/
theorem effectiveThue_trace_index (n b rstar : ℕ) (hb : b < n)
    (hr : 0 < rstar) (hrn : rstar ≤ n) :
    let j := effectiveThueIndex n b rstar
    1 ≤ j ∧ j ≤ Euclid.divisions n b + 1 ∧ Euclid.r n b j < rstar ∧
      ∀ i < j, rstar ≤ Euclid.r n b i := by
  let j := effectiveThueIndex n b rstar
  obtain ⟨hlen, hrem, _, _⟩ :=
    effectiveThue_row_bound rstar hr b n hb.le hrn 0 1 (by norm_num) (by norm_num)
  change j < (Euclid.trace n b).length at hlen
  change Euclid.r n b j < rstar at hrem
  obtain ⟨rows, hrows⟩ := euclidTraceFirstTwo n b
  have hl : 2 ≤ (Euclid.trace n b).length := by simp [hrows]
  have hj : 1 ≤ j := by
    unfold j effectiveThueIndex
    rw [hrows, List.findIdx_cons]
    simp [Nat.not_lt_of_ge hrn]
  refine ⟨hj, by unfold Euclid.divisions; omega, hrem, ?_⟩
  intro i hi
  have hi' : i < (Euclid.trace n b).length := hi.trans hlen
  have hiNot := List.not_of_lt_findIdx
    (p := fun row : Euclid.Row ↦ decide (row.r < rstar)) hi
  have hget : Euclid.row n b i = (Euclid.trace n b)[i] := by
    unfold Euclid.row
    exact List.getD_eq_getElem _ _ hi'
  unfold Euclid.r
  rw [hget]
  have hnot : ¬ (Euclid.trace n b)[i].r < rstar := of_decide_eq_false hiNot
  omega

/-- Effective Thue's lemma (book Theorem 4.7). The first below-threshold row
of the actual EEA trace yields the required congruence and both strict bounds. -/
theorem effectiveThue_trace_spec (n b rstar tstar : ℕ) (hb : b < n)
    (hr : 0 < rstar) (hrn : rstar ≤ n) (hprod : n < rstar * tstar) :
    let j := effectiveThueIndex n b rstar
    j ≤ Euclid.divisions n b + 1 ∧
      Int.ModEq n (Euclid.r n b j) ((b : ℤ) * Euclid.t n b j) ∧
      Euclid.r n b j < rstar ∧ 0 < |Euclid.t n b j| ∧ |Euclid.t n b j| < tstar := by
  let j := effectiveThueIndex n b rstar
  obtain ⟨_, hj, hrem, _⟩ := effectiveThue_trace_index n b rstar hb hr hrn
  obtain ⟨_, _, ht, hbound⟩ :=
    effectiveThue_row_bound rstar hr b n hb.le hrn 0 1 (by norm_num) (by norm_num)
  change 0 < |-(Euclid.row n b j).s * 0 + (Euclid.row n b j).t * 1| at ht
  change (rstar : ℤ) * |-(Euclid.row n b j).s * 0 + (Euclid.row n b j).t * 1| ≤
      (n : ℤ) * 1 + (b : ℤ) * 0 at hbound
  simp only [mul_zero, zero_add, mul_one, add_zero] at ht hbound
  change (rstar : ℤ) * |Euclid.t n b j| ≤ n at hbound
  have htol : |Euclid.t n b j| < (tstar : ℤ) := by
    have hmul : (n : ℤ) < (rstar : ℤ) * (tstar : ℤ) := by exact_mod_cast hprod
    have hpos : (0 : ℤ) < rstar := by exact_mod_cast hr
    exact lt_of_mul_lt_mul_left (hbound.trans_lt hmul) hpos.le
  refine ⟨hj, ?_, hrem, ht, htol⟩
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-Euclid.s n b j, ?_⟩
  have hz := Euclid.trace_bezout n b hb.le j hj
  linear_combination hz

namespace BinaryMod

/-- Results count the elementary unary and binary Boolean gates evaluated by the
computation. Lists hold little-endian bits. Pairing, wiring and list traversal are
outside this gate count. -/
structure Counted (α : Type) where
  result : α
  gates : ℕ
  deriving Repr

instance : Monad Counted where
  pure x := ⟨x, 0⟩
  bind x f :=
    let y := f x.result
    ⟨y.result, x.gates + y.gates⟩

def xorGate (x y : Bool) : Counted Bool := ⟨x ^^ y, 1⟩
def andGate (x y : Bool) : Counted Bool := ⟨x && y, 1⟩
def orGate (x y : Bool) : Counted Bool := ⟨x || y, 1⟩
def notGate (x : Bool) : Counted Bool := ⟨!x, 1⟩

/-- Natural number represented by a little-endian word, allowing high zero padding. -/
def value : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * value bs

def adder (a b c : Bool) : Counted (Bool × Bool) := do
  let ab ← xorGate a b
  let digit ← xorGate ab c
  let g ← andGate a b
  let p ← andGate ab c
  let carry ← orGate g p
  return (digit, carry)

private theorem adder_spec (a b c : Bool) :
    let x := adder a b c
    x.result.1.toNat + 2 * x.result.2.toNat = a.toNat + b.toNat + c.toNat ∧
    x.gates = 5 := by
  cases a <;> cases b <;> cases c <;> decide

def chooseBit (b x y : Bool) : Counted Bool := do
  let diff ← xorGate x y
  let mask ← andGate b diff
  xorGate y mask

private theorem chooseBit_spec (b x y : Bool) :
    (chooseBit b x y).result = (if b then x else y) ∧ (chooseBit b x y).gates = 3 := by
  cases b <;> cases x <;> cases y <;> decide

def addBits (c : Bool) : List Bool → List Bool → Counted (List Bool × Bool)
  | a :: as, b :: bs => do
    let (digit, carry) ← adder a b c
    let (ds, last) ← addBits carry as bs
    return (digit :: ds, last)
  | _, _ => pure ([], c)

private theorem addBits_spec (a b : List Bool) (hlen : a.length = b.length) (c : Bool) :
    let x := addBits c a b
    x.result.1.length = a.length ∧
    value x.result.1 + 2 ^ a.length * x.result.2.toNat = value a + value b + c.toNat ∧
    x.gates = 5 * a.length := by
  induction a generalizing b c with
  | nil =>
    cases b with
    | nil => simp [addBits,value,Pure.pure]
    | cons => simp at hlen
  | cons a as ih =>
    cases b with
    | nil => simp at hlen
    | cons b bs =>
      have hl : as.length = bs.length := by simpa using hlen
      obtain ⟨hc, hcg⟩ := adder_spec a b c
      let q := adder a b c
      let t := addBits q.result.2 as bs
      obtain ⟨hr,hs,hg⟩ := ih bs hl q.result.2
      change (q.result.1 :: t.result.1).length = _ ∧
        value (q.result.1 :: t.result.1) + 2 ^ (a :: as).length * t.result.2.toNat = _ ∧
        q.gates + (t.gates + 0) = _
      change q.result.1.toNat + 2 * q.result.2.toNat = _ at hc
      change q.gates = 5 at hcg
      change t.result.1.length = _ at hr
      change value t.result.1 + 2 ^ as.length * t.result.2.toNat = _ at hs
      change t.gates = _ at hg
      refine ⟨by simp [hr], ?_, by simp [hcg,hg]; omega⟩
      simp only [value,List.length_cons,pow_succ]
      linarith [hs,hc]

def notBits : List Bool → Counted (List Bool)
  | [] => pure []
  | b :: bs => do
    let v ← notGate b
    let vs ← notBits bs
    return v :: vs

private theorem notBits_spec (x : List Bool) :
    (notBits x).result.length = x.length ∧
    value x + value (notBits x).result + 1 = 2 ^ x.length ∧
    (notBits x).gates = x.length := by
  induction x with
  | nil => decide
  | cons b bs ih =>
    obtain ⟨hl,hv,hg⟩ := ih
    change ((!b) :: (notBits bs).result).length = _ ∧
      value (b :: bs) + value ((!b) :: (notBits bs).result) + 1 = _ ∧ 1 + ((notBits bs).gates+0) = _
    refine ⟨by simp [hl],?_,by simp [hg]; omega⟩
    cases b <;> simp [value,pow_succ] <;> omega

def chooseWord (b : Bool) : List Bool → List Bool → Counted (List Bool)
  | x :: xs, y :: ys => do
    let a ← chooseBit b x y
    let as ← chooseWord b xs ys
    return a :: as
  | _,_ => pure []

private theorem chooseWord_spec (b : Bool) (x y : List Bool) (hl : x.length = y.length) :
    (chooseWord b x y).result = (if b then x else y) ∧
      (chooseWord b x y).gates = 3 * x.length := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [chooseWord, Pure.pure]
  | cons x xs ih =>
    cases y with
    | nil => simp at hl
    | cons y ys =>
      obtain ⟨hres,hg⟩ := ih ys (by simpa using hl)
      obtain ⟨hd,hb⟩ := chooseBit_spec b x y
      change (chooseBit b x y).result :: (chooseWord b xs ys).result = _ ∧
        (chooseBit b x y).gates + ((chooseWord b xs ys).gates+0) = _
      rw [hres,hd,hg,hb]
      cases b <;> simp <;> omega

private theorem value_lt (x : List Bool) : value x < 2^x.length := by
  induction x with
  | nil => decide
  | cons b bs ih => cases b <;> simp [value,pow_succ] <;> omega

/-- Add two reduced residues. The full adder returns a carry. Adding the
bitwise complement of the modulus and a carry-in of one gives the tentative
difference and its no-borrow flag. A bitwise selection performs the reduction. -/
def addMod (p a b : List Bool) : Counted (List Bool) := do
  let (s, carry) ← addBits false a b
  let np ← notBits p
  let (d, noBorrow) ← addBits true s np
  let takeDiff ← orGate carry noBorrow
  chooseWord takeDiff d s

/-- A residue paired with the exact gate count for the given input width. -/
private def Residue (width modulus argument cost : ℕ) (x : Counted (List Bool)) : Prop :=
  x.result.length = width ∧ value x.result < modulus ∧
    value x.result ≡ argument [MOD modulus] ∧ x.gates = cost

private theorem addMod_invariant (p a b : List Bool)
    (ha : a.length = p.length) (hb : b.length = p.length)
    (ar : value a < value p) (br : value b < value p) :
    Residue p.length (value p) (value a + value b) (14*p.length+1) (addMod p a b) := by
  let s := addBits false a b
  let np := notBits p
  let d := addBits true s.result.1 np.result
  let c := (s.result.2 || d.result.2)
  let out := chooseWord c d.result.1 s.result.1
  obtain ⟨sl,sv,sg⟩ := addBits_spec a b (ha.trans hb.symm) false
  obtain ⟨nl,nv,ng⟩ := notBits_spec p
  change s.result.1.length = a.length at sl
  change np.result.length = p.length at nl
  have slp := sl.trans ha
  obtain ⟨dl,dv,dg⟩ := addBits_spec s.result.1 np.result (slp.trans nl.symm) true
  change d.result.1.length = s.result.1.length at dl
  obtain ⟨ol,og⟩ := chooseWord_spec c d.result.1 s.result.1 dl
  change out.result = _ at ol
  change out.gates = _ at og
  change value s.result.1 + 2^a.length * s.result.2.toNat =
    value a + value b + 0 at sv
  change value d.result.1 + 2^s.result.1.length * d.result.2.toNat =
    value s.result.1 + value np.result + 1 at dv
  change value p + value np.result + 1 = 2^p.length at nv
  change s.gates = 5*a.length at sg
  change d.gates = 5*s.result.1.length at dg
  change np.gates = p.length at ng
  have dlp := dl.trans slp
  have ls := value_lt s.result.1
  have ld := value_lt d.result.1
  rw [ha] at sv
  rw [slp] at dv ls
  rw [dlp] at ld
  change out.result.length = _ ∧ value out.result < value p ∧
    value out.result ≡ value a + value b [MOD value p] ∧
    s.gates + (np.gates + (d.gates + (1 + out.gates))) = _
  rw [ol,og,sg,dg,ng,dlp,slp,ha]
  have subtract (x M y : ℕ) (h : x+M=y) : x ≡ y [MOD M] := by rw [←h]; simp [Nat.ModEq]
  cases sq : s.result.2 <;> cases dq : d.result.2 <;>
    simp only [c, sq, dq, Bool.toNat_false, Bool.toNat_true, mul_zero, mul_one,
      add_zero, Bool.or_self, Bool.or_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      at sv dv ⊢ <;>
    first
    | exact ⟨slp,by omega,congrArg (fun n ↦ n % value p)
        (show value s.result.1 = value a + value b by omega),by omega⟩
    | exact ⟨dlp,by omega,subtract _ _ _ (by omega),by omega⟩

/-- Schoolbook binary multiplication, reducing at every step. Compute the prefix
from the higher multiplier bits, double it, and conditionally add the multiplicand.
Both candidate paths are evaluated. -/
def mulMod (p a : List Bool) : List Bool → Counted (List Bool)
  | [] => pure (List.replicate p.length false)
  | b :: bs => do
    let t ← mulMod p a bs
    let d ← addMod p t t
    let s ← addMod p d a
    chooseWord b s d

private theorem zeroWord_value (n : ℕ) : value (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,value,ih]

private theorem mulMod_invariant (p a bs : List Bool) (ha : a.length = p.length)
    (har : value a < value p) :
    Residue p.length (value p) (value a * value bs) ((31*p.length+2)*bs.length)
      (mulMod p a bs) := by
  induction bs with
  | nil =>
    change (List.replicate p.length false).length = _ ∧ value (List.replicate p.length false) < _ ∧
      value (List.replicate p.length false) ≡ value a * value [] [MOD value p] ∧ 0 = _
    simp [zeroWord_value,value,Nat.ModEq]
    omega
  | cons b bs ih =>
    let t := mulMod p a bs
    let d := addMod p t.result t.result
    let s := addMod p d.result a
    let out := chooseWord b s.result d.result
    obtain ⟨tl,tr,tc,tg⟩ := ih
    change t.result.length = _ at tl
    change value t.result < _ at tr
    change value t.result ≡ _ [MOD value p] at tc
    change t.gates = _ at tg
    obtain ⟨dl,dr,dc,dg⟩ := addMod_invariant p t.result t.result tl tl tr tr
    change d.result.length = _ at dl
    change value d.result < _ at dr
    change value d.result ≡ _ [MOD value p] at dc
    change d.gates = _ at dg
    obtain ⟨sl,sr,sc,sg⟩ := addMod_invariant p d.result a dl ha dr har
    change s.result.length = _ at sl
    change value s.result < _ at sr
    change value s.result ≡ _ [MOD value p] at sc
    change s.gates = _ at sg
    obtain ⟨res,work⟩ := chooseWord_spec b s.result d.result (sl.trans dl.symm)
    change out.result = _ at res
    change out.gates = _ at work
    change out.result.length = _ ∧ value out.result < _ ∧ value out.result ≡ _ [MOD value p] ∧
      t.gates+(d.gates+(s.gates+out.gates))=_
    have dd := dc.trans (tc.add tc)
    have ss := sc.trans (dd.add (Nat.ModEq.refl (value a)))
    have costs : t.gates+(d.gates+(s.gates+out.gates))=(31*p.length+2)*(b::bs).length := by
      rw [tg,dg,sg,work,sl,List.length_cons]; ring
    rw [res]
    cases b with
    | false =>
      refine ⟨dl, dr, ?_, costs⟩
      convert dd using 1 <;> simp [value]
      all_goals ring
    | true =>
      refine ⟨sl,sr,?_,costs⟩
      convert ss using 1 <;> simp [value]
      all_goals ring

/-- The unit residue in a fixed-width word. -/
def oneWord : ℕ → List Bool
  | 0 => []
  | n+1 => true :: List.replicate n false

/-- Binary modular powering. Each exponent bit executes a modular square and a
modular product, then uses Boolean gates to select the correct result. -/
def powMod (p a : List Bool) : List Bool → Counted (List Bool)
  | [] => pure (oneWord p.length)
  | b :: bs => do
    let t ← powMod p a bs
    let s ← mulMod p t t
    let v ← mulMod p s a
    chooseWord b v s

private theorem powMod_invariant (p a bs : List Bool) (ha : a.length = p.length)
    (hp : 1 < value p) (har : value a < value p) :
    Residue p.length (value p) (value a ^ value bs)
      ((62*p.length*p.length+7*p.length)*bs.length) (powMod p a bs) := by
  induction bs with
  | nil =>
    have hw : 0 < p.length := by
      cases p with
      | nil => simp [value] at hp
      | cons => simp
    have ulen : (oneWord p.length).length = p.length := by cases p.length <;> simp [oneWord]
    have uval : value (oneWord p.length) = 1 := by
      generalize p.length = w at hw ⊢
      cases w with
      | zero => omega
      | succ w => simp [oneWord,value,zeroWord_value]
    change (oneWord p.length).length = _ ∧ value (oneWord p.length) < _ ∧
      value (oneWord p.length) ≡ value a ^ value [] [MOD value p] ∧ 0 = _
    simp [ulen,uval,value,hp,Nat.ModEq]
  | cons b bs ih =>
    let t := powMod p a bs
    let s := mulMod p t.result t.result
    let v := mulMod p s.result a
    let out := chooseWord b v.result s.result
    obtain ⟨tl,tr,tc,tg⟩ := ih
    change t.result.length = _ at tl
    change value t.result < _ at tr
    change value t.result ≡ _ [MOD value p] at tc
    change t.gates = _ at tg
    obtain ⟨sl,sr,sc,sg⟩ := mulMod_invariant p t.result t.result tl tr
    change s.result.length = _ at sl
    change value s.result < _ at sr
    change value s.result ≡ _ [MOD value p] at sc
    change s.gates = _ at sg
    obtain ⟨vl,vr,vc,vg⟩ := mulMod_invariant p s.result a sl sr
    change v.result.length = _ at vl
    change value v.result < _ at vr
    change value v.result ≡ _ [MOD value p] at vc
    change v.gates = _ at vg
    obtain ⟨res,work⟩ := chooseWord_spec b v.result s.result (vl.trans sl.symm)
    change out.result = _ at res
    change out.gates = _ at work
    have ss := sc.trans (tc.mul tc)
    have vv := vc.trans (ss.mul (Nat.ModEq.refl (value a)))
    change out.result.length = _ ∧ value out.result < _ ∧ value out.result ≡ _ [MOD value p] ∧
      t.gates+(s.gates+(v.gates+out.gates))=_
    have costs : t.gates+(s.gates+(v.gates+out.gates)) =
        (62*p.length*p.length+7*p.length)*(b::bs).length := by
      rw [tg,sg,vg,work,vl,ha,tl,List.length_cons]; ring
    rw [res]
    cases b with
    | false =>
      refine ⟨sl,sr,?_,costs⟩
      convert ss using 1 <;> simp [value,two_mul,pow_add]
    | true =>
      refine ⟨vl,vr,?_,costs⟩
      convert vv using 1 <;> simp [value,two_mul,pow_add]
      all_goals ring

/-- Exact result and elementary gate count of modular addition on reduced residues. -/
theorem addMod_spec (p a b : List Bool) (ha : a.length = p.length) (hb : b.length = p.length)
    (ar : value a < value p) (br : value b < value p) :
    (addMod p a b).result.length = p.length ∧
    value (addMod p a b).result = (value a + value b) % value p ∧
    (addMod p a b).gates = 14*p.length+1 := by
  obtain ⟨len,lt,eq,cost⟩ := addMod_invariant p a b ha hb ar br
  exact ⟨len,(Nat.mod_eq_of_lt lt).symm.trans eq,cost⟩

/-- Exact result and elementary gate count of modular multiplication for any multiplier
word. Only the multiplicand needs to be a reduced residue. -/
theorem mulMod_spec (p a b : List Bool) (ha : a.length = p.length) (ar : value a < value p) :
    (mulMod p a b).result.length = p.length ∧
    value (mulMod p a b).result = (value a * value b) % value p ∧
    (mulMod p a b).gates = (31*p.length+2)*b.length := by
  obtain ⟨len,lt,eq,cost⟩ := mulMod_invariant p a b ha ar
  exact ⟨len,(Nat.mod_eq_of_lt lt).symm.trans eq,cost⟩

/-- Exact result and elementary gate count of the complete modular exponentiation.
Leading zeroes are allowed in every word; the empty exponent is zero. -/
theorem powMod_spec (p a e : List Bool) (ha : a.length = p.length) (hp : 1 < value p)
    (ar : value a < value p) :
    (powMod p a e).result.length = p.length ∧
    value (powMod p a e).result = value a ^ value e % value p ∧
    (powMod p a e).gates = (62*p.length*p.length+7*p.length)*e.length := by
  obtain ⟨len,lt,eq,cost⟩ := powMod_invariant p a e ha hp ar
  exact ⟨len,(Nat.mod_eq_of_lt lt).symm.trans eq,cost⟩

/-- Modular squaring uses the same schoolbook binary multiplier. -/
def squareMod (p a : List Bool) : Counted (List Bool) := mulMod p a a

theorem squareMod_spec (p a : List Bool) (ha : a.length = p.length) (ar : value a < value p) :
    (squareMod p a).result.length = p.length ∧
    value (squareMod p a).result = value a ^ 2 % value p ∧
    (squareMod p a).gates = (31*p.length+2)*p.length := by
  simpa only [squareMod, pow_two, ha] using mulMod_spec p a a ha ar

/-- Read exactly n little-endian bits from actual RAM cells. -/
def loadWord (m : Memory) (base : ℕ) : ℕ → List Bool
  | 0 => []
  | w+1 => decide (m base = 1) :: loadWord m (base+1) w

private theorem loadWord_length (m : Memory) (base w : ℕ) :
    (loadWord m base w).length = w := by
  induction w generalizing base with
  | zero => rfl
  | succ w ih => simp [loadWord,ih]

private theorem loadWord_value (m : Memory) (base w n : ℕ) (fit : n < 2 ^ w)
    (cells : ∀ i < w, m (base + i) = ((n / 2 ^ i % 2 : ℕ) : ℤ)) :
    value (loadWord m base w) = n := by
  induction w generalizing base n with
  | zero => simp at fit; simp [loadWord,value,fit]
  | succ w ih =>
    have bit := cells 0 (by omega)
    simp only [Nat.add_zero,pow_zero,Nat.div_one] at bit
    have tail : value (loadWord m (base+1) w) = n/2 := by
      apply ih
      · rw [pow_succ] at fit
        omega
      · intro i hi
        rw [show base+1+i = base+(i+1) by omega, cells (i+1) (by omega),
          Nat.div_div_eq_div_mul,pow_succ, Nat.mul_comm (2:ℕ) (2^i)]
    change (decide (m base = 1)).toNat + 2 * value (loadWord m (base+1) w) = n
    rw [bit,tail]
    rcases (show n%2=0 ∨ n%2=1 by omega) with h|h <;> simp [h] <;> omega

private theorem value_drop (l : List Bool) (k : ℕ) : value (l.drop k) = value l / 2^k := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    cases l with
    | nil => simp [value]
    | cons b bs =>
      rw [List.drop_succ_cons,ih,show 2 ^ (k+1) = 2*2^k by ring,←Nat.div_div_eq_div_mul]
      congr 1
      cases b <;> simp [value]
      all_goals omega

private theorem inputDigit (n i : ℕ) : (binaryDigits n).getD i 0 = n / 2^i % 2 := by
  by_cases hn : n = 0
  · subst n; cases i <;> simp [binaryDigits,List.getD]
  · simpa [binaryDigits,hn] using Nat.getD_digits n i (by decide : 2≤2)

/-- Read the modulus and the zero-padded residue from the project's genuine serialized
two-integer input [p,a]. Both returned words have exactly the modulus width. -/
private theorem source_load (p a : ℕ) (hp : 0 < p) (ha : a < p) :
    let m := inputMemory [(p : ℤ),(a : ℤ)]
    let w := (binaryDigits p).length
    m 2 = (w : ℤ) ∧ value (loadWord m 3 w) = p ∧ value (loadWord m (w+5) w) = a := by
  let m := inputMemory [(p : ℤ),(a : ℤ)]
  let w := (binaryDigits p).length
  have fit : p < 2^w := (Nat.digits_length_le_iff (by decide) _).mp
    (by simp [w,binaryDigits,hp.ne'])
  have encoded : serialize [(p : ℤ),(a : ℤ)] =
      [2,0,(w : ℤ)] ++ ((binaryDigits p).map Int.ofNat ++
        ([0,((binaryDigits a).length : ℤ)] ++ (binaryDigits a).map Int.ofNat)) := by
    simp [serialize,serializeInteger,w]
  refine ⟨by simp [inputMemory,encoded,w], ?_, ?_⟩
  · apply loadWord_value _ _ _ _ fit
    intro i hi
    rw [←inputDigit]
    change (serialize [(p : ℤ),(a : ℤ)]).getD (3+i) 0 = _
    rw [encoded,Nat.add_comm 3 i]
    change (((binaryDigits p).map Int.ofNat) ++ _).getD i 0 = _
    simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left (by simpa [w] using hi :
      i < ((binaryDigits p).map Int.ofNat).length),List.getElem?_map]
    cases (binaryDigits p)[i]? <;> rfl
  · apply loadWord_value _ _ _ _ (ha.trans fit)
    intro i _
    rw [←inputDigit]
    change (serialize [(p : ℤ),(a : ℤ)]).getD (w+5+i) 0 = _
    rw [encoded,show w+5+i = (w+2+i)+3 by omega]
    change (((binaryDigits p).map Int.ofNat) ++ _).getD (w+2+i) 0 = _
    simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right
      (show ((binaryDigits p).map Int.ofNat).length ≤ w+2+i by simp [w]; omega),List.length_map]
    rw [show w+2+i-(binaryDigits p).length = i+2 by dsimp [w]; omega]
    change (((binaryDigits a).map Int.ofNat)[i]?).getD 0 = _
    simp only [List.getElem?_map]
    cases (binaryDigits a)[i]? <;> rfl

/-- The source trial exponentiates the sampled unit by (p-1)/4. For p congruent to one
modulo four, the exponent is obtained by ignoring the lowest two modulus bits. -/
def rootTrialPower (m : Memory) : Counted (List Bool) :=
  let w := (m 2).toNat
  let p := loadWord m 3 w
  let a := loadWord m (w+5) w
  powMod p a (p.drop 2)

theorem rootTrialPower_spec (p a : ℕ) (hp : 1 < p) (hp4 : p % 4 = 1) (ha : a < p) :
    let w := (binaryDigits p).length
    let y := rootTrialPower (inputMemory [(p : ℤ),(a : ℤ)])
    y.result.length = w ∧ value y.result = a ^ ((p-1)/4) % p ∧
      y.gates = (62*w*w+7*w)*(w-2) := by
  let m := inputMemory [(p : ℤ),(a : ℤ)]
  let w := (binaryDigits p).length
  obtain ⟨h0, hP, hA⟩ := source_load p a (by omega) ha
  change m 2 = (w : ℤ) at h0
  change value (loadWord m 3 w) = p at hP
  change value (loadWord m (w+5) w) = a at hA
  let P := loadWord m 3 w
  let A := loadWord m (w+5) w
  have pLen : P.length = w := loadWord_length ..
  have aLen : A.length = w := loadWord_length ..
  have hr := powMod_spec P A (P.drop 2) (aLen.trans pLen.symm)
    (by change 1 < value (loadWord m 3 w); omega)
    (by change value (loadWord m (w+5) w) < value (loadWord m 3 w); omega)
  have ep : value (P.drop 2) = (p-1)/4 := by rw [value_drop,show value P=p from hP]; omega
  have runEq : rootTrialPower m = powMod P A (P.drop 2) := by simp [rootTrialPower,h0,P,A]
  change (rootTrialPower m).result.length = w ∧ _ ∧ _
  rw [runEq]
  simpa only [pLen,show value A = a from hA,show value P = p from hP,
    ep,List.length_drop] using hr

/-- Pointwise equivalence, followed by a conjunction of all digit tests. -/
def equalWord : List Bool → List Bool → Counted Bool
  | x :: xs, y :: ys => do
    let diff ← xorGate x y
    let same ← notGate diff
    let rest ← equalWord xs ys
    andGate same rest
  | [], [] => pure true
  | _, _ => pure false

private theorem equalWord_spec (x y : List Bool) (h : x.length = y.length) :
    (equalWord x y).result = decide (x = y) ∧ (equalWord x y).gates = 3*x.length := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [equalWord,Pure.pure]
  | cons a xs ih =>
    cases y with
    | nil => simp at h
    | cons b ys =>
      obtain ⟨e,c⟩ := ih ys (by simpa using h)
      change (!(a ^^ b) && (equalWord xs ys).result) = _ ∧
        1 + (1 + ((equalWord xs ys).gates + 1)) = _
      rw [e,c]
      cases a <;> cases b <;> simp <;> omega

private theorem value_injective (x y : List Bool) (h : x.length = y.length) :
    value x = value y ↔ x = y := by
  refine ⟨?_,fun e => congrArg value e⟩
  induction x generalizing y with
  | nil => cases y <;> simp_all
  | cons a xs ih =>
    cases y with
    | nil => simp at h
    | cons b ys =>
      intro e
      have hl : xs.length = ys.length := by simpa using h
      cases a <;> cases b <;> simp [value] at e <;>
        first | exact congrArg _ (ih ys hl (by omega)) | exfalso; omega

/-- Replace the least significant bit of an odd modulus by zero to form its predecessor. -/
def clearLow : List Bool → List Bool
  | [] => []
  | _ :: bs => false :: bs

private theorem clearLow_length (p : List Bool) : (clearLow p).length = p.length := by
  cases p <;> rfl

private theorem clearLow_value (p : List Bool) (h : value p % 4 = 1) :
    value (clearLow p) = value p - 1 := by
  cases p with
  | nil => simp [value] at h
  | cons b bs =>
    cases b <;> simp [value,clearLow] at h ⊢
    all_goals omega

/-- Run the deterministic part of one sampled-unit trial, including its final square
and its digitwise comparison against the predecessor of the input modulus. -/
def rootTrial (m : Memory) : Counted (List Bool × Bool) := do
  let w := (m 2).toNat
  let p := loadWord m 3 w
  let beta ← rootTrialPower m
  let r ← squareMod p beta
  let accept ← equalWord r (clearLow p)
  return (beta, accept)

theorem rootTrial_spec (p a : ℕ) (hp : 1 < p) (hp4 : p % 4 = 1) (ha : a < p) :
    let w := (binaryDigits p).length
    let b := a ^ ((p-1)/4) % p
    let run := rootTrial (inputMemory [(p : ℤ),(a : ℤ)])
    run.result.1.length = w ∧ value run.result.1 = b ∧
      (run.result.2 = true ↔ b ^ 2 % p = p-1) ∧
      run.gates = (62*w*w+7*w)*(w-2)+(31*w+2)*w+3*w := by
  let m := inputMemory [(p : ℤ),(a : ℤ)]
  let w := (binaryDigits p).length
  let P := loadWord m 3 w
  let b := a ^ ((p-1)/4) % p
  let Q := rootTrialPower m
  let S := squareMod P Q.result
  obtain ⟨h0, hP, _⟩ := source_load p a (by omega) ha
  change m 2 = (w : ℤ) at h0
  change value P = p at hP
  have pLen : P.length = w := loadWord_length ..
  obtain ⟨qLen,qVal,qCost⟩ := rootTrialPower_spec p a hp hp4 ha
  change Q.result.length = w at qLen
  change value Q.result = b at qVal
  change Q.gates = (62*w*w+7*w)*(w-2) at qCost
  obtain ⟨sLen,sVal,sCost⟩ := squareMod_spec P Q.result (qLen.trans pLen.symm)
    (by rw [qVal,hP]; exact Nat.mod_lt _ (by omega))
  change S.result.length = P.length at sLen
  change value S.result = _ at sVal
  change S.gates = _ at sCost
  have lens := sLen.trans (clearLow_length P).symm
  have ⟨eqBits, eqCost⟩ := equalWord_spec S.result (clearLow P) lens
  have predVal := clearLow_value P (by simpa [hP] using hp4)
  have reduced : (m 2).toNat = w := by simp [h0]
  change (rootTrial m).result.1.length = w ∧ value (rootTrial m).result.1 = b ∧ _
  unfold rootTrial
  rw [reduced]
  change Q.result.length = w ∧ value Q.result = b ∧
    ((equalWord S.result (clearLow P)).result = true ↔ b^2%p = p-1) ∧
    Q.gates + (S.gates + ((equalWord S.result (clearLow P)).gates + 0)) = _
  refine ⟨qLen,qVal,?_,?_⟩
  · rw [eqBits,decide_eq_true_eq,← value_injective _ _ lens,sVal,predVal,qVal,hP]
  · rw [qCost,sCost,eqCost,sLen,pLen]
    dsimp [w]
    omega

/-- Cubic gate bound for the complete deterministic calculation of a trial. -/
theorem rootTrial_gate_bound (p a : ℕ) (hp : 1 < p) (hp4 : p % 4 = 1) (ha : a < p) :
    let w := (binaryDigits p).length
    (rootTrial (inputMemory [(p : ℤ),(a : ℤ)])).gates ≤ 105*w^3 := by
  let w := (binaryDigits p).length
  rw [(rootTrial_spec p a hp hp4 ha).2.2.2]
  change (62*w*w+7*w)*(w-2)+(31*w+2)*w+3*w ≤ 105*w^3
  rcases Nat.eq_zero_or_pos w with hw|hw
  · simp [hw]
  have h1 := Nat.mul_le_mul_left w (show 1 ≤ w by omega)
  have h2 := Nat.mul_le_mul_left (w*w) (show 1 ≤ w by omega)
  have h3 := Nat.mul_le_mul_left (62*w*w+7*w) (Nat.sub_le w 2)
  nlinarith

/-- The integer digits and the decision bit produced by the complete trial on the
canonical representative of a sampled unit agree with Algorithm 4.5.1. -/
theorem rootTrial_unit_spec {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) (g : (ZMod p)ˣ) :
    let run := rootTrial (inputMemory [(p : ℤ),((g : ZMod p).val : ℤ)])
    let beta := ANT.Ch4.rootTrial p g
    value run.result.1 = (beta : ZMod p).val ∧ (run.result.2 = true ↔ beta^2 = -1) := by
  let e := (p-1)/4
  let a := (g : ZMod p).val
  let b := a ^ e % p
  let beta := ANT.Ch4.rootTrial p g
  have hp := (Fact.out : p.Prime).one_lt
  have aa : (a : ZMod p) = (g : ZMod p) := ZMod.natCast_zmod_val _
  have vb : (beta : ZMod p).val = b := by
    change ((g : ZMod p)^e).val = a^e%p
    rw [← aa, ← Nat.cast_pow, ZMod.val_natCast]
  have bb : (b : ZMod p) = (beta : ZMod p) := by rw [← vb, ZMod.natCast_zmod_val]
  have vs : ((beta^2 : (ZMod p)ˣ) : ZMod p).val = b^2%p := by
    change ((beta : ZMod p)^2).val = _
    rw [← bb, ← Nat.cast_pow, ZMod.val_natCast]
  have vn : (-1 : ZMod p).val = p-1 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    exact ZMod.val_neg_one k
  have test := rootTrial_spec p a hp hp4 (ZMod.val_lt _)
  refine ⟨test.2.1.trans vb.symm, test.2.2.1.trans ?_⟩
  change b^2 % p = p-1 ↔ beta^2 = -1
  rw [← vs, ← vn]
  constructor
  · intro h
    exact Units.ext (ZMod.val_injective _ h)
  · intro h
    exact congrArg (fun u : (ZMod p)ˣ ↦ (u : ZMod p).val) h

end BinaryMod
namespace ThresholdEEA

open ANTLocal ANTLocal.IntRAM

/-- The next row computed by the source extended Euclidean recurrence. -/
def nextRow (prev cur : Euclid.Row) : Euclid.Row :=
  let q : ℤ := (prev.r / cur.r : ℕ)
  ⟨prev.r % cur.r, prev.s - q * cur.s, prev.t - q * cur.t⟩

/-- Stop at the first remainder below the threshold. A zero remainder also
stops the loop when a caller supplies the degenerate threshold zero. -/
def read (k : ℕ) (prev cur : Euclid.Row) : Euclid.Row :=
  if h : cur.r = 0 ∨ cur.r < k then cur
  else read k cur (nextRow prev cur)
termination_by cur.r
decreasing_by
  exact Nat.mod_lt _ (Nat.pos_of_ne_zero fun hz ↦ h (Or.inl hz))

/-- The thresholded extended Euclidean algorithm started from the standard pair. -/
def run (n b k : ℕ) : Euclid.Row :=
  read k ⟨n, 1, 0⟩ ⟨b, 0, 1⟩

private def rebase (q : ℤ) (row : Euclid.Row) : Euclid.Row :=
  ⟨row.r, row.t, row.s - q * row.t⟩

private theorem nextRow_rebase (q : ℤ) (u v : Euclid.Row) :
    nextRow (rebase q u) (rebase q v) = rebase q (nextRow u v) := by
  simp only [nextRow, rebase, Euclid.Row.mk.injEq, true_and]
  ring

private theorem read_rebase (k : ℕ) (q : ℤ) (u v : Euclid.Row) :
    read k (rebase q u) (rebase q v) = rebase q (read k u v) := by
  conv_lhs => rw [read]
  conv_rhs => arg 2; rw [read]
  by_cases h : v.r = 0 ∨ v.r < k
  · simp only [rebase, h, reduceDIte]
  · have he : (rebase q v).r = 0 ∨ (rebase q v).r < k ↔ v.r = 0 ∨ v.r < k := Iff.rfl
    rw [dif_neg (mt he.mp h), dif_neg h, nextRow_rebase]
    exact read_rebase k q v (nextRow u v)
termination_by v.r
decreasing_by
  exact Nat.mod_lt _ (Nat.pos_of_ne_zero fun hz ↦ h (Or.inl hz))

private theorem traceHead (a b : ℕ) : ∃ L, Euclid.trace a b = ⟨a, 1, 0⟩ :: L := by
  by_cases h : b = 0
  · subst b
    simp [Euclid.trace]
  · rw [Euclid.trace, dif_neg h]
    exact ⟨_, rfl⟩

private theorem traceFirstTwo (a b : ℕ) :
    ∃ L, Euclid.trace a b = ⟨a, 1, 0⟩ :: ⟨b, 0, 1⟩ :: L := by
  by_cases h : b = 0
  · subst b
    simp [Euclid.trace]
  · obtain ⟨L, hL⟩ := traceHead b (a % b)
    rw [Euclid.trace, dif_neg h, hL, List.map_cons]
    simp

private theorem trace_step (n b : ℕ) (hb : 0 < b) :
    Euclid.trace n b = ⟨n, 1, 0⟩ :: (Euclid.trace b (n % b)).map (rebase (n / b : ℕ)) := by
  rw [Euclid.trace, dif_neg hb.ne']
  rfl

private theorem trace_row_step (n b i : ℕ) (hb : 0 < b) :
    Euclid.row n b (i + 1) = rebase (n / b : ℕ) (Euclid.row b (n % b) i) := by
  unfold Euclid.row
  rw [trace_step n b hb, List.getD_cons_succ,
    show (⟨0, 0, 0⟩ : Euclid.Row) = rebase (n / b : ℕ) ⟨0, 0, 0⟩ by simp [rebase],
    List.getD_eq_getElem?_getD, List.getElem?_map, Option.getD_map]
  rfl

private theorem select_step (n b k : ℕ) (hb : 0 < b) (hk : k ≤ n) :
    effectiveThueIndex n b k = effectiveThueIndex b (n % b) k + 1 := by
  simp [effectiveThueIndex, trace_step n b hb, List.findIdx_cons, Nat.not_lt_of_ge hk,
    List.findIdx_map, rebase, Function.comp_def]
  rfl

private theorem run_step (n b k : ℕ) (hb : 0 < b) (hk : k ≤ b) :
    run n b k = rebase (n / b : ℕ) (run b (n % b) k) := by
  unfold run
  rw [read, dif_neg (show ¬ (b = 0 ∨ b < k) by omega)]
  have hleft : (⟨b, 0, 1⟩ : Euclid.Row) = rebase (n / b : ℕ) ⟨b, 1, 0⟩ := by simp [rebase]
  have hright : nextRow ⟨n, 1, 0⟩ ⟨b, 0, 1⟩ =
      rebase (n / b : ℕ) ⟨n % b, 0, 1⟩ := by simp [nextRow, rebase]
  rw [hright, hleft, read_rebase]

/-- Execution of the loop returns exactly the first below-threshold row of
the original EEA trace, with all three remainder and coefficient fields. -/
theorem run_eq_trace (k n b : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    run n b k = Euclid.row n b (effectiveThueIndex n b k) := by
  induction b using Nat.strong_induction_on generalizing n with
  | h b ih =>
    by_cases hb : b < k
    · obtain ⟨L, hL⟩ := traceFirstTwo n b
      have hindex : effectiveThueIndex n b k = 1 := by
        simp [effectiveThueIndex, hL, List.findIdx_cons, Nat.not_lt_of_ge hkn, hb]
      rw [hindex, run, read, dif_pos (show b = 0 ∨ b < k from Or.inr hb)]
      simp [Euclid.row, hL, List.getD]
    · have hbpos : 0 < b := by omega
      rw [run_step n b k hbpos (by omega), select_step n b k hbpos hkn,
        trace_row_step n b _ hbpos, ih (n % b) (Nat.mod_lt _ hbpos) b (by omega)]

/-- Exact arithmetic specification of the executable loop on the legal
source inputs. Bounds are strict even when the selected remainder is zero. -/
theorem run_correct (n b k limit : ℕ) (hb : b < n) (hk : 0 < k)
    (hkn : k ≤ n) (hlimit : n < k * limit) :
    let row := run n b k
    Int.ModEq n (row.r : ℤ) ((b : ℤ) * row.t) ∧
      row.r < k ∧ 0 < |row.t| ∧ |row.t| < limit := by
  rw [run_eq_trace k n b hk hkn]
  exact (effectiveThue_trace_spec n b k limit hb hk hkn hlimit).2

/-- Pairs of rows on which the Euclidean loop performs a division. This is
an instrumentation of the same state transitions as `read`. -/
def readPairs (k : ℕ) (prev cur : Euclid.Row) : List (Euclid.Row × Euclid.Row) :=
  if h : cur.r = 0 ∨ cur.r < k then []
  else (prev, cur) :: readPairs k cur (nextRow prev cur)
termination_by cur.r
decreasing_by
  exact Nat.mod_lt _ (Nat.pos_of_ne_zero fun hz ↦ h (Or.inl hz))

/-- Division states for the standard initial pair. -/
def pairs (n b k : ℕ) : List (Euclid.Row × Euclid.Row) :=
  readPairs k ⟨n, 1, 0⟩ ⟨b, 0, 1⟩

private theorem pairs_stop {n b k : ℕ} (hb : b < k) : pairs n b k = [] := by
  unfold pairs
  rw [readPairs, dif_pos (show b = 0 ∨ b < k from Or.inr hb)]

private theorem readPairs_rebase (k : ℕ) (q : ℤ) (u v : Euclid.Row) :
    readPairs k (rebase q u) (rebase q v) =
      (readPairs k u v).map (Prod.map (rebase q) (rebase q)) := by
  conv_lhs => rw [readPairs]
  conv_rhs => arg 2; rw [readPairs]
  by_cases h : v.r = 0 ∨ v.r < k
  · simp only [rebase, h, reduceDIte, List.map_nil]
  · have he : (rebase q v).r = 0 ∨ (rebase q v).r < k ↔ v.r = 0 ∨ v.r < k := Iff.rfl
    rw [dif_neg (mt he.mp h), dif_neg h, nextRow_rebase, List.map_cons]
    change (rebase q u, rebase q v) :: readPairs k (rebase q v) (rebase q (nextRow u v)) =
      (rebase q u, rebase q v) :: (readPairs k v (nextRow u v)).map
        (Prod.map (rebase q) (rebase q))
    rw [readPairs_rebase k q v (nextRow u v)]
termination_by v.r
decreasing_by
  exact Nat.mod_lt _ (Nat.pos_of_ne_zero fun hz ↦ h (Or.inl hz))

private theorem pairs_step {n b k : ℕ} (hb : 0 < b) (hk : k ≤ b) :
    pairs n b k = (⟨n, 1, 0⟩, ⟨b, 0, 1⟩) ::
      (pairs b (n % b) k).map (Prod.map (rebase (n / b : ℕ)) (rebase (n / b : ℕ))) := by
  unfold pairs
  rw [readPairs, dif_neg (show ¬ (b = 0 ∨ b < k) by omega)]
  have hleft : (⟨b, 0, 1⟩ : Euclid.Row) = rebase (n / b : ℕ) ⟨b, 1, 0⟩ := by simp [rebase]
  have hright : nextRow ⟨n, 1, 0⟩ ⟨b, 0, 1⟩ =
      rebase (n / b : ℕ) ⟨n % b, 0, 1⟩ := by simp [nextRow, rebase]
  rw [hright, hleft, readPairs_rebase]

private theorem pairs_trace_membership (n b k : ℕ) (hk : 0 < k)
    (z : Euclid.Row × Euclid.Row) (hz : z ∈ pairs n b k) :
    z.1 ∈ Euclid.trace n b ∧ z.2 ∈ Euclid.trace n b := by
  induction b using Nat.strong_induction_on generalizing n z with
  | h b ih =>
    by_cases hb : b < k
    · rw [pairs_stop hb] at hz
      simp at hz
    · have hp : 0 < b := by omega
      rw [pairs_step hp (by omega), List.mem_cons, List.mem_map] at hz
      rcases hz with rfl | ⟨v, hv, rfl⟩
      · obtain ⟨L, hL⟩ := traceFirstTwo n b
        simp [hL]
      · obtain ⟨h1,h2⟩ := ih (n % b) (Nat.mod_lt _ hp) b v hv
        rw [trace_step n b hp]
        exact ⟨List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, h1, rfl⟩),
          List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, h2, rfl⟩)⟩

private theorem pairs_length_le (n b k : ℕ) (hk : 0 < k) :
    (pairs n b k).length + 2 ≤ (Euclid.trace n b).length := by
  induction b using Nat.strong_induction_on generalizing n with
  | h b ih =>
    by_cases hb : b < k
    · obtain ⟨L, hL⟩ := traceFirstTwo n b
      simp [pairs_stop hb, hL]
    · have hp : 0 < b := by omega
      rw [pairs_step hp (by omega), List.length_cons, List.length_map, trace_step n b hp,
        List.length_cons, List.length_map]
      have hi := ih (n % b) (Nat.mod_lt _ hp) b
      omega

private theorem bitLength_pos (x : ℤ) : 1 ≤ bitLength x := Nat.le_max_left _ _

private theorem bitLength_nat_mono {a b : ℕ} (h : a ≤ b) :
    bitLength (a : ℤ) ≤ bitLength (b : ℤ) := by
  simp only [bitLength, Int.natAbs_natCast]
  exact max_le_max le_rfl (Nat.size_le_size h)

private theorem bitLength_from_natAbs (x : ℤ) (n : ℕ) (hx : x.natAbs ≤ max 1 n) :
    bitLength x ≤ bitLength (n : ℤ) := by
  change bitLength (x.natAbs : ℤ) ≤ _
  exact (bitLength_nat_mono hx).trans (by cases n <;> simp [bitLength])

private theorem quotient_bits (n b : ℕ) (hb : 0 < b) (hbn : b ≤ n) :
    bitLength (n / b : ℕ) + bitLength (b : ℤ) ≤ bitLength (n : ℤ) + 1 := by
  have hsize (x : ℕ) (hx : 0 < x) : bitLength (x : ℤ) = x.size := by
    simp only [bitLength, Int.natAbs_natCast]
    exact max_eq_right (Nat.size_pos.mpr hx)
  have hpow (x : ℕ) (hx : 0 < x) : 2 ^ (x.size - 1) ≤ x := by
    apply Nat.lt_size.mp
    have hs := Nat.size_pos.mpr hx
    omega
  have hn := hb.trans_le hbn
  have hq := Nat.div_pos hbn hb
  have hprod : 2 ^ (b.size - 1 + ((n / b).size - 1)) ≤ n := by
    rw [pow_add]
    exact (Nat.mul_le_mul (hpow b hb) (hpow (n / b) hq)).trans (Nat.mul_div_le _ _)
  have hlt := Nat.lt_size.mpr hprod
  have hsb := Nat.size_pos.mpr hb
  have hsq := Nat.size_pos.mpr hq
  rw [hsize _ hq, hsize _ hb, hsize _ hn]
  omega

/-- Bit length of the actual quotient at a division state. -/
def quotientWidth (z : Euclid.Row × Euclid.Row) : ℕ :=
  bitLength (z.1.r / z.2.r : ℕ)

private theorem quotientWidths_step {n b k : ℕ} (hb : 0 < b) (hk : k ≤ b) :
    (pairs n b k).map quotientWidth =
      bitLength (n / b : ℕ) :: (pairs b (n % b) k).map quotientWidth := by
  rw [pairs_step hb hk, List.map_cons, List.map_map]
  rfl

private theorem quotientWidths_sum_le (n b k : ℕ) (hk : 0 < k) (hbn : b ≤ n) :
    ((pairs n b k).map quotientWidth).sum ≤ bitLength (n : ℤ) + (pairs n b k).length := by
  induction b using Nat.strong_induction_on generalizing n with
  | h b ih =>
    by_cases hb : b < k
    · simp [pairs_stop hb]
    · have hp : 0 < b := by omega
      have hkb : k ≤ b := by omega
      have hmod := Nat.mod_lt n hp
      have htail := ih (n % b) hmod b hmod.le
      have hq := quotient_bits n b hp hbn
      rw [quotientWidths_step hp hkb,List.sum_cons,pairs_step hp hkb,List.length_cons,
        List.length_map]
      omega

/-- A schoolbook bit-work charge covering division, both coefficient
multiplications and subtractions, and a fixed number of tests and moves. -/
def stepCharge (z : Euclid.Row × Euclid.Row) : ℕ :=
  (bitLength (z.2.r : ℤ) + 2 * bitLength z.2.s + 2 * bitLength z.2.t) * quotientWidth z +
  (2 * bitLength (z.1.r : ℤ) + bitLength z.1.s + bitLength z.1.t + 5)

/-- Total schoolbook charge, including allowance for initial and final
binary input/output and the last threshold comparison. -/
def bitWork (n b k : ℕ) : ℕ :=
  16 * (bitLength (n : ℤ) + bitLength (b : ℤ)) + ((pairs n b k).map stepCharge).sum

private theorem stepCharge_le (n b k : ℕ) (hk : 0 < k) (hbn : b ≤ n)
    (z : Euclid.Row × Euclid.Row) (hz : z ∈ pairs n b k) :
    stepCharge z ≤ 14 * bitLength (n : ℤ) * quotientWidth z := by
  let L := bitLength (n : ℤ)
  obtain ⟨h1,h2⟩ := pairs_trace_membership n b k hk z hz
  obtain ⟨hr1, hs1, ht1⟩ := euclid_trace_row_bounds n b hbn z.1 h1
  obtain ⟨hr2, hs2, ht2⟩ := euclid_trace_row_bounds n b hbn z.2 h2
  have r1 : bitLength (z.1.r : ℤ) ≤ L := bitLength_nat_mono hr1
  have r2 : bitLength (z.2.r : ℤ) ≤ L := bitLength_nat_mono hr2
  have s1 : bitLength z.1.s ≤ L := bitLength_from_natAbs _ _ (hs1.trans (max_le_max le_rfl hbn))
  have s2 : bitLength z.2.s ≤ L := bitLength_from_natAbs _ _ (hs2.trans (max_le_max le_rfl hbn))
  have t1 : bitLength z.1.t ≤ L := bitLength_from_natAbs _ _ ht1
  have t2 : bitLength z.2.t ≤ L := bitLength_from_natAbs _ _ ht2
  have hL : 1 ≤ L := bitLength_pos _
  have hQ : 0 < quotientWidth z := bitLength_pos _
  unfold stepCharge
  calc
    _ ≤ 5 * L * quotientWidth z + 9 * L :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)
    _ ≤ 5 * L * quotientWidth z + 9 * L * quotientWidth z :=
      Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hQ) _
    _ = _ := by change _ = 14 * L * quotientWidth z; ring

private theorem initial_stepCharge_le (n b : ℕ) :
    stepCharge (⟨n,1,0⟩,⟨b,0,1⟩) ≤ 14 * bitLength (n : ℤ) * bitLength (b : ℤ) := by
  let A := bitLength (n : ℤ)
  let B := bitLength (b : ℤ)
  have hA : 1 ≤ A := bitLength_pos _
  have hB : 1 ≤ B := bitLength_pos _
  have hQ : bitLength (n / b : ℕ) ≤ A := bitLength_nat_mono (Nat.div_le_self ..)
  have h0 : bitLength (0 : ℤ) = 1 := rfl
  have h1 : bitLength (1 : ℤ) = 1 := rfl
  change (B + 2 * bitLength 0 + 2 * bitLength 1) * bitLength (n / b : ℕ) +
    (2 * A + bitLength 1 + bitLength 0 + 5) ≤ 14 * A * B
  rw [h0, h1]
  calc
    _ ≤ 5 * B * A + 9 * A := Nat.add_le_add (Nat.mul_le_mul (by omega) hQ) (by omega)
    _ ≤ 5 * B * A + 9 * A * B := Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hB) _
    _ = _ := by ring

private theorem sum_stepCharge_le (L : ℕ) (xs : List (Euclid.Row × Euclid.Row))
    (h : ∀ z ∈ xs, stepCharge z ≤ L * quotientWidth z) :
    (xs.map stepCharge).sum ≤ L * (xs.map quotientWidth).sum := by
  induction xs with
  | nil => simp
  | cons z zs ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (h _ (List.mem_cons_self ..))
      (ih fun y hy ↦ h y (List.mem_cons_of_mem z hy))

/-- The actual threshold loop has the source product bound in the
schoolbook bit-work model. No unbounded quotient or coefficient operation
is assigned unit cost by this charge. -/
theorem bitWork_le (n b k : ℕ) (hk : 0 < k) (hbn : b ≤ n) :
    bitWork n b k ≤ 102 * bitLength (n : ℤ) * bitLength (b : ℤ) := by
  let A := bitLength (n : ℤ)
  let B := bitLength (b : ℤ)
  have hA : 0 < A := bitLength_pos _
  have hB : 0 < B := bitLength_pos _
  have hhead : 16 * (A + B) ≤ 32 * A * B := by
    have hAB := Nat.le_mul_of_pos_right A hB
    have hBA := Nat.le_mul_of_pos_left B hA
    calc
      _ ≤ 16 * (A*B + A*B) := Nat.mul_le_mul_left _ (Nat.add_le_add hAB hBA)
      _ = _ := by ring
  change 16 * (A + B) + ((pairs n b k).map stepCharge).sum ≤ 102 * A * B
  suffices hbnd : ((pairs n b k).map stepCharge).sum ≤ 70 * A * B by
    have ht := Nat.add_le_add hhead hbnd
    calc
      _ ≤ 32 * A * B + 70 * A * B := ht
      _ = _ := by ring
  by_cases hb : b < k
  · simp [pairs_stop hb]
  · have hp : 0 < b := by omega
    have hkb : k ≤ b := by omega
    let F := Prod.map (rebase (n / b : ℕ)) (rebase (n / b : ℕ))
    let zs := (pairs b (n % b) k).map F
    have hz : pairs n b k = (⟨n,1,0⟩,⟨b,0,1⟩) :: zs := pairs_step hp hkb
    have hbq := quotientWidths_sum_le b (n % b) k hk (Nat.mod_lt n hp).le
    have hl := pairs_length_le b (n % b) k hk
    have htraceLen := euclid_trace_length_le b (n % b) (Nat.mod_lt n hp).le
    have hbits : (n % b).size ≤ B := (Nat.size_le_size (Nat.mod_lt n hp).le).trans (by
      simp [B, bitLength])
    have hsum : (zs.map quotientWidth).sum ≤ 4 * B := by
      change (((pairs b (n % b) k).map F).map quotientWidth).sum ≤ _
      rw [List.map_map]
      change ((pairs b (n % b) k).map quotientWidth).sum ≤ _
      omega
    have htail : (zs.map stepCharge).sum ≤ 14 * A * (4 * B) := by
      apply (sum_stepCharge_le (14 * A) zs ?_).trans (Nat.mul_le_mul_left _ hsum)
      intro z hm
      exact stepCharge_le n b k hk hbn z (hz ▸ List.mem_cons_of_mem _ hm)
    rw [hz,List.map_cons,List.sum_cons]
    calc
      _ ≤ 14 * A * B + 14 * A * (4 * B) := Nat.add_le_add (initial_stepCharge_le n b) htail
      _ = _ := by ring

/-- After exactly this many computed divisions the loop reaches the selected
trace row. The initial candidate is trace row one. -/
theorem pairs_length_eq_selected (n b k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    (pairs n b k).length + 1 = effectiveThueIndex n b k := by
  induction b using Nat.strong_induction_on generalizing n with
  | h b ih =>
    by_cases hb : b < k
    · obtain ⟨L, hL⟩ := traceFirstTwo n b
      simp [pairs_stop hb, effectiveThueIndex, hL, List.findIdx_cons, Nat.not_lt_of_ge hkn, hb]
    · have hp : 0 < b := by omega
      rw [pairs_step hp (by omega), List.length_cons, List.length_map, select_step n b k hp hkn]
      have htail := ih (n % b) (Nat.mod_lt _ hp) b (by omega)
      omega

/-- The exact two-integer output for the two-squares step. The
threshold loop retains the Bézout rows internally until this point. -/
def twoSquaresReadout (p : ℕ) (root : ZMod p) : List ℤ :=
  let row := run p root.val (Nat.sqrt p + 1)
  [(row.r : ℤ), row.t]

/-- A verified root of minus one gives the final two-square output through the
executable threshold loop. Its schoolbook charge is quadratic in the input width. -/
theorem twoSquaresReadout_spec (p : ℕ) (hp : Nat.Prime p) (hp4 : p % 4 = 1)
    (root : ZMod p) (hroot : root ^ 2 = -1) :
    (∃ r t : ℤ, twoSquaresReadout p root = [r,t] ∧ (p : ℤ) = r ^ 2 + t ^ 2) ∧
      bitWork p root.val (Nat.sqrt p + 1) ≤ 102 * (bitLength (p : ℤ)) ^ 2 := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  let k := Nat.sqrt p + 1
  let j := effectiveThueIndex p root.val k
  let row := Euclid.row p root.val j
  have hk : 0 < k := Nat.succ_pos _
  have hkp : k ≤ p := Nat.succ_le_of_lt (Nat.sqrt_lt_self hp.one_lt)
  have hrootLt := ZMod.val_lt root
  have hspec : (row.r : ℤ) ^ 2 + row.t ^ 2 = p :=
    twoSquaresOfRoot_spec p hp hp4 root hroot
  refine ⟨⟨(row.r : ℤ), row.t, ?_, hspec.symm⟩, ?_⟩
  · unfold twoSquaresReadout
    rw [run_eq_trace k p root.val hk hkp]
  · rw [pow_two, ← Nat.mul_assoc]
    exact (bitWork_le p root.val k hk hrootLt.le).trans
      (Nat.mul_le_mul_left _ (bitLength_nat_mono hrootLt.le))

end ThresholdEEA

end ANT.Ch4


namespace ANT.Ch4.ThresholdEEA

open ANTLocal

/-- The signed Bézout coefficients alternate throughout the reconstruction.
This is the invariant that justifies adding the two coefficient magnitudes. -/
def OppositeCoefficients (prev cur : Euclid.Row) : Prop :=
  (0 ≤ prev.t ∧ cur.t ≤ 0) ∨ (prev.t ≤ 0 ∧ 0 ≤ cur.t)

private theorem nextRow_opposite {prev cur : Euclid.Row}
    (h : OppositeCoefficients prev cur) :
    OppositeCoefficients cur (nextRow prev cur) := by
  have hq : 0 ≤ ((prev.r / cur.r : ℕ) : ℤ) := Int.natCast_nonneg _
  rcases h with ⟨hp, hc⟩ | ⟨hp, hc⟩
  · exact Or.inr ⟨hc, sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hq hc).trans hp)⟩
  · exact Or.inl ⟨hc, sub_nonpos.mpr (hp.trans (mul_nonneg hq hc))⟩

/-- On every active iteration the stored nonnegative coefficient update is
exactly the magnitude of the signed Euclidean recurrence. -/
theorem nextRow_natAbs {prev cur : Euclid.Row} (h : OppositeCoefficients prev cur) :
    (nextRow prev cur).t.natAbs = prev.t.natAbs + (prev.r / cur.r) * cur.t.natAbs := by
  unfold nextRow
  have hq : 0 ≤ ((prev.r / cur.r : ℕ) : ℤ) := Int.natCast_nonneg _
  have hs (a : ℤ) (ha : a ≤ 0) : (a.natAbs : ℤ) = -a := by omega
  have ht (a : ℤ) (ha : 0 ≤ a) : (a.natAbs : ℤ) = a := by omega
  rcases h with ⟨hp, hc⟩ | ⟨hp, hc⟩
  · have h := sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hq hc).trans hp)
    apply Int.ofNat_inj.mp
    rw [Int.natCast_add, Int.natCast_mul, ht _ h, ht _ hp, hs _ hc]
    ring
  · have h := sub_nonpos.mpr (hp.trans (mul_nonneg hq hc))
    apply Int.ofNat_inj.mp
    rw [Int.natCast_add, Int.natCast_mul, hs _ h, hs _ hp, ht _ hc]
    ring

private theorem readPairs_invariant (k : ℕ) (prev cur : Euclid.Row)
    (hs : OppositeCoefficients prev cur) (z : Euclid.Row × Euclid.Row)
    (hz : z ∈ readPairs k prev cur) :
    OppositeCoefficients z.1 z.2 ∧ 0 < z.2.r ∧ k ≤ z.2.r := by
  by_cases h : cur.r = 0 ∨ cur.r < k
  · rw [readPairs, dif_pos h] at hz
    simp at hz
  · rw [readPairs, dif_neg h, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ⟨hs, Nat.pos_of_ne_zero fun he ↦ h (Or.inl he), Nat.le_of_not_gt fun he ↦ h (Or.inr he)⟩
    · exact readPairs_invariant k cur (nextRow prev cur) (nextRow_opposite hs) z hz
termination_by cur.r
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero fun hz ↦ h (Or.inl hz))

/-- All pairs on which the executable threshold loop divides have positive
divisors and the alternating sign invariant for the two-square readout. -/
theorem pairs_invariant (n b k : ℕ) (z : Euclid.Row × Euclid.Row)
    (hz : z ∈ pairs n b k) :
    OppositeCoefficients z.1 z.2 ∧ 0 < z.2.r ∧ k ≤ z.2.r :=
  readPairs_invariant _ _ _ (Or.inr ⟨by norm_num, by norm_num⟩) z hz

/-- The machine compares the square of the remainder to the modulus, while
the source loop compares that remainder against the successor of its square root. -/
theorem reconstruct_guard (p r : ℕ) :
    r < Nat.sqrt p + 1 ↔ r * r ≤ p := by
  exact Nat.lt_succ_iff.trans Nat.le_sqrt

/-- The fixed iteration count in the reconstruction covers all divisions and
the terminating square comparison, with room left for idle iterations. -/
theorem reconstruct_rounds (p b : ℕ) (hb : b ≤ p) :
    (pairs p b (Nat.sqrt p + 1)).length + 1 < 2 * p.size + 3 := by
  have hlen := pairs_length_le p b (Nat.sqrt p + 1) (Nat.succ_pos _)
  have htrace := euclid_trace_length_le p b hb
  have hsize := Nat.size_le_size hb
  omega

private theorem square_capacity (p : ℕ) :
    (p + 1) * (p + 1) ≤ 2 ^ (2 * p.size) := by
  rw [Nat.mul_comm 2 p.size, pow_mul, pow_two]
  exact Nat.mul_le_mul (Nat.succ_le_of_lt (Nat.lt_size_self p))
    (Nat.succ_le_of_lt (Nat.lt_size_self p))

private theorem double_padding (p : ℕ) :
    2 ^ (2 * p.size) < 2 ^ (2 * p.size + 2) := by
  rw [pow_add]
  have h : 0 < 2 ^ (2 * p.size) := by positivity
  omega

/-- Every active reconstruction operation fits in the actual assembly
word span, including the intermediate coefficient product, its sum with
the previous coefficient and the squared remainder. -/
theorem reconstruct_active_bounds (p b : ℕ) (hp : 0 < p) (hb : b ≤ p)
    (z : Euclid.Row × Euclid.Row) (hz : z ∈ pairs p b (Nat.sqrt p + 1)) :
    let q := z.1.r / z.2.r
    let cap := 2 ^ (2 * p.size + 2)
    p < cap ∧ z.1.r < cap ∧ z.2.r < cap ∧ 0 < z.2.r ∧
      p < z.2.r * z.2.r ∧ z.2.r * z.2.r < cap ∧
      z.1.t.natAbs < cap ∧ z.2.t.natAbs < cap ∧
      q < cap ∧ q * z.2.t.natAbs < cap ∧
      z.1.t.natAbs + q * z.2.t.natAbs < cap ∧
      z.1.t.natAbs + q * z.2.t.natAbs = (nextRow z.1 z.2).t.natAbs ∧
      (nextRow z.1 z.2).r < z.2.r := by
  obtain ⟨hprev, hcur⟩ := pairs_trace_membership p b _ (Nat.succ_pos _) z hz
  obtain ⟨hrp, _, htp⟩ := euclid_trace_row_bounds p b hb z.1 hprev
  obtain ⟨hrc, _, htc⟩ := euclid_trace_row_bounds p b hb z.2 hcur
  rw [max_eq_right (show 1 ≤ p by omega)] at htp htc
  obtain ⟨hsign, hpos, hguard⟩ := pairs_invariant p b _ z hz
  let q := z.1.r / z.2.r
  let cap := 2 ^ (2 * p.size + 2)
  have hq : q ≤ p := (Nat.div_le_self _ _).trans hrp
  have hprod : q * z.2.t.natAbs ≤ p * p := Nat.mul_le_mul hq htc
  have hmul : p * p ≤ (p + 1) * (p + 1) := Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
  have hprodSum : p + p * p ≤ (p + 1) * (p + 1) := by nlinarith
  have hbnd : (p + 1) * (p + 1) < cap := (square_capacity p).trans_lt (double_padding p)
  have hp' : p < cap := (show p ≤ (p + 1) * (p + 1) by nlinarith).trans_lt hbnd
  have hguard' : p < z.2.r * z.2.r :=
    lt_of_not_ge fun h ↦ (Nat.not_lt_of_ge hguard) ((reconstruct_guard p z.2.r).mpr h)
  have hsq : z.2.r * z.2.r ≤ p * p := Nat.mul_le_mul hrc hrc
  exact ⟨hp', hrp.trans_lt hp', hrc.trans_lt hp', hpos, hguard',
    (hsq.trans hmul).trans_lt hbnd, htp.trans_lt hp', htc.trans_lt hp', hq.trans_lt hp',
    (hprod.trans hmul).trans_lt hbnd, (Nat.add_le_add htp hprod).trans_lt (hprodSum.trans_lt hbnd),
    (nextRow_natAbs hsign).symm, Nat.mod_lt _ hpos⟩

end ANT.Ch4.ThresholdEEA

namespace ANT.Ch4.ThresholdEEA

open ANTLocal

/-- Scalar interpretation of the registers and words modified by the
reconstruction loop. The signed coefficients themselves are never stored. -/
structure ReconstructionState where
  searching : Bool
  prevR : ℕ
  currR : ℕ
  prevT : ℕ
  currT : ℕ

private def ReconstructionState.ofRows (searching : Bool) (prev cur : Euclid.Row) :
    ReconstructionState :=
  ⟨searching, prev.r, cur.r, prev.t.natAbs, cur.t.natAbs⟩

/-- One iteration of the reconstruction, including the inactive padding
after the comparison has reached the selected row. -/
def reconstructIteration (p : ℕ) (s : ReconstructionState) : ReconstructionState :=
  if s.searching then
    if s.currR * s.currR ≤ p then { s with searching := false }
    else
      ⟨true, s.currR, s.prevR % s.currR, s.currT, s.prevT + (s.prevR / s.currR) * s.currT⟩
  else s

/-- The fixed number of iterations carried out by the outer RAM loop. -/
def reconstructIterations (p : ℕ) : ℕ → ReconstructionState → ReconstructionState
  | 0, s => s
  | j+1, s => reconstructIterations p j (reconstructIteration p s)

private theorem reconstructIterations_idle (p fuel : ℕ) (s : ReconstructionState)
    (h : s.searching = false) : reconstructIterations p fuel s = s := by
  induction fuel with
  | zero => rfl
  | succ fuel ih => simpa [reconstructIterations, reconstructIteration, h] using ih

private theorem reconstructIteration_active (p : ℕ) (prev cur : Euclid.Row)
    (h : p < cur.r * cur.r) (hs : OppositeCoefficients prev cur) :
    reconstructIteration p (.ofRows true prev cur) = .ofRows true cur (nextRow prev cur) := by
  simp [reconstructIteration, ReconstructionState.ofRows, h.not_ge, nextRow_natAbs hs,
    show (nextRow prev cur).r = prev.r % cur.r from rfl]

private theorem reconstructIterations_selects (p fuel : ℕ) (prev cur : Euclid.Row)
    (hs : OppositeCoefficients prev cur)
    (hl : (readPairs (Nat.sqrt p + 1) prev cur).length + 1 ≤ fuel) :
    let s := reconstructIterations p fuel (.ofRows true prev cur)
    s.searching = false ∧
      s.currR = (read (Nat.sqrt p + 1) prev cur).r ∧
      s.currT = (read (Nat.sqrt p + 1) prev cur).t.natAbs := by
  induction fuel generalizing prev cur with
  | zero => omega
  | succ fuel ih =>
    by_cases h : cur.r * cur.r ≤ p
    · have hstop : cur.r = 0 ∨ cur.r < Nat.sqrt p + 1 :=
        Or.inr ((reconstruct_guard p cur.r).mpr h)
      rw [read, dif_pos hstop, reconstructIterations]
      have hs' : reconstructIteration p (.ofRows true prev cur) =
          .ofRows false prev cur := by
        simp [reconstructIteration, ReconstructionState.ofRows, h]
      rw [hs', reconstructIterations_idle p fuel _ rfl]
      exact ⟨rfl, rfl, rfl⟩
    · have hcont : ¬ (cur.r = 0 ∨ cur.r < Nat.sqrt p + 1) := by
        rintro (he | he)
        · simp [he] at h
        · exact h ((reconstruct_guard p cur.r).mp he)
      rw [readPairs, dif_neg hcont, List.length_cons] at hl
      rw [read, dif_neg hcont, reconstructIterations,
        reconstructIteration_active p prev cur (lt_of_not_ge h) hs]
      exact ih cur (nextRow prev cur) (nextRow_opposite hs) (by omega)

/-- At its fixed loop limit, the reconstruction has cleared its search flag
and retains the exact selected remainder and Bézout coefficient magnitude. -/
theorem reconstructIterations_spec (p b : ℕ) (hb : b ≤ p) :
    let s := reconstructIterations p (2 * p.size + 3) ⟨true, p, b, 0, 1⟩
    s.searching = false ∧
      s.currR = (run p b (Nat.sqrt p + 1)).r ∧
      s.currT = (run p b (Nat.sqrt p + 1)).t.natAbs := by
  exact reconstructIterations_selects p _ ⟨p,1,0⟩ ⟨b,0,1⟩
    (Or.inr ⟨by norm_num, by norm_num⟩) (reconstruct_rounds p b hb).le

/-- The magnitudes retained by the padded reconstruction square to the
original prime whenever the input word contains a root of minus one. -/
theorem reconstructIterations_twoSquares (p : ℕ) (hp : Nat.Prime p) (hp4 : p % 4 = 1)
    (root : ZMod p) (hroot : root ^ 2 = -1) :
    let s := reconstructIterations p (2 * p.size + 3) ⟨true, p, root.val, 0, 1⟩
    s.searching = false ∧ s.currR ^ 2 + s.currT ^ 2 = p := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨hs, hr, ht⟩ := reconstructIterations_spec p root.val (ZMod.val_lt root).le
  refine ⟨hs, ?_⟩
  rw [hr, ht, run_eq_trace _ _ _ (Nat.succ_pos _)
    (Nat.succ_le_of_lt (Nat.sqrt_lt_self hp.one_lt))]
  let row := Euclid.row p root.val (effectiveThueIndex p root.val (Nat.sqrt p + 1))
  change row.r ^ 2 + row.t.natAbs ^ 2 = p
  have hc : (row.r : ℤ) ^ 2 + row.t ^ 2 = p :=
    twoSquaresOfRoot_spec p hp hp4 root hroot
  have ha : (row.t.natAbs : ℤ) ^ 2 = row.t ^ 2 := by
    by_cases h : 0 ≤ row.t
    · rw [show (row.t.natAbs : ℤ) = row.t by omega]
    · rw [show (row.t.natAbs : ℤ) = -row.t by omega]
      ring
  exact_mod_cast (show (row.r : ℤ) ^ 2 + (row.t.natAbs : ℤ) ^ 2 = p from by rw [ha]; exact hc)

end ANT.Ch4.ThresholdEEA

end

@[expose] public section

namespace ANT.Ch4
open ANTLocal

namespace TwoSquaresMachine

open ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (Instr)

namespace Assembly

/-- Basic blocks retain their length so jumps in nested loops are assembled at the
actual instruction address where the block will be embedded. -/
structure Block where
  length : ℕ
  emit : ℕ → List Instr

def empty : Block := ⟨0, fun _ => []⟩
def op (i : Instruction) : Block := ⟨1, fun _ => [.deterministic i]⟩
def seq (a b : Block) : Block :=
  ⟨a.length + b.length, fun pc => a.emit pc ++ b.emit (pc + a.length)⟩
def blocks (xs : List Block) : Block := xs.foldr seq empty

abbrev reg := Operand.direct
abbrev imm := Operand.constant
abbrev ind := Operand.indirect
def ar (o : Arithmetic) (dst : ℕ) (a b : Operand) :=
  op (.arithmetic o a b (.direct dst))
def put (dst : ℕ) (a : Operand) := ar .add dst a (imm 0)
def bump (dst : ℕ) (k : ℤ := 1) := ar .add dst (reg dst) (imm k)
def storeAt (ptr : ℕ) (a : Operand) :=
  op (.arithmetic .add a (imm 0) (.indirect ptr))
def jump (target : ℕ) : Instr := .deterministic (.branch .eq (imm 0) (imm 0) target)

/-- Skip the body when the specified comparison holds. -/
def skipOn (test : Comparison) (a b : Operand) (body : Block) : Block :=
  ⟨1 + body.length, fun pc =>
    .deterministic (.branch test a b (pc + 1 + body.length)) :: body.emit (pc + 1)⟩

/-- Test the exit condition, execute the body, and jump back to the test. -/
def loopUntil (test : Comparison) (a b : Operand) (body : Block) : Block :=
  ⟨body.length + 2, fun pc =>
    .deterministic (.branch test a b (pc + body.length + 2)) ::
      (body.emit (pc + 1) ++ [jump pc])⟩
def up (i : ℕ) (limit : Operand) (body : Block) (start : ℤ := 0) :=
  blocks [put i (imm start), loopUntil .ge (reg i) limit (seq body (bump i))]
def down (i : ℕ) (limit : Operand) (body : Block) :=
  blocks [put i limit, loopUntil .le (reg i) (imm 0) (seq (bump i (-1)) body)]

-- Registers 0–2 are reserved for overlapping input and output moves.
-- The scalar registers below 32 are disjoint from all array-base registers.
abbrev width := 3
abbrev argumentWidth := 4
abbrev span := 5
abbrev accepted := 6
abbrev exponentIndex := 7
abbrev iteration := 8
abbrev searching := 9
abbrev roundLimit := 10
abbrev productIndex := 11
abbrev divisionIndex := 12
abbrev lane := 13
abbrev ord := 14
abbrev xDigit := 15
abbrev yDigit := 16
abbrev value := 17
abbrev carry := 18
abbrev ptr := 19
abbrev inputPtr := 20
abbrev outputPtr := 21
abbrev significant := 22
abbrev outerBit := 23

abbrev modulus := 32
abbrev generator := 33
abbrev power := 34
abbrev base := 35
abbrev pMinusOne := 36
abbrev unitWord := 37
abbrev prevR := 38
abbrev currR := 39
abbrev prevT := 40
abbrev currT := 41
abbrev nextT := 42
abbrev quotient := 43
abbrev residue := 44
abbrev product := 45
abbrev term := 46
abbrev accumulator := 47
abbrev outputBase := 48

def get (dst bank i : ℕ) :=
  blocks [ar .add ptr (reg bank) (reg i), put dst (ind ptr)]
def set (bank i : ℕ) (x : Operand) :=
  blocks [ar .add ptr (reg bank) (reg i), storeAt ptr x]
def clearWord (bank : ℕ) := up lane (reg span) (set bank lane (imm 0))
def copyWord (src dst : ℕ) :=
  up lane (reg span) (blocks [get xDigit src lane, set dst lane (reg xDigit)])

/-- Each column of addition or subtraction reads its two source bits before writing.
This allows the output to alias either input. The last carry is discarded. -/
def combine (subtract : Bool) (a b dst : ℕ) : Block :=
  let column := if subtract then
    blocks [ar .sub value (reg xDigit) (reg yDigit), ar .sub value (reg value) (reg carry),
      put carry (imm 0), skipOn .ge (reg value) (imm 0)
        (blocks [bump value 2, put carry (imm 1)])]
    else blocks [ar .add value (reg xDigit) (reg yDigit), ar .add value (reg value) (reg carry),
      put carry (imm 0), skipOn .lt (reg value) (imm 2)
        (blocks [bump value (-2), put carry (imm 1)])]
  blocks [put carry (imm 0), up lane (reg span) (blocks
    [get xDigit a lane, get yDigit b lane, column, set dst lane (reg value)])]

def shiftOne (a : ℕ) (low : Operand) :=
  blocks [put carry low, up lane (reg span) (blocks
    [get xDigit a lane, set a lane (reg carry), put carry (reg xDigit)])]

def compareWords (a b : ℕ) :=
  blocks [put ord (imm 0), up lane (reg span) (blocks
    [get xDigit a lane, get yDigit b lane, skipOn .eq (reg xDigit) (reg yDigit)
      (ar .sub ord (reg xDigit) (reg yDigit))])]

/-- Shift-and-add multiplication, with 2*w+2 columns for products of w-bit operands. -/
def multiply (a b dst : ℕ) :=
  blocks [clearWord accumulator, copyWord a term, up productIndex (reg span)
    (blocks [get outerBit b productIndex, skipOn .eq (reg outerBit) (imm 0)
      (combine false accumulator term accumulator), shiftOne term (imm 0)]),
    copyWord accumulator dst]

/-- Restoring binary long division, from the most significant column to the least. -/
def divide (numerator divisor : ℕ) :=
  blocks [clearWord quotient, clearWord residue, down divisionIndex (reg span)
    (blocks [get outerBit numerator divisionIndex, shiftOne residue (reg outerBit),
      compareWords residue divisor,
      skipOn .lt (reg ord) (imm 0)
        (blocks [combine true residue divisor residue, set quotient divisionIndex (imm 1)])])]

def mulReduce (a b dst : ℕ) :=
  blocks [multiply a b product, divide product modulus, copyWord residue dst]

/-- Move the encoded input rightwards before using its low addresses as registers. -/
def setup (random : Bool) : Block :=
  blocks [if random then ar .add 1 (reg 2) (imm 2) else
      blocks [ar .add 0 (reg 2) (imm 4), ar .add 1 (reg 2) (ind 0), bump 1 4],
    ar .add 0 (reg 1) (imm 256),
    loopUntil .lt (reg 1) (imm 2) (blocks [storeAt 0 (ind 1), bump 0 (-1), bump 1 (-1)]),
    put width (reg 258), ar .mul span (reg width) (imm 2), bump span 2,
    ar .add roundLimit (reg span) (imm 1),
    blocks ((List.range (outputBase - modulus + 1)).map fun j =>
      blocks [ar .mul (modulus+j) (reg span) (imm (j+1)),
        bump (modulus+j) 300]),
    clearWord modulus, put inputPtr (imm 259),
    up lane (reg width) (blocks [set modulus lane (ind inputPtr), bump inputPtr]),
    clearWord unitWord, storeAt unitWord (imm 1), combine true modulus unitWord pMinusOne,
    clearWord generator,
    if random then empty else blocks [
      ar .add inputPtr (reg width) (imm 260), put argumentWidth (ind inputPtr), bump inputPtr,
      up lane (reg argumentWidth) (blocks [set generator lane (ind inputPtr), bump inputPtr])]]

/-- Exponent bits 2,3,... of p are the little-endian digits of floor(p/4). -/
def candidate : Block :=
  blocks [copyWord generator base, copyWord unitWord power,
    up exponentIndex (reg width) (blocks
      [get outerBit modulus exponentIndex, skipOn .eq (reg outerBit) (imm 0)
        (mulReduce power base power), mulReduce base base base]) 2,
    mulReduce power power product, compareWords product pMinusOne,
    put accepted (imm 0), skipOn .ne (reg ord) (imm 0) (put accepted (imm 1))]

/-- The remainders use Euclidean division. Since the two adjacent Bézout
coefficients alternate in sign, their magnitudes update by addition. -/
def reconstruct : Block :=
  blocks [copyWord modulus prevR, copyWord power currR, clearWord prevT, copyWord unitWord currT,
    put searching (imm 1), up iteration (reg roundLimit)
      (skipOn .eq (reg searching) (imm 0) (blocks [
        multiply currR currR product, compareWords product modulus,
        skipOn .gt (reg ord) (imm 0) (put searching (imm 0)),
        skipOn .eq (reg searching) (imm 0) (blocks [
          divide prevR currR, copyWord currR prevR, copyWord residue currR,
          multiply quotient currT product, combine false prevT product nextT,
          copyWord currT prevT, copyWord nextT currT])]))]

def appendCell (a : Operand) := blocks [storeAt outputPtr a, bump outputPtr]
def appendNumber (bank : ℕ) :=
  blocks [put significant (imm 1), up lane (reg span) (blocks [get xDigit bank lane,
    skipOn .eq (reg xDigit) (imm 0) (ar .add significant (reg lane) (imm 1))]),
    appendCell (imm 0), appendCell (reg significant),
    up lane (reg significant) (blocks [get xDigit bank lane, appendCell (reg xDigit)])]

def encodeSuccess (random : Bool) :=
  blocks [put outputPtr (reg outputBase),
    appendCell (imm (if random then 2 else 3)),
    if random then empty else blocks [appendCell (imm 0), appendCell (imm 1), appendCell (imm 1)],
    appendNumber currR, appendNumber currT,
    ar .sub 2 (reg outputPtr) (reg outputBase),
    ar .add 0 (reg outputBase) (imm 3), put 1 (imm 3),
    loopUntil .ge (reg 1) (reg 2) (blocks [storeAt 1 (ind 0), bump 0, bump 1]),
    ar .sub 0 (reg 0) (reg 2), ar .add 1 (reg 0) (imm 1),
    ar .add 2 (reg 0) (imm 2), put 1 (ind 1), put 2 (ind 2), put 0 (ind 0)]

def rejectOutput := blocks [put 0 (imm 1), put 1 (imm 0), put 2 (imm 1), put 3 (imm 0)]

end Assembly
open Assembly

/-- The finite deterministic program takes serialized [p,gamma]. On acceptance it
writes [1,r,|t|], and on rejection it writes [0]. -/
def attemptProgram : Program :=
  RandomIntRAM.deterministicCode ((blocks [setup false, candidate,
    skipOn .ne (reg accepted) (imm 0) (seq rejectOutput (op .halt)),
    reconstruct, encodeSuccess false, op .halt]).emit 0)

/-- From [p], draw w fair bits, discard zero and out-of-range words, and retry
until the candidate-square test succeeds. All arithmetic is on binary arrays. -/
def randomizedProgram : RandomIntRAM.Program :=
  let draw := up lane (reg width) (blocks [ar .add ptr (reg generator) (reg lane),
    ⟨1, fun _ => [.bit (.indirect ptr)]⟩])
  let trial := blocks [draw, compareWords generator modulus,
    skipOn .ge (reg ord) (imm 0) (blocks [compareWords generator unitWord,
      skipOn .lt (reg ord) (imm 0) candidate])]
  (blocks [setup true, put accepted (imm 0), loopUntil .ne (reg accepted) (imm 0) trial,
    reconstruct, encodeSuccess true, op .halt]).emit 0

end TwoSquaresMachine
namespace TwoSquaresMachine.Timing

open ANTLocal.IntRAM Assembly
open ANTLocal.RandomIntRAM (deterministicCode)

/-- A relocatable block occurs at the given program counter in the surrounding
deterministic program. All fetches use the same default as IntRAM.step. -/
def Occurs (P : Program) (pc : ℕ) (b : Block) : Prop :=
  ∀ i : Fin b.length,
    P.getD (pc+i.val) .halt = (deterministicCode (b.emit pc)).getD i.val .halt

private theorem run_append {P : Program} {s t u : State} {m n : ℕ}
    (h : run P s m = some t) (k : run P t n = some u) : run P s (m+n) = some u := by
  have comp (n : ℕ) : run P s (m+n) = run P t n := by
    induction n with
    | zero => exact h
    | succ n ih => simp [run, ih]
  rw [comp, k]

private theorem tick_run {P : Program} {s u : State} (h : step P s = some u) :
    run P s 1 = some u := h

/-- Count a fixed-cost loop by its progress invariant at the actual test address.
Each iteration must execute to the next instance of the invariant. -/
theorem countedLoop {P : Program} {s : State} {test start cost stop : ℕ}
    (Inv : ℕ → Memory → Prop)
    (init : ∃ m, run P s start = some ⟨test,m⟩ ∧ Inv 0 m)
    (cycle : ∀ j < stop, ∀ m, Inv j m →
      ∃ m', run P ⟨test,m⟩ cost = some ⟨test,m'⟩ ∧ Inv (j+1) m') :
    ∀ j ≤ stop, ∃ m, run P s (start + cost*j) = some ⟨test,m⟩ ∧ Inv j m := by
  intro j hj
  induction j with
  | zero => simpa using init
  | succ j ih =>
    obtain ⟨m,reach,hm⟩ := ih (by omega)
    obtain ⟨m',round,hm'⟩ := cycle j (by omega) m hm
    exact ⟨m',by simpa [Nat.mul_succ, Nat.add_assoc] using run_append reach round,hm'⟩

private def shiftCode (pc bank : ℕ) (low : Operand) : Program :=
  [.arithmetic .add low (imm 0) (.direct carry),
   .arithmetic .add (imm 0) (imm 0) (.direct lane),
   .branch .ge (reg lane) (reg span) (pc+10),
   .arithmetic .add (reg bank) (reg lane) (.direct ptr),
   .arithmetic .add (ind ptr) (imm 0) (.direct xDigit),
   .arithmetic .add (reg bank) (reg lane) (.direct ptr),
   .arithmetic .add (reg carry) (imm 0) (.indirect ptr),
   .arithmetic .add (reg xDigit) (imm 0) (.direct carry),
   .arithmetic .add (reg lane) (imm 1) (.direct lane),
   .branch .eq (imm 0) (imm 0) (pc+2)]

private theorem shiftCode_eq (pc bank : ℕ) (low : Operand) :
    deterministicCode ((shiftOne bank low).emit pc) = shiftCode pc bank low := rfl

private structure ShiftInv (orig : Memory) (base bank w : ℕ) (low : ℤ) (j : ℕ) (m : Memory) :
    Prop where
  bankReg : m bank = (base : ℤ)
  spanReg : m span = (w : ℤ)
  laneReg : m lane = (j : ℤ)
  carryReg : m carry = if j=0 then low else orig (base+(j-1))
  digits : ∀ k < w, m (base+k) =
    if k<j then (if k=0 then low else orig (base+(k-1))) else orig (base+k)

set_option maxHeartbeats 650000 in
private theorem shiftCycle {P : Program} {pc bank base w : ℕ} {low : Operand} {v : ℤ}
    {orig m : Memory} (loc : Occurs P pc (shiftOne bank low)) (hb : 32 ≤ bank)
    (hbase : bank < base) {j : ℕ} (hj : j < w)
    (h : ShiftInv orig base bank w v j m) :
    ∃ m', run P ⟨pc+2,m⟩ 8 = some ⟨pc+2,m'⟩ ∧ ShiftInv orig base bank w v (j+1) m' := by
  have fetch (i : Fin 10) : P.getD (pc+i.val) .halt = (shiftCode pc bank low).getD i .halt :=
    loc i
  have positive : 0 ≤ (base : ℤ) + j := by positivity
  have indexNat : ((base : ℤ) + j).toNat = base+j := by omega
  let a := base+j
  let m1 := Function.update m ptr (a : ℤ)
  let m2 := Function.update m1 xDigit (m a)
  let m3 := Function.update m2 ptr (a : ℤ)
  let m4 := Function.update m3 a (m carry)
  let m5 := Function.update m4 carry (m a)
  let m6 := Function.update m5 lane (Int.ofNat (j+1))
  have runner {t : ℕ} {s u z : State} (r : run P s t = some u)
      (k : step P u = some z) : run P s (t+1) = some z := by simp [run,r,k]
  have s0 : run P ⟨pc+2,m⟩ 0 = some ⟨pc+2,m⟩ := rfl
  have s1 : run P ⟨pc+2,m⟩ 1 = some ⟨pc+3,m⟩ := by
    apply runner s0
    unfold step
    rw [show P.getD (pc+2) .halt = .branch .ge (reg lane) (reg span) (pc+10) from fetch 2]
    simp [
      IntRAM.read,comparison,h.laneReg,h.spanReg,show ¬ (w : ℤ) ≤ j by exact_mod_cast hj.not_ge]
  have s2 : run P ⟨pc+2,m⟩ 2 = some ⟨pc+4,m1⟩ := by
    apply runner s1
    unfold step
    rw [show P.getD (pc+3) .halt = .arithmetic .add (reg bank) (reg lane) (.direct ptr) from fetch 3]
    simp [
      IntRAM.read,arithmetic,address,h.bankReg,h.laneReg,m1,a]
  have s3 : run P ⟨pc+2,m⟩ 3 = some ⟨pc+5,m2⟩ := by
    apply runner s2
    unfold step
    rw [show P.getD (pc+4) .halt = .arithmetic .add (ind ptr) (imm 0) (.direct xDigit) from fetch 4]
    simp (disch := omega) [
      IntRAM.read,arithmetic,address,m2,m1,Function.update_apply,a,ptr,positive,indexNat]
  have s4 : run P ⟨pc+2,m⟩ 4 = some ⟨pc+6,m3⟩ := by
    apply runner s3
    unfold step
    rw [show P.getD (pc+5) .halt = .arithmetic .add (reg bank) (reg lane) (.direct ptr) from fetch 5]
    simp (disch := omega) [
      IntRAM.read,arithmetic,address,m3,m2,m1,Function.update_apply,ptr,lane,xDigit,
      h.bankReg,h.laneReg,a]
  have s5 : run P ⟨pc+2,m⟩ 5 = some ⟨pc+7,m4⟩ := by
    apply runner s4
    unfold step
    rw [show P.getD (pc+6) .halt = .arithmetic .add (reg carry) (imm 0) (.indirect ptr) from fetch 6]
    simp (disch := omega) [
      IntRAM.read,arithmetic,address,m4,m3,m2,m1,Function.update_apply,ptr,xDigit,carry,a,
      positive,indexNat]
  have s6 : run P ⟨pc+2,m⟩ 6 = some ⟨pc+8,m5⟩ := by
    apply runner s5
    unfold step
    rw [show P.getD (pc+7) .halt = .arithmetic .add (reg xDigit) (imm 0) (.direct carry) from fetch 7]
    simp (disch := omega) [
      IntRAM.read,arithmetic,address,m5,m4,m3,m2,m1,Function.update_apply,ptr,xDigit,carry,a]
  have s7 : run P ⟨pc+2,m⟩ 7 = some ⟨pc+9,m6⟩ := by
    apply runner s6
    unfold step
    rw [show P.getD (pc+8) .halt = .arithmetic .add (reg lane) (imm 1) (.direct lane) from fetch 8]
    simp (disch := omega) [
      IntRAM.read,arithmetic,address,m6,m5,m4,m3,m2,m1,Function.update_apply,
      ptr,xDigit,carry,lane,a,h.laneReg]
  have s8 : run P ⟨pc+2,m⟩ 8 = some ⟨pc+2,m6⟩ := by
    apply runner s7
    unfold step
    rw [show P.getD (pc+9) .halt = .branch .eq (imm 0) (imm 0) (pc+2) from fetch 9]
    simp [IntRAM.read,comparison]
  refine ⟨m6,s8,?_⟩
  have old : m a = orig a := by simpa [a] using h.digits j hj
  constructor
  · simpa (disch := omega) [m6,m5,m4,m3,m2,m1,a,lane,carry,xDigit,ptr,
      Function.update_apply] using h.bankReg
  · simpa (disch := omega) [m6,m5,m4,m3,m2,m1,a,lane,carry,xDigit,ptr,span,
      Function.update_apply] using h.spanReg
  · simp [m6]
  · simp (disch := omega) [m6,m5,a,Function.update_apply,lane,carry,old]
  · intro k hk
    by_cases eq : k=j
    · subst k
      simpa (disch := omega) [m6,m5,m4,a,lane,carry,Function.update_apply]
        using h.carryReg
    · have ne : base+k ≠ a := by dsimp [a]; omega
      have cmp : k < j+1 ↔ k<j := by omega
      simpa (disch := omega) [m6,m5,m4,m3,m2,m1,Function.update_apply,
        ptr,xDigit,carry,lane,ne,cmp] using h.digits k hk


/-- A full-width shift on the real RAM takes exactly eight steps per position and
three fixed steps. The result is valid for arbitrary stored integers. Position zero
receives the supplied low digit and each higher position receives its predecessor. -/
theorem shiftOne_run (P : Program) (pc bank base w : ℕ) (low : Operand) (m : Memory) (v : ℤ)
    (loc : Occurs P pc (shiftOne bank low)) (hb : 32 ≤ bank) (hbase : bank < base)
    (hr : m bank = (base : ℤ)) (hw : m span = (w : ℤ)) (hv : IntRAM.read m low = some v) :
    ∃ m', run P ⟨pc,m⟩ (3+8*w) = some ⟨pc+10,m'⟩ ∧
      m' lane = (w : ℤ) ∧ m' carry = (if w=0 then v else m (base+(w-1))) ∧
      ∀ k < w, m' (base+k) = if k=0 then v else m (base+(k-1)) := by
  have fetch (i : Fin 10) : P.getD (pc+i.val) .halt = (shiftCode pc bank low).getD i .halt :=
    loc i
  let n := Function.update m carry v
  let n' := Function.update n lane 0
  have r1 : run P ⟨pc,m⟩ 1 = some ⟨pc+1,n⟩ := by
    apply tick_run
    unfold step
    rw [show P.getD pc .halt = .arithmetic .add low (imm 0) (.direct carry) from fetch 0]
    simp only [hv]
    simp [IntRAM.read,arithmetic,address,n]
  have r2 : run P ⟨pc,m⟩ 2 = some ⟨pc+2,n'⟩ := by
    change (run P ⟨pc,m⟩ 1).bind (step P) = _
    rw [r1]
    change step P ⟨pc+1,n⟩ = _
    unfold step
    rw [show P.getD (pc+1) .halt = .arithmetic .add (imm 0) (imm 0) (.direct lane) from fetch 1]
    simp [
      IntRAM.read,arithmetic,address,n']
  have start : ShiftInv m base bank w v 0 n' := by
    constructor
    · simpa (disch := omega) [n',n,Function.update_apply,carry,lane] using hr
    · simpa [n',n,Function.update_apply,carry,lane,span] using hw
    · simp [n']
    · simp [n',n,Function.update_apply,carry,lane]
    · intro k _
      simp (disch := omega) [n',n,Function.update_apply,carry,lane]
  obtain ⟨out,reach,hout⟩ := countedLoop (ShiftInv m base bank w v)
    ⟨n',r2,start⟩ (fun _ hj _ hi => shiftCycle loc hb hbase hj hi) w le_rfl
  have quit : step P ⟨pc+2,out⟩ = some ⟨pc+10,out⟩ := by
    unfold step
    rw [show P.getD (pc+2) .halt = .branch .ge (reg lane) (reg span) (pc+10) from fetch 2]
    simp [IntRAM.read,comparison,
      hout.spanReg,hout.laneReg]
  refine ⟨out,?_,hout.laneReg,hout.carryReg,?_⟩
  · simpa only [show 2+8*w+1 = 3+8*w by omega] using run_append reach (tick_run quit)
  · intro k hk
    simpa [hk] using hout.digits k hk


/-- In the complete deterministic trial, address 158 starts the multiplication
array shift and address 195 starts the restoring division array shift. -/
theorem attempt_shift_locations :
    Occurs attemptProgram 158 (shiftOne term (imm 0)) ∧
    Occurs attemptProgram 195 (shiftOne residue (reg outerBit)) := by
  constructor <;> intro i <;> change Fin 10 at i <;> fin_cases i <;> rfl

/-- The shift in the actual multiplication and the shift in the following restoring
division both have the same clock for all digit patterns, including zero columns. -/
theorem attempt_shift_runs (m : Memory) (base w : ℕ) (hb : outputBase < base)
    (hw : m span = (w : ℤ)) :
    (m term = (base : ℤ) →
      ∃ out, run attemptProgram ⟨158,m⟩ (3+8*w) = some ⟨168,out⟩ ∧
        ∀ k < w, out (base+k) = if k=0 then 0 else m (base+(k-1))) ∧
    (m residue = (base : ℤ) →
      ∃ out, run attemptProgram ⟨195,m⟩ (3+8*w) = some ⟨205,out⟩ ∧
        ∀ k < w, out (base+k) = if k=0 then m outerBit else m (base+(k-1))) := by
  constructor
  · intro h
    obtain ⟨out,r,_,_,ho⟩ := shiftOne_run _ _ _ _ _ _ m 0 attempt_shift_locations.1
      (by decide) (by change 48 < base at hb; change 46 < base; omega) h hw rfl
    exact ⟨out,r,ho⟩
  · intro h
    obtain ⟨out,r,_,_,ho⟩ := shiftOne_run _ _ _ _ _ _ m (m outerBit) attempt_shift_locations.2
      (by decide) (by change 48 < base at hb; change 44 < base; omega) h hw rfl
    exact ⟨out,r,ho⟩

end TwoSquaresMachine.Timing
namespace TwoSquaresMachine.Timing

open ANTLocal.IntRAM Assembly

/-- Number of positions below the cutoff at which the two RAM arrays differ. -/
def differingColumns (m : Memory) (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => differingColumns m a b k + if m (a+k) = m (b+k) then 0 else 1

/-- Difference of the highest pair of unequal digits below the cutoff. -/
def highestDifference (m : Memory) (a b : ℕ) : ℕ → ℤ
  | 0 => 0
  | k+1 => if m (a+k) = m (b+k) then highestDifference m a b k else m (a+k) - m (b+k)

private structure CompareInv (orig : Memory) (a b w j : ℕ) (m : Memory) : Prop where
  data : ∀ k, 32 ≤ k → m k = orig k
  spanReg : m span = (w : ℤ)
  laneReg : m lane = (j : ℤ)
  order : m ord = highestDifference orig a b j

private def compareCode (pc ar br : ℕ) : Program :=
  [.arithmetic .add (imm 0) (imm 0) (.direct ord),
   .arithmetic .add (imm 0) (imm 0) (.direct lane),
   .branch .ge (reg lane) (reg span) (pc+11),
   .arithmetic .add (reg ar) (reg lane) (.direct ptr),
   .arithmetic .add (ind ptr) (imm 0) (.direct xDigit),
   .arithmetic .add (reg br) (reg lane) (.direct ptr),
   .arithmetic .add (ind ptr) (imm 0) (.direct yDigit),
   .branch .eq (reg xDigit) (reg yDigit) (pc+9),
   .arithmetic .sub (reg xDigit) (reg yDigit) (.direct ord),
   .arithmetic .add (reg lane) (imm 1) (.direct lane),
   .branch .eq (imm 0) (imm 0) (pc+2)]

private theorem compareCycle {P : Program} {pc ar br a b w j : ℕ} {orig m : Memory}
    (loc : Occurs P pc (compareWords ar br)) (ha : 32 ≤ ar) (hb : 32 ≤ br)
    (aa : 32 ≤ a) (bb : 32 ≤ b) (baseA : orig ar = (a : ℤ)) (baseB : orig br = (b : ℤ))
    (hi : j < w) (inv : CompareInv orig a b w j m) :
    let delta := if orig (a+j) = orig (b+j) then 0 else 1
    ∃ out, run P ⟨pc+2,m⟩ (8+delta) = some ⟨pc+2,out⟩ ∧ CompareInv orig a b w (j+1) out := by
  have fetch (i : Fin 11) : P.getD (pc+i.val) .halt = (compareCode pc ar br).getD i .halt := loc i
  let x := orig (a+j)
  let y := orig (b+j)
  let d : ℕ := if x=y then 0 else 1
  let m1 := Function.update m ptr (↑(a+j) : ℤ)
  let m2 := Function.update m1 xDigit x
  let m3 := Function.update m2 ptr (↑(b+j) : ℤ)
  let m4 := Function.update m3 yDigit y
  let m5 := if x=y then m4 else Function.update m4 ord (x-y)
  let m6 := Function.update m5 lane (Int.ofNat (j+1))
  have A : m ar = (a : ℤ) := (inv.data _ ha).trans baseA
  have B : m br = (b : ℤ) := (inv.data _ hb).trans baseB
  have X : m (a+j) = x := inv.data _ (by omega)
  have Y : m (b+j) = y := inv.data _ (by omega)
  have na : 0 ≤ (a : ℤ)+j := by positivity
  have nb : 0 ≤ (b : ℤ)+j := by positivity
  have ia : ((a : ℤ)+j).toNat = a+j := by omega
  have ib : ((b : ℤ)+j).toNat = b+j := by omega
  have advance {t : ℕ} {s u : State} (r : run P ⟨pc+2,m⟩ t = some s)
      (k : step P s = some u) : run P ⟨pc+2,m⟩ (t+1) = some u := by simp [run,r,k]
  have r0 : run P ⟨pc+2,m⟩ 0 = some ⟨pc+2,m⟩ := rfl
  have r1 : run P ⟨pc+2,m⟩ 1 = some ⟨pc+3,m⟩ := by
    apply advance r0
    unfold step
    rw [show P.getD (pc+2) .halt =
      .branch .ge (reg lane) (reg span) (pc+11) from fetch 2]
    simp (disch := omega) [IntRAM.read,comparison,inv.laneReg,inv.spanReg,show ¬(w:ℤ)≤j by exact_mod_cast hi.not_ge]
  have r2 : run P ⟨pc+2,m⟩ 2 = some ⟨pc+4,m1⟩ := by
    apply advance r1
    unfold step
    rw [show P.getD (pc+3) .halt =
      .arithmetic .add (reg ar) (reg lane) (.direct ptr) from fetch 3]
    simp (disch := omega) [IntRAM.read,arithmetic,address,A,inv.laneReg,m1]
  have r3 : run P ⟨pc+2,m⟩ 3 = some ⟨pc+5,m2⟩ := by
    apply advance r2
    unfold step
    rw [show P.getD (pc+4) .halt =
      .arithmetic .add (ind ptr) (imm 0) (.direct xDigit) from fetch 4]
    simp (disch := omega) [IntRAM.read,arithmetic,address,m2,m1,ptr,na,ia,X]
  have r4 : run P ⟨pc+2,m⟩ 4 = some ⟨pc+6,m3⟩ := by
    apply advance r3
    unfold step
    rw [show P.getD (pc+5) .halt =
      .arithmetic .add (reg br) (reg lane) (.direct ptr) from fetch 5]
    simp (disch := omega) [IntRAM.read,arithmetic,address,m3,m2,m1,ptr,xDigit,lane,B,inv.laneReg,Function.update_apply]
  have r5 : run P ⟨pc+2,m⟩ 5 = some ⟨pc+7,m4⟩ := by
    apply advance r4
    unfold step
    rw [show P.getD (pc+6) .halt =
      .arithmetic .add (ind ptr) (imm 0) (.direct yDigit) from fetch 6]
    simp (disch := omega) [IntRAM.read,arithmetic,address,m4,m3,m2,m1,ptr,xDigit,nb,ib,Y,Function.update_apply]
  have xa : m4 xDigit = x := by simp [m4,m3,m2,yDigit,xDigit,ptr]
  have yb : m4 yDigit = y := by simp [m4]
  have branch : step P ⟨pc+7,m4⟩ = some ⟨if x=y then pc+9 else pc+8,m4⟩ := by
    unfold step
    rw [show P.getD (pc+7) .halt = .branch .eq (reg xDigit) (reg yDigit) (pc+9) from fetch 7]
    simp [IntRAM.read,comparison,xa,yb]
  have r6 : run P ⟨pc+2,m⟩ (6+d) = some ⟨pc+9,m5⟩ := by
    by_cases hxy : x=y
    · simpa [d,m5,hxy] using advance r5 branch
    · have reach : run P ⟨pc+2,m⟩ 6 = some ⟨pc+8,m4⟩ := by simpa [hxy] using advance r5 branch
      have sub : step P ⟨pc+8,m4⟩ = some ⟨pc+9,Function.update m4 ord (x-y)⟩ := by
        unfold step
        rw [show P.getD (pc+8) .halt =
          .arithmetic .sub (reg xDigit) (reg yDigit) (.direct ord) from fetch 8]
        simp [IntRAM.read,arithmetic,address,xa,yb]
      simpa [d,m5,hxy] using advance reach sub
  have lane5 : m5 lane = (j : ℤ) := by
    by_cases eq : x=y <;> simp [m5,eq,m4,m3,m2,m1,ord,lane,ptr,xDigit,yDigit,inv.laneReg]
  have r7 : run P ⟨pc+2,m⟩ ((6+d)+1) = some ⟨pc+10,m6⟩ := by
    apply advance r6
    unfold step
    rw [show P.getD (pc+9) .halt =
      .arithmetic .add (reg lane) (imm 1) (.direct lane) from fetch 9]
    simp [IntRAM.read,arithmetic,address,lane5,m6]
  have r8 : run P ⟨pc+2,m⟩ (((6+d)+1)+1) = some ⟨pc+2,m6⟩ := by
    apply advance r7
    unfold step
    rw [show P.getD (pc+10) .halt = .branch .eq (imm 0) (imm 0) (pc+2) from fetch 10]
    simp [IntRAM.read,comparison]
  change ∃ out, run P ⟨pc+2,m⟩ (8+d) = _ ∧ _
  refine ⟨m6,by rwa [show 8+d=6+d+1+1 by omega],?_⟩
  constructor
  · intro k hk
    by_cases eq : x=y <;> simpa (disch := omega) [m6,m5,eq,m4,m3,m2,m1,
      lane,ord,ptr,xDigit,yDigit,Function.update_apply] using inv.data k hk
  · by_cases eq : x=y <;> simpa [m6,m5,eq,m4,m3,m2,m1,span,
      lane,ord,ptr,xDigit,yDigit,Function.update_apply] using inv.spanReg
  · simp [m6]
  · change m6 ord = if x=y then highestDifference orig a b j else x-y
    by_cases eq : x=y <;> simp [m6,m5,eq,m4,m3,m2,m1,
      lane,ord,ptr,xDigit,yDigit,Function.update_apply,inv.order]

/-- Actual instruction count and resulting comparison register for the full
array comparison. A differing column incurs exactly one extra subtraction. -/
theorem compareWords_run (P : Program) (pc ar br a b w : ℕ) (m : Memory)
    (loc : Occurs P pc (compareWords ar br)) (ha : 32 ≤ ar) (hb : 32 ≤ br)
    (aa : 32 ≤ a) (bb : 32 ≤ b) (baseA : m ar = (a : ℤ)) (baseB : m br = (b : ℤ))
    (hw : m span = (w : ℤ)) :
    ∃ out, run P ⟨pc,m⟩ (3+8*w+differingColumns m a b w) = some ⟨pc+11,out⟩ ∧
      out ord = highestDifference m a b w ∧ (∀ k, 32 ≤ k → out k = m k) ∧
      3+8*w+differingColumns m a b w ≤ 3+9*w := by
  have fetch (i : Fin 11) : P.getD (pc+i.val) .halt = (compareCode pc ar br).getD i .halt := loc i
  let n := Function.update m ord 0
  let n' := Function.update n lane 0
  have r1 : run P ⟨pc,m⟩ 1 = some ⟨pc+1,n⟩ := by
    apply tick_run
    unfold step
    rw [show P.getD pc .halt =
      .arithmetic .add (imm 0) (imm 0) (.direct ord) from fetch 0]
    simp [IntRAM.read,arithmetic,address,n]
  have r2 : run P ⟨pc,m⟩ 2 = some ⟨pc+2,n'⟩ := by
    rw [run,r1]; change step P ⟨pc+1,n⟩ = _
    unfold step
    rw [show P.getD (pc+1) .halt =
      .arithmetic .add (imm 0) (imm 0) (.direct lane) from fetch 1]
    simp [IntRAM.read,arithmetic,address,n']
  have stages (j : ℕ) (hj : j ≤ w) :
      ∃ out, run P ⟨pc,m⟩ (2+8*j+differingColumns m a b j) = some ⟨pc+2,out⟩ ∧
        CompareInv m a b w j out := by
    induction j with
    | zero =>
      refine ⟨n',r2,?_⟩
      constructor
      · intro k hk
        simp (disch := omega) [n',n,lane,ord,Function.update_apply]
      · simpa [n',n,lane,ord,span,Function.update_apply] using hw
      · simp [n']
      · simp [n',n,lane,ord,highestDifference]
    | succ j ih =>
      obtain ⟨u,r,h⟩ := ih (by omega)
      obtain ⟨v,s,next⟩ := compareCycle loc ha hb aa bb baseA baseB (by omega : j<w) h
      refine ⟨v,?_,next⟩
      have t : 2+8*(j+1)+differingColumns m a b (j+1) =
          (2+8*j+differingColumns m a b j)+(8+(if m (a+j)=m (b+j) then 0 else 1)) := by
        simp only [differingColumns]
        omega
      rw [t]
      exact run_append r s
  obtain ⟨u,r,h⟩ := stages w le_rfl
  have exit : step P ⟨pc+2,u⟩ = some ⟨pc+11,u⟩ := by
    unfold step
    rw [show P.getD (pc+2) .halt =
      .branch .ge (reg lane) (reg span) (pc+11) from fetch 2]
    simp [IntRAM.read,comparison,h.laneReg,h.spanReg]
  refine ⟨u,?_,h.order,h.data,?_⟩
  · rw [show 3+8*w+differingColumns m a b w = (2+8*w+differingColumns m a b w)+1 by omega]
    exact run_append r (tick_run exit)
  · have bound (j : ℕ) : differingColumns m a b j ≤ j := by
      induction j with
      | zero => rfl
      | succ j ih =>
        simp only [differingColumns]
        split <;> omega
    have := bound w
    omega


/-- Positional value of the first n little-endian RAM cells of a word. -/
def wordValue (m : Memory) (a : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => wordValue m a n + 2^n*m (a+n)

private theorem wordValue_bounds (m : Memory) (a n : ℕ)
    (bits : ∀ i < n, m (a+i) = 0 ∨ m (a+i) = 1) :
    0 ≤ wordValue m a n ∧ wordValue m a n < 2^n := by
  induction n with
  | zero => simp [wordValue]
  | succ n ih =>
    have tail := ih (fun i h => bits i (by omega))
    rcases bits n (by omega) with z|z <;> simp [wordValue,z,pow_succ] <;> omega

/-- For binary RAM cells, the sign and zero test of the comparison register are
the ordinary order and equality on the integer values of the entire words. -/
theorem highestDifference_spec (m : Memory) (a b n : ℕ)
    (A : ∀ i < n, m (a+i) = 0 ∨ m (a+i) = 1)
    (B : ∀ i < n, m (b+i) = 0 ∨ m (b+i) = 1) :
    (highestDifference m a b n < 0 ↔ wordValue m a n < wordValue m b n) ∧
    (highestDifference m a b n = 0 ↔ wordValue m a n = wordValue m b n) := by
  induction n with
  | zero => simp [highestDifference,wordValue]
  | succ n ih =>
    have Ap := fun i (h : i < n) => A i (by omega)
    have Bp := fun i (h : i < n) => B i (by omega)
    obtain ⟨il,ie⟩ := ih Ap Bp
    obtain ⟨al,au⟩ := wordValue_bounds m a n Ap
    obtain ⟨bl,bu⟩ := wordValue_bounds m b n Bp
    rcases A n (by omega) with v|v <;> rcases B n (by omega) with z|z <;>
      simp [highestDifference,wordValue,v,z,il,ie] <;> omega

/-- In the first restoring division of the complete trial, this is the actual
comparison between the current remainder and the modulus. -/
theorem division_compare_run (m : Memory) (a b w : ℕ) (aa : 32 ≤ a) (bb : 32 ≤ b)
    (ra : m residue = (a : ℤ)) (rb : m modulus = (b : ℤ)) (hw : m span = (w : ℤ))
    (A : ∀ i < w, m (a+i) = 0 ∨ m (a+i) = 1)
    (B : ∀ i < w, m (b+i) = 0 ∨ m (b+i) = 1) :
    ∃ out, run attemptProgram ⟨205,m⟩ (3+8*w+differingColumns m a b w) = some ⟨216,out⟩ ∧
      (out ord < 0 ↔ wordValue m a w < wordValue m b w) ∧
      (out ord = 0 ↔ wordValue m a w = wordValue m b w) ∧
      3+8*w+differingColumns m a b w ≤ 3+9*w := by
  have loc : Occurs attemptProgram 205 (compareWords residue modulus) := by
    intro i
    change Fin 11 at i
    fin_cases i <;> rfl
  obtain ⟨out,r,o,_,t⟩ := compareWords_run _ _ _ _ _ _ _ m loc (by decide) (by decide)
    aa bb ra rb hw
  exact ⟨out,r,by rw [o]; exact (highestDifference_spec m a b w A B).1,
    by rw [o]; exact (highestDifference_spec m a b w A B).2,t⟩

end TwoSquaresMachine.Timing
namespace TwoSquaresMachine.Timing

open ANTLocal.IntRAM Assembly

/-- Every successful deterministic projection step is a genuine deterministic
instruction of the random program. A fair-bit or oracle instruction projects to HALT. -/
private theorem randomStep_of_projection (P : RandomIntRAM.Program) (s u : State) (t : ℕ)
    (h : step (RandomIntRAM.deterministicCode P) s = some u) :
    RandomIntRAM.step P RandomIntRAM.noOracles ⟨s,.running,t⟩ =
      PMF.pure ⟨u,.running,t+1⟩ := by
  have get : (RandomIntRAM.deterministicCode P).getD s.pc .halt =
      (match P.getD s.pc (.deterministic .halt) with
       | .deterministic i => i | _ => .halt) := by
    simp only [RandomIntRAM.deterministicCode,List.getD_eq_getElem?_getD,List.getElem?_map]
    cases P[s.pc]? with
    | none => rfl
    | some i => cases i <;> rfl
  have impossible (hh : (RandomIntRAM.deterministicCode P).getD s.pc .halt = .halt) : False := by
    unfold step at h
    rw [hh] at h
    cases h
  cases fetched : P.getD s.pc (.deterministic .halt) with
  | bit _ => exact (impossible (by rw [get,fetched])).elim
  | oracle k a b c => exact (impossible (by rw [get,fetched])).elim
  | deterministic ins =>
    cases ins with
    | halt => exact (impossible (by rw [get,fetched])).elim
    | arithmetic op a b dst =>
      rw [List.getD_eq_getElem?_getD] at fetched
      simp [RandomIntRAM.step,fetched,h]
    | branch op a b target =>
      rw [List.getD_eq_getElem?_getD] at fetched
      simp [RandomIntRAM.step,fetched,h]

/-- A successful projected RAM execution is a probability-one segment of the
original random program and advances its accumulated clock by exactly its length. -/
theorem runSegment_of_projection (P : RandomIntRAM.Program) (s u : State) (time n : ℕ)
    (h : run (RandomIntRAM.deterministicCode P) s n = some u) :
    RandomIntRAM.runSegment P ⟨s,.running,time⟩ n = PMF.pure ⟨u,.running,time+n⟩ := by
  induction n generalizing u with
  | zero =>
    cases h
    rfl
  | succ n ih =>
    rw [run] at h
    cases r : run (RandomIntRAM.deterministicCode P) s n with
    | none => rw [r] at h; cases h
    | some st =>
      rw [r] at h
      rw [RandomIntRAM.runSegment,ih _ r,PMF.pure_bind]
      exact randomStep_of_projection P st u _ h

/-- The complete randomized program compares its freshly drawn candidate with the
modulus before range rejection. The run is a point mass with its actual time label. -/
theorem randomized_range_compare (m : Memory) (a b w time : ℕ) (aa : 32 ≤ a) (bb : 32 ≤ b)
    (ra : m generator = (a : ℤ)) (rb : m modulus = (b : ℤ)) (hw : m span = (w : ℤ))
    (A : ∀ i < w, m (a+i) = 0 ∨ m (a+i) = 1)
    (B : ∀ i < w, m (b+i) = 0 ∨ m (b+i) = 1) :
    let cost := 3+8*w+differingColumns m a b w
    let pc := (setup true).length+8
    ∃ out, RandomIntRAM.runSegment randomizedProgram ⟨⟨pc,m⟩,.running,time⟩ cost =
      PMF.pure ⟨⟨pc+11,out⟩,.running,time+cost⟩ ∧
      (out ord < 0 ↔ wordValue m a w < wordValue m b w) ∧ cost ≤ 3+9*w := by
  let pc := (setup true).length+8
  have loc : Occurs (RandomIntRAM.deterministicCode randomizedProgram) pc
      (compareWords generator modulus) := by
    intro i
    change Fin 11 at i
    fin_cases i <;> rfl
  obtain ⟨out,r,o,_,t⟩ := compareWords_run _ _ _ _ _ _ _ m loc (by decide) (by decide)
    aa bb ra rb hw
  refine ⟨out,runSegment_of_projection _ _ _ time _ r,?_,t⟩
  rw [o]
  exact (highestDifference_spec m a b w A B).1

end TwoSquaresMachine.Timing
namespace TwoSquaresMachine.Timing

open ANTLocal.IntRAM Assembly

private def polarity (sub : Bool) : ℤ := if sub then -1 else 1
private def rawDigit (sub : Bool) (x y carryIn : ℤ) :=
  if sub then x-y-carryIn else x+y+carryIn
private def spills (sub : Bool) (z : ℤ) : Bool := if sub then decide (z<0) else decide (2≤z)
private def carryBit (sub : Bool) (z : ℤ) : ℤ := if spills sub z then 1 else 0
private def normalized (sub : Bool) (z : ℤ) := z - 2 * polarity sub * carryBit sub z

private theorem columnIdentity (sub : Bool) (x y c : ℤ) :
    let z := rawDigit sub x y c
    normalized sub z + 2 * polarity sub * carryBit sub z = x + polarity sub * (y+c) := by
  cases sub <;> simp [rawDigit,normalized,polarity] <;> ring

private theorem normalized_bit (sub : Bool) (x y c : ℤ)
    (hx : x=0 ∨ x=1) (hy : y=0 ∨ y=1) (hc : c=0 ∨ c=1) :
    let d := normalized sub (rawDigit sub x y c)
    d=0 ∨ d=1 := by
  cases sub <;> rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
    rcases hc with rfl|rfl <;> decide

private theorem value_congr (u v : Memory) (a n : ℕ)
    (eq : ∀ i < n, u (a+i) = v (a+i)) : wordValue u a n = wordValue v a n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [wordValue,wordValue,eq n (by omega),ih (fun i h => eq i (by omega))]

/-- Source and destination may be the same array or occupy disjoint intervals. -/
def compatibleWords (src dst w : ℕ) : Prop := src=dst ∨ src+w≤dst ∨ dst+w≤src

/-- Registers written by one full-width add or subtract. -/
def combineWorkRegister (i : ℕ) : Prop :=
  i=lane ∨ i=ptr ∨ i=xDigit ∨ i=yDigit ∨ i=value ∨ i=carry

private structure CombineInv (sub : Bool) (orig : Memory) (a b d w j : ℕ) (m : Memory) : Prop where
  frame : ∀ r, ¬combineWorkRegister r → (r<d ∨ d+j≤r) → m r = orig r
  limit : m span = (w : ℤ)
  index : m lane = (j : ℤ)
  carryOK : m carry=0 ∨ m carry=1
  binary : ∀ i < j, m (d+i)=0 ∨ m (d+i)=1
  equation : wordValue m d j + polarity sub*2^j*m carry =
    wordValue orig a j + polarity sub*wordValue orig b j

private theorem notWork {k : ℕ} (h : 32 ≤ k) : ¬combineWorkRegister k := by
  unfold combineWorkRegister
  change ¬ (k=13 ∨ k=19 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18)
  omega

private def combineCode (sub : Bool) (pc ar br dest : ℕ) : Program :=
  let op := if sub then Arithmetic.sub else Arithmetic.add
  let cmp := if sub then Comparison.ge else Comparison.lt
  let threshold := if sub then (0:ℤ) else 2
  let fix := if sub then (2:ℤ) else -2
  [.arithmetic .add (imm 0) (imm 0) (.direct carry),
   .arithmetic .add (imm 0) (imm 0) (.direct lane),
   .branch .ge (reg lane) (reg span) (pc+17),
   .arithmetic .add (reg ar) (reg lane) (.direct ptr),
   .arithmetic .add (ind ptr) (imm 0) (.direct xDigit),
   .arithmetic .add (reg br) (reg lane) (.direct ptr),
   .arithmetic .add (ind ptr) (imm 0) (.direct yDigit),
   .arithmetic op (reg xDigit) (reg yDigit) (.direct value),
   .arithmetic op (reg value) (reg carry) (.direct value),
   .arithmetic .add (imm 0) (imm 0) (.direct carry),
   .branch cmp (reg value) (imm threshold) (pc+13),
   .arithmetic .add (reg value) (imm fix) (.direct value),
   .arithmetic .add (imm 1) (imm 0) (.direct carry),
   .arithmetic .add (reg dest) (reg lane) (.direct ptr),
   .arithmetic .add (reg value) (imm 0) (.indirect ptr),
   .arithmetic .add (reg lane) (imm 1) (.direct lane),
   .branch .eq (imm 0) (imm 0) (pc+2)]

private theorem spillFix (sub : Bool) (z : ℤ) (hf : spills sub z = true) :
    z+(if sub then 2 else -2) = normalized sub z := by
  cases sub <;> simp [normalized,polarity,carryBit,hf] <;> ring

-- Check every arithmetic instruction and both correction branches of a column.
set_option maxHeartbeats 1400000 in
private theorem combineCycle {sub : Bool} {P : Program} {pc ar br dest a b d w j : ℕ}
    {orig m : Memory} (loc : Occurs P pc (combine sub ar br dest))
    (ha : 32 ≤ ar) (hb : 32 ≤ br) (hd : 32 ≤ dest)
    (lA : ar<d) (lB : br<d) (lD : dest<d) (a0 : 32 ≤ a) (b0 : 32 ≤ b)
    (A : orig ar = (a : ℤ)) (B : orig br = (b : ℤ)) (D : orig dest = (d : ℤ))
    (ca : compatibleWords a d w) (cb : compatibleWords b d w)
    (ba : orig (a+j)=0 ∨ orig (a+j)=1) (bb : orig (b+j)=0 ∨ orig (b+j)=1)
    (hj : j<w) (inv : CombineInv sub orig a b d w j m) :
    ∃ t out, 13≤t ∧ t≤15 ∧ run P ⟨pc+2,m⟩ t = some ⟨pc+2,out⟩ ∧
      CombineInv sub orig a b d w (j+1) out := by
  have fetch (i : Fin 17) : P.getD (pc+i.val) .halt = (combineCode sub pc ar br dest).getD i .halt := by
    cases sub <;> exact loc i
  have RA := (inv.frame ar (notWork ha) (Or.inl lA)).trans A
  have RB := (inv.frame br (notWork hb) (Or.inl lB)).trans B
  have RD := (inv.frame dest (notWork hd) (Or.inl lD)).trans D
  have source {k : ℕ} (hk : 32≤k) (hc : compatibleWords k d w) :
      m (k+j) = orig (k+j) := by
    apply inv.frame _ (notWork (by omega))
    unfold compatibleWords at hc
    omega
  let x := orig (a+j)
  let y := orig (b+j)
  let c := m carry
  let z := rawDigit sub x y c
  let u := if sub then x-y else x+y
  let f := spills sub z
  let extra : ℕ := if f then 2 else 0
  have X : m (a+j) = x := source a0 ca
  have Y : m (b+j) = y := source b0 cb
  have posA : 0 ≤ (a:ℤ)+j := by positivity
  have posB : 0 ≤ (b:ℤ)+j := by positivity
  have posD : 0 ≤ (d:ℤ)+j := by positivity
  have natA : ((a:ℤ)+j).toNat = a+j := by omega
  have natB : ((b:ℤ)+j).toNat = b+j := by omega
  have natD : ((d:ℤ)+j).toNat = d+j := by omega
  let m1 := Function.update m ptr (↑(a+j) : ℤ)
  let m2 := Function.update m1 xDigit x
  let m3 := Function.update m2 ptr (↑(b+j) : ℤ)
  let m4 := Function.update m3 yDigit y
  let m5 := Function.update m4 value u
  let m6 := Function.update m5 value z
  let m7 := Function.update m6 carry 0
  let m8 := Function.update m7 value (normalized sub z)
  let m9 := if f then Function.update m8 carry 1 else m7
  let m10 := Function.update m9 ptr (↑(d+j) : ℤ)
  let m11 := Function.update m10 (d+j) (normalized sub z)
  let m12 := Function.update m11 lane (↑(j+1) : ℤ)
  have move {t : ℕ} {s v : State} (r : run P ⟨pc+2,m⟩ t = some s)
      (k : step P s = some v) : run P ⟨pc+2,m⟩ (t+1) = some v := by simp [run,r,k]
  have r0 : run P ⟨pc+2,m⟩ 0 = some ⟨pc+2,m⟩ := rfl
  have r1 : run P ⟨pc+2,m⟩ 1 = some ⟨pc+3,m⟩ := by
    apply move r0
    unfold step
    rw [show P.getD (pc+2) .halt =
      .branch .ge (reg lane) (reg span) (pc+17) from fetch 2]
    simp (disch := omega) [IntRAM.read,comparison,inv.index,inv.limit,show ¬(w:ℤ)≤j by exact_mod_cast hj.not_ge]
  have r2 : run P ⟨pc+2,m⟩ 2 = some ⟨pc+4,m1⟩ := by
    apply move r1
    unfold step
    rw [show P.getD (pc+3) .halt =
      .arithmetic .add (reg ar) (reg lane) (.direct ptr) from fetch 3]
    simp (disch := omega) [IntRAM.read,arithmetic,address,RA,inv.index,m1]
  have r3 : run P ⟨pc+2,m⟩ 3 = some ⟨pc+5,m2⟩ := by
    apply move r2
    unfold step
    rw [show P.getD (pc+4) .halt =
      .arithmetic .add (ind ptr) (imm 0) (.direct xDigit) from fetch 4]
    simp (disch := omega) [IntRAM.read,arithmetic,address,m2,m1,ptr,posA,natA,X]
  have r4 : run P ⟨pc+2,m⟩ 4 = some ⟨pc+6,m3⟩ := by
    apply move r3
    unfold step
    rw [show P.getD (pc+5) .halt =
      .arithmetic .add (reg br) (reg lane) (.direct ptr) from fetch 5]
    simp (disch := omega) [IntRAM.read,arithmetic,address,m3,m2,m1,ptr,xDigit,lane,RB,inv.index,Function.update_apply]
  have r5 : run P ⟨pc+2,m⟩ 5 = some ⟨pc+7,m4⟩ := by
    apply move r4
    unfold step
    rw [show P.getD (pc+6) .halt =
      .arithmetic .add (ind ptr) (imm 0) (.direct yDigit) from fetch 6]
    simp (disch := omega) [IntRAM.read,arithmetic,address,m4,m3,m2,m1,ptr,xDigit,posB,natB,Y,Function.update_apply]

  have x4 : m4 xDigit=x := by simp [m4,m3,m2,ptr,yDigit,xDigit]
  have y4 : m4 yDigit=y := by simp [m4]
  have c5 : m5 carry=c := by simp [m5,m4,m3,m2,m1,value,carry,yDigit,xDigit,ptr,c]
  have r6 : run P ⟨pc+2,m⟩ 6 = some ⟨pc+8,m5⟩ := by
    apply move r5
    unfold step
    rw [show P.getD (pc+7) .halt =
      .arithmetic (if sub then .sub else .add) (reg xDigit) (reg yDigit) (.direct value) from fetch 7]
    cases sub <;> simp [IntRAM.read,arithmetic,address,x4,y4,u,m5]
  have r7 : run P ⟨pc+2,m⟩ 7 = some ⟨pc+9,m6⟩ := by
    apply move r6
    unfold step
    rw [show P.getD (pc+8) .halt =
      .arithmetic (if sub then .sub else .add) (reg value) (reg carry) (.direct value) from fetch 8]
    have uv : m5 value=u := by simp [m5]
    cases sub <;> simp [IntRAM.read,arithmetic,address,uv,c5,m6,z,rawDigit,u]
  have r8 : run P ⟨pc+2,m⟩ 8 = some ⟨pc+10,m7⟩ := by
    apply move r7
    unfold step
    rw [show P.getD (pc+9) .halt = .arithmetic .add (imm 0) (imm 0) (.direct carry) from fetch 9]
    simp [IntRAM.read,arithmetic,address,m7]
  have z7 : m7 value=z := by simp [m7,m6,value,carry]
  have branch : step P ⟨pc+10,m7⟩ = some ⟨if f then pc+11 else pc+13,m7⟩ := by
    unfold step
    rw [show P.getD (pc+10) .halt =
      .branch (if sub then .ge else .lt) (reg value) (imm (if sub then 0 else 2)) (pc+13) from fetch 10]
    cases sub <;> simp [IntRAM.read,comparison,z7,f,spills] <;> split_ifs <;> omega
  have arrive : run P ⟨pc+2,m⟩ (9+extra) = some ⟨pc+13,m9⟩ := by
    cases hf : f with
    | false => simpa [extra,m9,hf] using move r8 branch
    | true =>
      have r9 : run P ⟨pc+2,m⟩ 9 = some ⟨pc+11,m7⟩ := by simpa [hf] using move r8 branch
      have r10 : run P ⟨pc+2,m⟩ 10 = some ⟨pc+12,m8⟩ := by
        apply move r9
        unfold step
        rw [show P.getD (pc+11) .halt = .arithmetic .add (reg value)
          (imm (if sub then 2 else -2)) (.direct value) from fetch 11]
        change spills sub z = true at hf
        simp [IntRAM.read,arithmetic,address,m8,z7,spillFix sub z hf]
      have r11 : run P ⟨pc+2,m⟩ 11 = some ⟨pc+13,Function.update m8 carry 1⟩ := by
        apply move r10
        unfold step
        rw [show P.getD (pc+12) .halt =
          .arithmetic .add (imm 1) (imm 0) (.direct carry) from fetch 12]
        simp [IntRAM.read,arithmetic,address]
      simpa [extra,m9,hf] using r11
  have noWrite {k : ℕ} (h : ¬combineWorkRegister k) : m9 k=m k := by
    simp only [combineWorkRegister, not_or] at h
    obtain ⟨hl,hp,hx,hy,hv,hc⟩ := h
    cases hf : f <;> simp [m9,hf,m8,m7,m6,m5,m4,m3,m2,m1,Function.update_apply,
      hl,hp,hx,hy,hv,hc]
  have destVal : m9 dest = (d:ℤ) := (noWrite (notWork hd)).trans RD
  have laneVal : m9 lane = (j:ℤ) := by
    cases hf : f <;> simp [m9,hf,m8,m7,m6,m5,m4,m3,m2,m1,lane,carry,value,yDigit,xDigit,ptr,inv.index]
  have normalizedVal : m9 value = normalized sub z := by
    cases hf : f
    · change spills sub z = false at hf
      simp [m9,show f=false from hf,z7,normalized,carryBit,hf]
    · simp [m9,hf,m8,value,carry]
  have carryVal : m9 carry = carryBit sub z := by
    cases hf : f <;> simp [m9,hf,m7,carryBit,show spills sub z=_ from hf]
  have end1 : run P ⟨pc+2,m⟩ ((9+extra)+1) = some ⟨pc+14,m10⟩ := by
    apply move arrive
    unfold step
    rw [show P.getD (pc+13) .halt =
      .arithmetic .add (reg dest) (reg lane) (.direct ptr) from fetch 13]
    simp [IntRAM.read,arithmetic,address,destVal,laneVal,m10]
  have end2 : run P ⟨pc+2,m⟩ ((9+extra)+2) = some ⟨pc+15,m11⟩ := by
    apply move end1
    unfold step
    rw [show P.getD (pc+14) .halt =
      .arithmetic .add (reg value) (imm 0) (.indirect ptr) from fetch 14]
    simp [IntRAM.read,arithmetic,address,m11,m10,ptr,value,normalizedVal,posD,natD]
  have end3 : run P ⟨pc+2,m⟩ ((9+extra)+3) = some ⟨pc+16,m12⟩ := by
    apply move end2
    unfold step
    rw [show P.getD (pc+15) .halt = .arithmetic .add (reg lane) (imm 1) (.direct lane) from fetch 15]
    simp (disch := omega) [IntRAM.read,arithmetic,address,m12,m11,m10,lane,ptr,laneVal]
  have end4 : run P ⟨pc+2,m⟩ ((9+extra)+4) = some ⟨pc+2,m12⟩ := by
    apply move end3
    unfold step
    rw [show P.getD (pc+16) .halt = .branch .eq (imm 0) (imm 0) (pc+2) from fetch 16]
    simp [IntRAM.read,comparison]
  have frame {k : ℕ} (nr : ¬combineWorkRegister k) (ne : k ≠ d+j) : m12 k=m k := by
    have nl : k≠lane := fun e => nr (Or.inl e)
    have np : k≠ptr := fun e => nr (Or.inr (Or.inl e))
    simpa [m12,m11,m10,Function.update_apply,ne,nl,np] using noWrite nr
  have latest : m12 (d+j) = normalized sub z := by simp (disch := omega) [m12,m11,lane]
  have carry12 : m12 carry = carryBit sub z := by
    simpa (disch := omega) [m12,m11,m10,lane,ptr,carry] using carryVal
  have prev : ∀ i<j, m12 (d+i)=m (d+i) := by
    intro i hi
    exact frame (notWork (by omega)) (by omega)
  have cap : extra≤2 := by cases hf : f <;> simp [extra,hf]
  refine ⟨(9+extra)+4,m12,by omega,by omega,end4,?_⟩
  constructor
  · intro k nr sk
    exact (frame nr (by omega)).trans (inv.frame k nr (by omega))
  · have ns : ¬combineWorkRegister span := by unfold combineWorkRegister; decide
    exact (frame ns (by change 5≠d+j; omega)).trans inv.limit
  · simp [m12]
  · rw [carry12]
    unfold carryBit
    split <;> simp
  · intro i hi
    rcases Nat.lt_or_eq_of_le (show i≤j by omega) with hij|rfl
    · simpa [prev i hij] using inv.binary i hij
    · rw [latest]
      exact normalized_bit sub x y c ba bb inv.carryOK
  · have earlier := value_congr m12 m d j prev
    have col := columnIdentity sub x y c
    change normalized sub z + 2 * polarity sub * carryBit sub z = x + polarity sub * (y+c) at col
    rw [wordValue,wordValue,wordValue,earlier,carry12,latest,pow_succ]
    change wordValue m d j+2^j*normalized sub z + _ =
      (wordValue orig a j+2^j*x)+polarity sub*(wordValue orig b j+2^j*y)
    have old := inv.equation
    change wordValue m d j + polarity sub*2^j*c =
      wordValue orig a j + polarity sub*wordValue orig b j at old
    linear_combination old + (2:ℤ)^j*col

/-- Full-width addition or subtraction on the actual RAM, including the carry or
borrow. The destination may alias either input. Each column costs 13 steps plus
two when the carry/borrow correction instructions execute. -/
theorem combine_run (sub : Bool) (P : Program) (pc ar br dest a b d w : ℕ) (m : Memory)
    (loc : Occurs P pc (combine sub ar br dest)) (ha : 32 ≤ ar) (hb : 32 ≤ br) (hd : 32 ≤ dest)
    (lA : ar<d) (lB : br<d) (lD : dest<d) (a0 : 32≤a) (b0 : 32≤b)
    (A : m ar = (a : ℤ)) (B : m br = (b : ℤ)) (D : m dest = (d : ℤ)) (W : m span = (w : ℤ))
    (ca : compatibleWords a d w) (cb : compatibleWords b d w)
    (ba : ∀ i<w, m (a+i)=0 ∨ m (a+i)=1) (bb : ∀ i<w, m (b+i)=0 ∨ m (b+i)=1) :
    ∃ t out, 3+13*w ≤ t ∧ t ≤ 3+15*w ∧ run P ⟨pc,m⟩ t = some ⟨pc+17,out⟩ ∧
      (out carry=0 ∨ out carry=1) ∧ (∀ i<w, out (d+i)=0 ∨ out (d+i)=1) ∧
      (∀ r, ¬combineWorkRegister r → (r<d ∨ d+w≤r) → out r=m r) ∧
      (if sub then wordValue out d w - 2^w*out carry = wordValue m a w - wordValue m b w
       else wordValue out d w + 2^w*out carry = wordValue m a w + wordValue m b w) := by
  have fetch (i : Fin 17) : P.getD (pc+i.val) .halt = (combineCode sub pc ar br dest).getD i .halt := by
    cases sub <;> exact loc i
  let n := Function.update m carry 0
  let n' := Function.update n lane 0
  have r1 : run P ⟨pc,m⟩ 1 = some ⟨pc+1,n⟩ := by
    apply tick_run
    unfold step
    rw [show P.getD pc .halt = .arithmetic .add (imm 0) (imm 0) (.direct carry) from fetch 0]
    simp [IntRAM.read,arithmetic,address,n]
  have r2 : run P ⟨pc,m⟩ 2 = some ⟨pc+2,n'⟩ := by
    rw [run,r1]; change step P ⟨pc+1,n⟩ = _
    unfold step
    rw [show P.getD (pc+1) .halt = .arithmetic .add (imm 0) (imm 0) (.direct lane) from fetch 1]
    simp [IntRAM.read,arithmetic,address,n']
  have stages (j : ℕ) (hj : j≤w) : ∃ t out, 2+13*j ≤ t ∧ t ≤ 2+15*j ∧
      run P ⟨pc,m⟩ t = some ⟨pc+2,out⟩ ∧ CombineInv sub m a b d w j out := by
    induction j with
    | zero =>
      refine ⟨2,n',by omega,by omega,r2,?_⟩
      constructor
      · intro k wr _
        have nl : k≠lane := fun h => wr (Or.inl h)
        have nc : k≠carry := fun h => wr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
        simp [n',n,Function.update_apply,nl,nc]
      · simpa [n',n,lane,carry,span] using W
      · simp [n']
      · simp [n',n,lane,carry]
      · omega
      · simp [wordValue,n',n,lane,carry]
    | succ j ih =>
      obtain ⟨t,m',tl,tu,reach,inv⟩ := ih (by omega)
      obtain ⟨tick,v,fl,fu,path,next⟩ := combineCycle loc ha hb hd lA lB lD a0 b0 A B D ca cb
        (ba j (by omega)) (bb j (by omega)) (by omega : j<w) inv
      exact ⟨t+tick,v,by omega,by omega,run_append reach path,next⟩
  obtain ⟨t,out,lo,up,hr,inv⟩ := stages w le_rfl
  have finish : step P ⟨pc+2,out⟩ = some ⟨pc+17,out⟩ := by
    unfold step
    rw [show P.getD (pc+2) .halt = .branch .ge (reg lane) (reg span) (pc+17) from fetch 2]
    simp [IntRAM.read,comparison,inv.index,inv.limit]
  refine ⟨t+1,out,by omega,by omega,run_append hr (tick_run finish),inv.carryOK,inv.binary,inv.frame,?_⟩
  have eqn := inv.equation
  cases sub <;> simpa [polarity,sub_eq_add_neg] using eqn

/-- The two genuine accumulator operations in the trial. These addresses are
respectively the multiply add and the restoring subtract in the first modular product. -/
theorem attempt_combine_locations :
    Occurs attemptProgram 141 (combine false accumulator term accumulator) ∧
    Occurs attemptProgram 217 (combine true residue modulus residue) := by
  constructor <;> intro i <;> change Fin 17 at i <;> fin_cases i <;> rfl

/-- In the restoring division of the algorithm, an in-place subtraction when the
remainder is at least the modulus leaves exactly their difference and no borrow. -/
theorem division_subtract_run (m : Memory) (a b w : ℕ) (large : outputBase<a) (bb : 32≤b)
    (ra : m residue = (a:ℤ)) (rb : m modulus = (b:ℤ)) (width : m span = (w:ℤ))
    (layout : compatibleWords b a w) (A : ∀ i<w, m (a+i)=0 ∨ m (a+i)=1)
    (B : ∀ i<w, m (b+i)=0 ∨ m (b+i)=1) (ge : wordValue m b w ≤ wordValue m a w) :
    ∃ t out, 3+13*w≤t ∧ t≤3+15*w ∧ run attemptProgram ⟨217,m⟩ t = some ⟨234,out⟩ ∧
      out carry=0 ∧ wordValue out a w = wordValue m a w - wordValue m b w ∧
      ∀ i<w, out (a+i)=0 ∨ out (a+i)=1 := by
  change 48<a at large
  obtain ⟨t,out,tl,tu,r,oc,bits,_,eqn⟩ := combine_run true _ _ _ _ _ _ _ _ _ m
    attempt_combine_locations.2 (by decide) (by decide) (by decide)
    (by change 44<a; omega) (by change 32<a; omega) (by change 44<a; omega)
    (by omega) bb ra rb ra width (Or.inl rfl) layout A B
  change wordValue out a w - 2^w*out carry = wordValue m a w-wordValue m b w at eqn
  obtain ⟨_,fit⟩ := wordValue_bounds out a w bits
  rcases oc with z|z
  · exact ⟨t,out,tl,tu,r,z,by simpa [z] using eqn,bits⟩
  · rw [z,mul_one] at eqn
    omega

/-- The in-place accumulator addition inside multiplication returns the full binary
sum when it fits the allotted product width. -/
theorem multiply_accumulate_run (m : Memory) (a b w : ℕ) (large : outputBase<a) (bb : 32≤b)
    (ra : m accumulator = (a:ℤ)) (rb : m term = (b:ℤ)) (width : m span = (w:ℤ))
    (layout : compatibleWords b a w) (A : ∀ i<w, m (a+i)=0 ∨ m (a+i)=1)
    (B : ∀ i<w, m (b+i)=0 ∨ m (b+i)=1) (fit : wordValue m a w + wordValue m b w < 2^w) :
    ∃ t out, 3+13*w≤t ∧ t≤3+15*w ∧ run attemptProgram ⟨141,m⟩ t = some ⟨158,out⟩ ∧
      out carry=0 ∧ wordValue out a w = wordValue m a w + wordValue m b w ∧
      ∀ i<w, out (a+i)=0 ∨ out (a+i)=1 := by
  change 48<a at large
  obtain ⟨t,out,tl,tu,r,oc,bits,_,eqn⟩ := combine_run false _ _ _ _ _ _ _ _ _ m
    attempt_combine_locations.1 (by decide) (by decide) (by decide)
    (by change 47<a; omega) (by change 46<a; omega) (by change 47<a; omega)
    (by omega) bb ra rb ra width (Or.inl rfl) layout A B
  change wordValue out a w + 2^w*out carry = wordValue m a w+wordValue m b w at eqn
  obtain ⟨nonneg,_⟩ := wordValue_bounds out a w bits
  rcases oc with z|z
  · exact ⟨t,out,tl,tu,r,z,by simpa [z] using eqn,bits⟩
  · rw [z,mul_one] at eqn
    omega

end TwoSquaresMachine.Timing
namespace TwoSquaresMachine.Assembly

private def OracleFree (b : Block) : Prop :=
  ∀ pc, RandomIntRAM.NoOracle (b.emit pc)

private theorem noOracle_append {xs ys : List RandomIntRAM.Instr}
    (hx : RandomIntRAM.NoOracle xs) (hy : RandomIntRAM.NoOracle ys) :
    RandomIntRAM.NoOracle (xs ++ ys) := by
  intro k a b c h
  exact (List.mem_append.mp h).elim (hx k a b c) (hy k a b c)

@[local simp] private theorem safe_op (i : ANTLocal.IntRAM.Instruction) : OracleFree (op i) := by
  intro pc k a b c
  simp (config := {maxDischargeDepth := 150}) [op]

@[local simp] private theorem safe_empty : OracleFree empty := by
  intro pc k a b c
  simp (config := {maxDischargeDepth := 150}) [empty]

@[local simp] private theorem safe_seq {a b : Block} (ha : OracleFree a) (hb : OracleFree b) :
    OracleFree (seq a b) := fun pc => noOracle_append (ha pc) (hb _)

@[local simp] private theorem safe_blocks_nil : OracleFree (blocks []) := safe_empty

@[local simp] private theorem safe_blocks_cons {x xs} (hx : OracleFree x)
    (hxs : OracleFree (blocks xs)) : OracleFree (blocks (x::xs)) := safe_seq hx hxs

private theorem safe_blocks_map {α : Type*} (xs : List α) (f : α → Block) (h : ∀ x, OracleFree (f x)) :
    OracleFree (blocks (xs.map f)) := by
  induction xs with
  | nil => exact safe_empty
  | cons x xs ih => exact safe_blocks_cons (h x) ih

@[local simp] private theorem safe_skip {t a b body} (h : OracleFree body) :
    OracleFree (skipOn t a b body) := by
  intro pc k s n o
  simpa [skipOn] using h (pc+1) k s n o

@[local simp] private theorem safe_loop {t a b body} (h : OracleFree body) :
    OracleFree (loopUntil t a b body) := by
  intro pc k s n o
  simpa [loopUntil,jump] using h (pc+1) k s n o

@[local simp] private theorem safe_copyWord (a b : ℕ) : OracleFree (copyWord a b) := by
  simp (config := {maxDischargeDepth := 150}) [copyWord,up,get,set,ar,put,storeAt,bump]

@[local simp] private theorem safe_clearWord (a : ℕ) : OracleFree (clearWord a) := by
  simp (config := {maxDischargeDepth := 150}) [clearWord,up,set,ar,put,storeAt,bump]

@[local simp] private theorem safe_combine (sub : Bool) (a b dst : ℕ) :
    OracleFree (combine sub a b dst) := by
  cases sub <;> simp (config := {maxDischargeDepth := 150}) [combine,up,get,set,ar,put,storeAt,bump]

@[local simp] private theorem safe_shift (a low) : OracleFree (shiftOne a low) := by
  simp (config := {maxDischargeDepth := 150}) [shiftOne,up,get,set,ar,put,storeAt,bump]

@[local simp] private theorem safe_compare (a b) : OracleFree (compareWords a b) := by
  simp (config := {maxDischargeDepth := 150}) [compareWords,up,get,set,ar,put,storeAt,bump]

@[local simp] private theorem safe_multiply (a b dst) : OracleFree (multiply a b dst) := by
  simp (config := {maxDischargeDepth := 150}) [multiply,up,get,ar,put,bump]

@[local simp] private theorem safe_divide (a b) : OracleFree (divide a b) := by
  simp (config := {maxDischargeDepth := 150}) [divide,down,get,set,ar,put,bump,storeAt]

@[local simp] private theorem safe_reduce (a b dst) : OracleFree (mulReduce a b dst) := by
  simp (config := {maxDischargeDepth := 150}) [mulReduce]

@[local simp] private theorem safe_setup : OracleFree (setup true) := by
  have banks : OracleFree (blocks ((List.range (outputBase-modulus+1)).map fun j =>
      blocks [ar .mul (modulus+j) (reg span) (imm (j+1)), bump (modulus+j) 300])) :=
    safe_blocks_map _ _ (by intro j; simp (config := {maxDischargeDepth := 150}) [ar,bump])
  simp (config := {maxDischargeDepth := 150}) [setup,up,get,set,put,ar,storeAt,bump] at banks ⊢
  simp (config := {maxDischargeDepth := 150}) [banks]

@[local simp] private theorem safe_candidate : OracleFree candidate := by
  simp (config := {maxDischargeDepth := 150}) [candidate,up,get,ar,put,bump]

@[local simp] private theorem safe_reconstruct : OracleFree reconstruct := by
  simp (config := {maxDischargeDepth := 150}) [reconstruct,up,ar,put,bump]

@[local simp] private theorem safe_appendNumber (bank) : OracleFree (appendNumber bank) := by
  simp (config := {maxDischargeDepth := 150}) [appendNumber,appendCell,up,get,ar,put,storeAt,bump]

@[local simp] private theorem safe_output : OracleFree (encodeSuccess true) := by
  simp (config := {maxDischargeDepth := 150}) [encodeSuccess,appendCell,ar,put,storeAt,bump]

@[local simp] private theorem safe_bit (ptr : ℕ) :
    OracleFree ⟨1, fun _ => [.bit (.indirect ptr)]⟩ := by
  intro pc k a b c
  simp

/-- The program uses only its deterministic instructions and individual fair-bit draws. -/
theorem randomizedProgram_noOracle : RandomIntRAM.NoOracle randomizedProgram := by
  unfold randomizedProgram
  apply show ∀ b : Block, OracleFree b → RandomIntRAM.NoOracle (b.emit 0) from fun _ h => h 0
  simp (config := {maxDischargeDepth := 150}) [up,ar,put,bump]

end TwoSquaresMachine.Assembly
namespace TwoSquaresMachine.CheckedExecution

open ANTLocal.IntRAM

/-- A bounded array represents a total RAM memory with zeros beyond the array. -/
def memory (cells : Array ℤ) : Memory := fun i => cells[i]?.getD 0
structure Registers where
  pc : ℕ
  cells : Array ℤ

def Registers.decode (s : Registers) : State := ⟨s.pc, memory s.cells⟩
def bounded (cells : Array ℤ) (B : ℕ) : Prop := ∀ i, (memory cells i).natAbs ≤ B

private theorem memory_set (a : Array ℤ) (i : ℕ) (hi : i < a.size) (z : ℤ) :
    memory (a.set i z hi) = Function.update (memory a) i z := by
  funext j
  by_cases h : j = i
  · subst j
    simp [memory, hi]
  · simp [memory, Array.getElem?_set, h, Ne.symm h, Function.update_of_ne h]

/-- An arithmetic step checks its address, the memory bound, and the arithmetic
operation. An out-of-bounds write makes the checker fail. -/
def tick (B : ℕ) (i : Instruction) (s : Registers) : Option Registers := do
  match i with
  | .halt => none
  | .branch cmp a b target =>
    let x ← read (memory s.cells) a
    let y ← read (memory s.cells) b
    return ⟨if comparison cmp x y then target else s.pc + 1, s.cells⟩
  | .arithmetic op a b dst =>
    let x ← read (memory s.cells) a
    let y ← read (memory s.cells) b
    let z ← arithmetic op x y
    let j ← address (memory s.cells) dst
    if h : j < s.cells.size then
      if z.natAbs ≤ B then return ⟨s.pc+1,s.cells.set j z h⟩ else none
    else none

private theorem tick_sound (P : Program) (B : ℕ) (s u : Registers) (hb : bounded s.cells B)
    (h : tick B (P.getD s.pc .halt) s = some u) :
    step P s.decode = some u.decode ∧ bounded u.cells B := by
  unfold step
  simp only [Registers.decode]
  generalize P.getD s.pc .halt = instr at h ⊢
  cases instr with
  | halt => simp [tick] at h
  | branch cmp a b dest =>
    cases ha : read (memory s.cells) a <;> cases hc : read (memory s.cells) b <;>
      simp [tick,ha,hc] at h
    subst u
    simp [ha,hc,Registers.decode,hb]
  | arithmetic op a b dst =>
    cases ha : read (memory s.cells) a with
    | none => simp [tick,ha] at h
    | some x =>
      cases hc : read (memory s.cells) b with
      | none => simp [tick,ha,hc] at h
      | some y =>
        cases hz : arithmetic op x y with
        | none => simp [tick,ha,hc,hz] at h
        | some z =>
          cases hj : address (memory s.cells) dst with
          | none => simp [tick,ha,hc,hz,hj] at h
          | some j =>
            by_cases hi : j < s.cells.size <;> by_cases hk : z.natAbs ≤ B <;>
              simp [tick,ha,hc,hz,hj,hi,hk] at h
            subst u
            constructor
            · simp [ha,hc,hz,hj,Registers.decode,memory_set]
            · intro n
              rw [memory_set]
              by_cases eq : n=j
              · simpa [eq] using hk
              · simpa [Function.update_of_ne eq] using hb n

/-- Tail-recursive checked execution. The returned clock excludes the final HALT. -/
def replay (code : Array Instruction) (B : ℕ) : ℕ → ℕ → Registers → Option (ℕ × Registers)
  | 0, _, _ => none
  | fuel+1, clock, s =>
    let i := code[s.pc]?.getD .halt
    if i = .halt then some (clock,s)
    else (tick B i s).bind (replay code B fuel (clock+1))

private def Prefix (P : Program) (s₀ : State) (B n : ℕ) (s : State) : Prop :=
  run P s₀ n = some s ∧ ∀ k ≤ n, ∀ v, run P s₀ k = some v → ∀ j, (v.memory j).natAbs ≤ B

private theorem extendPrefix {P s₀ B n s u} (pre : Prefix P s₀ B n s)
    (st : step P s = some u) (bd : ∀ j, (u.memory j).natAbs ≤ B) : Prefix P s₀ B (n+1) u := by
  have next : run P s₀ (n+1) = some u := by simp [run,pre.1,st]
  refine ⟨next,?_⟩
  intro k hk v hv
  rcases Nat.eq_or_lt_of_le hk with rfl | lt
  · rw [next] at hv
    cases hv
    exact bd
  · exact pre.2 k (by omega) v hv

private theorem replay_sound (P : Program) (B : ℕ) (s₀ : State) (fuel : ℕ)
    (s u : Registers) (clock k : ℕ) (pre : Prefix P s₀ B clock s.decode)
    (h : replay P.toArray B fuel clock s = some (k,u)) :
    Prefix P s₀ B k u.decode ∧ P.getD u.pc .halt = .halt := by
  induction fuel generalizing s clock with
  | zero => simp [replay] at h
  | succ fuel ih =>
    have inst : P.toArray[s.pc]?.getD .halt = P.getD s.pc .halt := by
      simp [List.getD_eq_getElem?_getD]
    simp only [replay, inst] at h
    split at h
    · rename_i hh
      cases h
      exact ⟨pre,hh⟩
    · cases ht : tick B (P.getD s.pc .halt) s with
      | none => rw [ht, Option.bind_none] at h; cases h
      | some v =>
        simp only [ht,Option.bind_some] at h
        have ok := tick_sound P B s v (pre.2 clock le_rfl _ pre.1) ht
        exact ih v (clock+1) (extendPrefix pre ok.1 ok.2) h

def inputCells (input : List ℤ) (extra : ℕ) :=
  ((serialize input) ++ List.replicate extra 0).toArray

private theorem memory_input (input : List ℤ) (extra : ℕ) :
    memory (inputCells input extra) = inputMemory input := by
  funext j
  by_cases hj : j < (serialize input).length
  · simp [memory,inputCells,inputMemory,List.getD_eq_getElem?_getD,List.getElem?_append_left hj]
  · simp [memory,inputCells,inputMemory,List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega : (serialize input).length ≤ j),
      List.getElem?_eq_none (by omega : (serialize input).length ≤ j),List.getElem?_replicate]
    split <;> rfl

/-- A complete certificate checks the serialized output and every intermediate write.
The constant C in the bound is supplied before replay starts. -/
def checkedTime (P : Program) (input out : List ℤ) (extra fuel C : ℕ) : Option ℕ := do
  let B := C * ((serialize input).length + 1)
  let cells := inputCells input extra
  if !(serialize input).all (fun z => z.natAbs ≤ B) then none else
    let (k,u) ← replay P.toArray B fuel 0 ⟨0,cells⟩
    if (List.range (serialize out).length).all
        (fun j => memory u.cells j == (serialize out).getD j 0) then some (k+1) else none

/-- A successful executable certificate implies the project's exact integer-RAM execution
contract, including the time of HALT, canonical output and the bound on every cell. -/
theorem checkedTime_sound {P : Program} {input out : List ℤ} {extra fuel C t : ℕ}
    (h : checkedTime P input out extra fuel C = some t) :
    Executes P input out t C 1 := by
  let B := C * ((serialize input).length+1)
  let s : Registers := ⟨0,inputCells input extra⟩
  have dec : s.decode = ⟨0,inputMemory input⟩ := by simp [s,Registers.decode,memory_input]
  change
    (if !((serialize input).all (fun z => decide (z.natAbs ≤ B))) then none else
      (replay P.toArray B fuel 0 s).bind fun u =>
        if (List.range (serialize out).length).all
            (fun j => memory u.2.cells j == (serialize out).getD j 0)
        then some (u.1+1) else none) = some t at h
  by_cases ok : (serialize input).all (fun z => decide (z.natAbs ≤ B)) = true
  · have initBound : bounded s.cells B := by
      intro j
      change (memory (inputCells input extra) j).natAbs ≤ B
      rw [memory_input]
      unfold inputMemory
      rw [List.getD_eq_getElem?_getD]
      by_cases hi : j < (serialize input).length
      · simpa [List.getElem?_eq_getElem hi] using
          (of_decide_eq_true ((List.all_eq_true.mp ok) _ (List.getElem_mem hi)))
      · simp [List.getElem?_eq_none (Nat.le_of_not_gt hi)]
    have pre : Prefix P s.decode B 0 s.decode := by
      refine ⟨rfl,?_⟩
      intro k hk v hv
      have hzero : k=0 := by omega
      subst k
      cases hv
      exact initBound
    simp only [ok, Bool.not_true, Bool.false_eq_true, if_false] at h
    cases hr : replay P.toArray B fuel 0 s with
    | none =>
      rw [hr, Option.bind_none] at h
      cases h
    | some res =>
      obtain ⟨k,u⟩ := res
      rw [hr, Option.bind_some] at h
      split at h
      · rename_i enc
        simp only [Option.some.injEq] at h
        have res := replay_sound P B s.decode fuel s u 0 k pre hr
        rw [dec] at res
        refine ⟨k,u.decode,h.symm,res.1.1,res.2,?_,?_⟩
        · intro j hj
          exact eq_of_beq ((List.all_eq_true.mp enc) _ (List.mem_range.mpr hj))
        · intro e he v hv j
          have hv' := res.1.2 e he v hv j
          have hb' : B ≤ C * ((serialize input).length + e + 1) :=
            Nat.mul_le_mul_left C (by omega)
          simpa only [pow_one] using hv'.trans hb'
      · cases h
  · have hf := Bool.eq_false_iff.mpr ok
    rw [hf] at h
    simp at h

end TwoSquaresMachine.CheckedExecution
namespace TwoSquaresMachine.CheckedExecution

open ANTLocal IntRAM
open scoped ENNReal

/-- Resolve exactly one actual machine instruction, using the next tape bit
only for a fair-bit instruction. The same finite-array bound is checked. -/
def fairTick (B : ℕ) (tape : Array Bool) (used : ℕ) (s : Registers)
    (instruction : RandomIntRAM.Instr) : Option (ℕ × Registers) := do
  match instruction with
  | .oracle .. => none
  | .deterministic i => return (used, ← tick B i s)
  | .bit dst =>
    let b ← tape[used]?
    let j ← IntRAM.address (memory s.cells) dst
    if hj : j < s.cells.size then
      if 1 ≤ B then
        return (used + 1, ⟨s.pc + 1, s.cells.set j (if b then 1 else 0) hj⟩)
      else none
    else none

/-- A successful tape replay includes HALT in the clock; the second result is
the number of bits actually consumed. A tape with extra bits is permitted. -/
def fairReplay (code : Array RandomIntRAM.Instr) (B : ℕ) (tape : Array Bool) :
    ℕ → ℕ → ℕ → Registers → Option (ℕ × ℕ × Registers)
  | 0, _, _, _ => none
  | fuel + 1, clock, used, s =>
    match code[s.pc]?.getD (.deterministic .halt) with
    | .deterministic .halt => some (clock + 1, used, s)
    | instruction => do
      let (used', s') ← fairTick B tape used s instruction
      fairReplay code B tape fuel (clock + 1) used' s'

private def liveState (s : Registers) (clock : ℕ) : RandomIntRAM.State :=
  ⟨s.decode, .running, clock⟩

private def haltedState (s : Registers) (clock : ℕ) : RandomIntRAM.State :=
  ⟨s.decode, .done, clock⟩

private theorem deterministicCode_getD (P : RandomIntRAM.Program) (pc : ℕ) :
    (RandomIntRAM.deterministicCode P).getD pc .halt =
      match P.getD pc (.deterministic .halt) with | .deterministic i => i | _ => .halt := by
  unfold RandomIntRAM.deterministicCode
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases P[pc]? <;> rfl

private theorem pmf_bind_term {α β : Type*} (q : PMF α) (f : α → PMF β) (a : α) (b : β) :
    q a * f a b ≤ (q.bind f) b := by
  rw [PMF.bind_apply]
  exact ENNReal.le_tsum a

private theorem uniform_bit_mass {α : Type*} (f : Fin 2 → α) (b : Fin 2) :
    (2 : ℝ≥0∞)⁻¹ ≤ ((PMF.uniformOfFintype (Fin 2)).map f) (f b) := by
  classical
  rw [PMF.map_apply]
  refine (?_ : (2 : ℝ≥0∞)⁻¹ ≤
    if f b = f b then PMF.uniformOfFintype (Fin 2) b else 0).trans (ENNReal.le_tsum b)
  simp [PMF.uniformOfFintype_apply]

private theorem fairTick_sound (P : RandomIntRAM.Program) (B : ℕ) (tape : Array Bool)
    (used used' clock : ℕ) (s u : Registers) (hb : bounded s.cells B)
    (h : fairTick B tape used s (P.getD s.pc (.deterministic .halt)) = some (used', u)) :
    bounded u.cells B ∧
      ((2 : ℝ≥0∞)⁻¹) ^ used' ≤ ((2 : ℝ≥0∞)⁻¹) ^ used *
        RandomIntRAM.step P RandomIntRAM.noOracles (liveState s clock) (liveState u (clock+1)) := by
  cases he : P.getD s.pc (.deterministic .halt) with
  | oracle key start length output =>
    rw [he] at h
    simp [fairTick] at h
  | deterministic i =>
    rw [he] at h
    cases ht : tick B i s with
    | none => simp [fairTick, ht] at h
    | some v =>
      simp [fairTick, ht] at h
      obtain ⟨hUsed,hState⟩ := h
      subst used'
      subst u
      have hcode : (RandomIntRAM.deterministicCode P).getD s.pc .halt = i := by
        rw [deterministicCode_getD, he]
      have sem := tick_sound (RandomIntRAM.deterministicCode P) B s v hb (by rw [hcode]; exact ht)
      refine ⟨sem.2, ?_⟩
      have hp : RandomIntRAM.step P RandomIntRAM.noOracles (liveState s clock)
            (liveState v (clock+1)) = 1 := by
        unfold RandomIntRAM.step
        simp only [liveState, Registers.decode, ne_eq, not_true_eq_false, if_false]
        rw [he]
        cases i with
        | halt => simp [tick] at ht
        | arithmetic op a b dst =>
          have hh : IntRAM.step (RandomIntRAM.deterministicCode P)
              {pc := s.pc, memory := memory s.cells} =
                some {pc := v.pc, memory := memory v.cells} := sem.1
          simp [hh, PMF.pure_apply]
        | branch cmp a b target =>
          have hh : IntRAM.step (RandomIntRAM.deterministicCode P)
              {pc := s.pc, memory := memory s.cells} =
                some {pc := v.pc, memory := memory v.cells} := sem.1
          simp [hh, PMF.pure_apply]
      rw [hp, mul_one]
  | bit dst =>
    rw [he] at h
    cases ht : tape[used]? with
    | none => simp [fairTick, ht] at h
    | some b =>
      cases ha : IntRAM.address (memory s.cells) dst with
      | none => simp [fairTick, ht, ha] at h
      | some j =>
        by_cases hj : j < s.cells.size
        · by_cases hB : 1 ≤ B
          · simp [fairTick, ht, ha, hj, hB] at h
            obtain ⟨hUsed,hState⟩ := h
            subst used'
            subst u
            let z : ℤ := if b then 1 else 0
            have hZ : z.natAbs ≤ B := by cases b <;> simp [z, hB]
            have hM : memory (s.cells.set j z hj) = Function.update (memory s.cells) j z :=
              memory_set _ _ hj z
            refine ⟨?_, ?_⟩
            · intro k
              change (memory (s.cells.set j z hj) k).natAbs ≤ B
              rw [hM]
              by_cases e : k = j
              · simpa [e] using hZ
              · simpa only [Function.update_of_ne e] using hb k
            · let c : Fin 2 := if b then 1 else 0
              have hz : (c.val : ℤ) = z := by cases b <;> rfl
              let f (d : Fin 2) : RandomIntRAM.State :=
                ⟨⟨s.pc + 1, Function.update (memory s.cells) j d.val⟩, .running, clock+1⟩
              have point : liveState ⟨s.pc+1, s.cells.set j z hj⟩ (clock+1) = f c := by
                simp [liveState, Registers.decode, f, hM, hz]
              have hp : (2 : ℝ≥0∞)⁻¹ ≤
                  RandomIntRAM.step P RandomIntRAM.noOracles (liveState s clock)
                    (liveState ⟨s.pc+1, s.cells.set j z hj⟩ (clock+1)) := by
                rw [point]
                unfold RandomIntRAM.step
                simp only [liveState, Registers.decode, ne_eq, not_true_eq_false, if_false]
                rw [he]
                simp only [ha]
                exact uniform_bit_mass f c
              rw [pow_succ]
              exact mul_le_mul_left' hp _
          · simp [fairTick, ht, ha, hj, hB] at h
        · simp [fairTick, ht, ha, hj] at h

private theorem halt_step_mass (P : RandomIntRAM.Program) (s : Registers) (clock : ℕ)
    (h : P.getD s.pc (.deterministic .halt) = .deterministic .halt) :
    RandomIntRAM.step P RandomIntRAM.noOracles (liveState s clock) (haltedState s (clock+1)) = 1 := by
  unfold RandomIntRAM.step
  simp only [liveState, haltedState, Registers.decode, ne_eq, not_true_eq_false, if_false]
  rw [h]
  simp [PMF.pure_apply]

private theorem run_one_term (P : RandomIntRAM.Program) (input : List ℤ) (clock : ℕ)
    (s u : RandomIntRAM.State) :
    RandomIntRAM.run P RandomIntRAM.noOracles input clock s *
      RandomIntRAM.step P RandomIntRAM.noOracles s u ≤
      RandomIntRAM.run P RandomIntRAM.noOracles input (clock+1) u :=
  pmf_bind_term _ _ _ _

private theorem fairReplay_mass (P : RandomIntRAM.Program) (input : List ℤ) (B : ℕ)
    (tape : Array Bool) (fuel : ℕ) (s u : Registers) (clock used t k : ℕ)
    (hB : bounded s.cells B)
    (hpre : ((2 : ℝ≥0∞)⁻¹) ^ used ≤
      RandomIntRAM.run P RandomIntRAM.noOracles input clock (liveState s clock))
    (h : fairReplay P.toArray B tape fuel clock used s = some (t,k,u)) :
    ((2 : ℝ≥0∞)⁻¹) ^ k ≤
        RandomIntRAM.run P RandomIntRAM.noOracles input t (haltedState u t) ∧
      bounded u.cells B := by
  induction fuel generalizing s clock used with
  | zero => simp [fairReplay] at h
  | succ fuel ih =>
    have inst : P.toArray[s.pc]?.getD (.deterministic .halt) =
        P.getD s.pc (.deterministic .halt) := by simp [List.getD_eq_getElem?_getD]
    simp only [fairReplay, inst] at h
    split at h
    · rename_i hh
      have eq := Option.some.inj h
      have hTime := congrArg Prod.fst eq
      have hUsed := congrArg (fun v ↦ v.2.1) eq
      have hState := congrArg (fun v ↦ v.2.2) eq
      change clock+1 = t at hTime
      change used = k at hUsed
      change s = u at hState
      subst t
      subst k
      subst u
      refine ⟨?_, hB⟩
      have q := run_one_term P input clock (liveState s clock) (haltedState s (clock+1))
      rw [halt_step_mass P s clock hh, mul_one] at q
      exact hpre.trans q
    · cases ht : fairTick B tape used s (P.getD s.pc (.deterministic .halt)) with
      | none =>
        rw [ht] at h
        change (none : Option (ℕ × ℕ × Registers)) = some (t,k,u) at h
        cases h
      | some next =>
        obtain ⟨used',u'⟩ := next
        rw [ht] at h
        change fairReplay P.toArray B tape fuel (clock+1) used' u' = some (t,k,u) at h
        obtain ⟨box, mass⟩ := fairTick_sound P B tape used used' clock s u' hB ht
        have hpre' := (mass.trans (mul_le_mul_right' hpre _)).trans
          (run_one_term P input clock (liveState s clock) (liveState u' (clock+1)))
        exact ih u' (clock+1) used' box hpre' h

/-- Execute a finite tape and check the exact standard output encoding. -/
def checkedFairTime (P : RandomIntRAM.Program) (input out : List ℤ)
    (extra fuel C : ℕ) (tape : Array Bool) : Option (ℕ × ℕ) := do
  let B := C * ((serialize input).length + 1)
  if !(serialize input).all (fun z => z.natAbs ≤ B) then none else
    let (t,k,s) ← fairReplay P.toArray B tape fuel 0 0 ⟨0,inputCells input extra⟩
    if (List.range (serialize out).length).all
        (fun j => memory s.cells j == (serialize out).getD j 0) then
      some (t,k)
    else none

/-- A successful finite-tape certificate gives a genuine halted execution
in the probabilistic machine. Its endpoint has mass at least (2^{-k}),
where (k) is the number of independent fair choices consumed. -/
theorem checkedFairTime_sound {P : RandomIntRAM.Program} {input out : List ℤ}
    {extra fuel C t k : ℕ} {tape : Array Bool}
    (h : checkedFairTime P input out extra fuel C tape = some (t,k)) :
    ∃ final : RandomIntRAM.State,
      final.time = t ∧ final.status = .done ∧ outputMatches final.core.memory out ∧
      ((2 : ℝ≥0∞)⁻¹) ^ k ≤ RandomIntRAM.run P RandomIntRAM.noOracles input t final ∧
      final ∈ (RandomIntRAM.run P RandomIntRAM.noOracles input t).support ∧
      ∀ j, (final.core.memory j).natAbs ≤ C * ((serialize input).length + 1) := by
  let B := C * ((serialize input).length + 1)
  let s : Registers := ⟨0,inputCells input extra⟩
  change
    (if !((serialize input).all (fun z => decide (z.natAbs ≤ B))) then none else
      (fairReplay P.toArray B tape fuel 0 0 s).bind fun v =>
        if (List.range (serialize out).length).all
            (fun j => memory v.2.2.cells j == (serialize out).getD j 0)
        then some (v.1,v.2.1) else none) = some (t,k) at h
  by_cases ok : (serialize input).all (fun z => decide (z.natAbs ≤ B)) = true
  · have initBound : bounded s.cells B := by
      intro j
      change (memory (inputCells input extra) j).natAbs ≤ B
      rw [memory_input]
      unfold inputMemory
      rw [List.getD_eq_getElem?_getD]
      by_cases hi : j < (serialize input).length
      · simpa only [List.getElem?_eq_getElem hi, Option.getD_some] using
          (of_decide_eq_true ((List.all_eq_true.mp ok) _ (List.getElem_mem hi)))
      · simp [List.getElem?_eq_none (Nat.le_of_not_gt hi)]
    have initState : liveState s 0 = RandomIntRAM.initial input := by
      simp [s, liveState, Registers.decode, RandomIntRAM.initial, memory_input]
    have hpre : ((2 : ℝ≥0∞)⁻¹) ^ (0 : ℕ) ≤
        RandomIntRAM.run P RandomIntRAM.noOracles input 0 (liveState s 0) := by
      simp [initState, RandomIntRAM.run, PMF.pure_apply]
    simp only [ok, Bool.not_true, Bool.false_eq_true, if_false] at h
    cases hr : fairReplay P.toArray B tape fuel 0 0 s with
    | none =>
      rw [hr, Option.bind_none] at h
      cases h
    | some res =>
      obtain ⟨m,l,u⟩ := res
      rw [hr, Option.bind_some] at h
      split at h
      · rename_i enc
        have eq := Option.some.inj h
        have hTime := congrArg Prod.fst eq
        have hUsed := congrArg Prod.snd eq
        change m = t at hTime
        change l = k at hUsed
        subst m
        subst l
        obtain ⟨mass, boundedEnd⟩ := fairReplay_mass P input B tape fuel s u 0 0 t k
          initBound hpre hr
        refine ⟨haltedState u t, rfl, rfl, ?_, mass, ?_, boundedEnd⟩
        · intro j hj
          exact eq_of_beq ((List.all_eq_true.mp enc) _ (List.mem_range.mpr hj))
        · rw [PMF.mem_support_iff]
          exact ne_of_gt ((ENNReal.pow_pos (ENNReal.inv_pos.mpr (by simp)) k).trans_le mass)
      · cases h
  · have hf := Bool.eq_false_iff.mpr ok
    rw [hf] at h
    simp at h

/-- The exact encoded output event of a successful tape has at least the
mass of that tape's independent fair-bit choices. -/
theorem checkedFairTime_outcome {P : RandomIntRAM.Program} {input out : List ℤ}
    {extra fuel C t k : ℕ} {tape : Array Bool}
    (h : checkedFairTime P input out extra fuel C tape = some (t,k)) :
    ((2 : ℝ≥0∞)⁻¹) ^ k ≤ RandomIntRAM.outcomeProbability P RandomIntRAM.noOracles
      input (fun v => v = out) := by
  classical
  obtain ⟨state, _, done, enc, mass, _, _⟩ := checkedFairTime_sound h
  let hasOutput (s : RandomIntRAM.State) : Prop :=
    s.status = .done ∧ ∃ v, outputMatches s.core.memory v ∧ v = out
  let score (fuel : ℕ) (s : RandomIntRAM.State) : ℝ≥0∞ :=
    if hasOutput s then RandomIntRAM.run P RandomIntRAM.noOracles input fuel s else 0
  have he : hasOutput state := ⟨done, out, enc, rfl⟩
  have hpt : RandomIntRAM.run P RandomIntRAM.noOracles input t state ≤ ∑' s, score t s := by
    simpa only [score, if_pos he] using (ENNReal.le_tsum (f := score t) state)
  exact (mass.trans hpt).trans (le_iSup (fun fuel => ∑' s, score fuel s) t)

end TwoSquaresMachine.CheckedExecution
namespace TwoSquaresComputation
open ANTLocal.IntRAM
open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Return the two nonnegative coordinates on success. The cost counts the w drawn bits,
Boolean gates of the binary modular circuit, and the schoolbook bit charge of the EEA. -/
def trial (p a : ℕ) : Option (ℤ × ℤ) × ℕ :=
  let w := bitLength (p : ℤ)
  if a = 0 ∨ p ≤ a then (none, w)
  else
    let u := BinaryMod.rootTrial (inputMemory [(p : ℤ), (a : ℤ)])
    let b := BinaryMod.value u.result.1
    if u.result.2 then
      let row := ThresholdEEA.run p b (Nat.sqrt p + 1)
      (some ((row.r : ℤ), (row.t.natAbs : ℤ)), w + u.gates + ThresholdEEA.bitWork p b (Nat.sqrt p + 1))
    else (none, w + u.gates)

/-- The accepted w-bit words are precisely the positive representatives passing
the test for a square root of -1. -/
def good (p a : ℕ) : Prop :=
  0 < a ∧ a < p ∧ ((a ^ ((p-1)/4) % p)^2 % p = p-1)

private theorem negOne_val (p : ℕ) (hp : 0 < p) : (-1 : ZMod p).val = p-1 := by
  cases p with
  | zero => omega
  | succ n => exact ZMod.val_neg_one n

private theorem rootTest_iff (p b : ℕ) (hp : 0 < p) :
    b^2 % p = p-1 ↔ (b : ZMod p)^2 = -1 := by
  letI : NeZero p := ⟨hp.ne'⟩
  rw [← (ZMod.val_injective p).eq_iff, ← Nat.cast_pow, ZMod.val_natCast, negOne_val p hp]

/-- All inputs are covered, including discarded zero and out-of-range random words. -/
theorem trial_spec (p a : ℕ) (hp : Nat.Prime p) (hp4 : p % 4 = 1) :
    ((trial p a).1.isSome = true ↔ good p a) ∧
    (∀ r t, (trial p a).1 = some (r,t) → (p : ℤ) = r^2+t^2) ∧
    (trial p a).2 ≤ 208 * (bitLength (p : ℤ))^3 := by
  let w := bitLength (p : ℤ)
  have hw : 1 ≤ w := le_max_left _ _
  have hsize : 1 ≤ p.size := Nat.size_pos.mpr hp.pos
  have hlen : (binaryDigits p).length = w := by
    simp [w, bitLength, binaryDigits, hp.ne_zero, Nat.digits_two_eq_bits, Nat.size_eq_bits_len,
      max_eq_right hsize]
  have hw2 : w ≤ w*w := by simpa using (Nat.mul_le_mul_left w hw)
  have hw3 : w*w ≤ w^3 := by simpa [pow_succ] using (Nat.mul_le_mul_left (w*w) hw)
  by_cases bad : a = 0 ∨ p ≤ a
  · have ng : ¬ good p a := by rintro ⟨h0,hp',_⟩; omega
    simp [trial,bad,ng]
    nlinarith [hw2, hw3]
  have small : a<p := by omega
  have pos : 0<a := by omega
  let u := BinaryMod.rootTrial (inputMemory [(p : ℤ),(a : ℤ)])
  let b := BinaryMod.value u.result.1
  have spec := BinaryMod.rootTrial_spec p a hp.one_lt hp4 small
  have val : b = a ^ ((p-1)/4) % p := spec.2.1
  have branch : u.result.2 = true ↔ b^2 % p = p-1 := by rw [val]; exact spec.2.2.1
  have gates : u.gates ≤ 105*w^3 := hlen ▸ BinaryMod.rootTrial_gate_bound p a hp.one_lt hp4 small
  have bsmall : b<p := val ▸ Nat.mod_lt _ hp.pos
  by_cases hit : u.result.2 = true
  · have isRoot := (rootTest_iff p b hp.pos).mp (branch.mp hit)
    have readout := ThresholdEEA.twoSquaresReadout_spec p hp hp4 (b : ZMod p) isRoot
    have v : (b : ZMod p).val = b := ZMod.val_natCast_of_lt bsmall
    obtain ⟨⟨r,t,hpair,hpsq⟩, work⟩ := readout
    simp only [ThresholdEEA.twoSquaresReadout,v,List.cons.injEq,and_true, true_and] at hpair
    rw [v] at work
    have yes : good p a := ⟨pos,small,val ▸ branch.mp hit⟩
    simp only [trial,if_neg bad,show BinaryMod.rootTrial (inputMemory [(p : ℤ),(a : ℤ)])=u from rfl,
      hit, if_true, Option.isSome_some, yes, iff_self,
      true_and, Option.some.injEq, Prod.mk.injEq]
    constructor
    · intro x y hxy
      obtain ⟨rfl,rfl⟩ := hxy
      rw [Int.natCast_natAbs, sq_abs, hpair.1, hpair.2]
      exact hpsq
    · change w + u.gates + ThresholdEEA.bitWork p b (Nat.sqrt p+1) ≤ 208*w^3
      change ThresholdEEA.bitWork p b (Nat.sqrt p+1) ≤ 102*w^2 at work
      nlinarith [gates,work,hw2,hw3]
  · have miss : u.result.2 = false := Bool.eq_false_iff.mpr hit
    have ng : ¬ good p a := fun h => hit (branch.mpr (val ▸ h.2.2))
    have ev : trial p a = (none,w+u.gates) := by
      simp [trial,bad,show BinaryMod.rootTrial (inputMemory [(p : ℤ),(a : ℤ)]) = u from rfl,miss,w]
    rw [ev]
    refine ⟨by simp [ng], by simp, ?_⟩
    change w + u.gates ≤ 208*w^3
    nlinarith [gates,hw2,hw3]

end TwoSquaresComputation
namespace TwoSquaresComputation
open ANTLocal.IntRAM
open AntStatements.Ch9 MeasureTheory ProbabilityTheory
open scoped ENNReal

private theorem unit_good (p : ℕ) [Fact p.Prime] (g : (ZMod p)ˣ) :
    good p (g : ZMod p).val ↔ (ANT.Ch4.rootTrial p g)^2 = -1 := by
  have hp : p.Prime := Fact.out
  have bpos := ZMod.val_pos.mpr g.ne_zero
  have blt := ZMod.val_lt (g : ZMod p)
  rw [good, and_iff_right bpos, and_iff_right blt, rootTest_iff _ _ hp.pos,
    ZMod.natCast_mod, Nat.cast_pow, ZMod.natCast_zmod_val]
  change ((g : ZMod p) ^ ((p-1)/4)) ^ 2 = -1 ↔ (g ^ ((p-1)/4)) ^ 2 = -1
  constructor
  · exact fun h => Units.ext h
  · exact fun h => congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) h

abbrev RawWord (p : ℕ) := Fin (2 ^ (bitLength (p : ℤ)))
def acceptedWords (p : ℕ) : Set (RawWord p) := {x | good p x.val}

private theorem word_capacity (p : ℕ) : p < 2 ^ bitLength (p : ℤ) :=
  (Nat.lt_size_self p).trans_le (Nat.pow_le_pow_right (by decide)
    (show p.size ≤ bitLength (p:ℤ) from le_max_right _ _))

/-- Count successful words in the distribution the machine actually draws before
discarding zero or out-of-range words. -/
theorem acceptedWords_card (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) :
    Nat.card (acceptedWords p) = (p-1)/2 := by
  classical
  let U := {g : (ZMod p)ˣ // (ANT.Ch4.rootTrial p g)^2 = -1}
  let f (g : U) : acceptedWords p := ⟨⟨(g.val : ZMod p).val,
    (ZMod.val_lt _).trans (word_capacity p)⟩, (unit_good p g.val).mpr g.property⟩
  have inj : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply Units.ext
    apply ZMod.val_injective p
    exact congrArg (fun x : acceptedWords p => x.val.val) h
  have sur : Function.Surjective f := by
    intro x
    have hx : good p x.val.val := x.property
    have v : (x.val.val : ZMod p).val = x.val.val := ZMod.val_natCast_of_lt hx.2.1
    have hn : (x.val.val : ZMod p) ≠ 0 := by
      intro e
      rw [e, ZMod.val_zero] at v
      exact Nat.ne_of_gt hx.1 v.symm
    let g : (ZMod p)ˣ := Units.mk0 _ hn
    have gv : (g : ZMod p).val = x.val.val := v
    have pass : (ANT.Ch4.rootTrial p g)^2 = -1 := (unit_good p g).mp (gv ▸ hx)
    exact ⟨⟨g,pass⟩, Subtype.ext (Fin.ext gv)⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)).symm.trans (rootTrial_success_card hp4)

private theorem capacity_le_four_hits (p : ℕ) (hp : p.Prime) (hp4 : p%4=1) :
    2^bitLength (p:ℤ) ≤ 4*((p-1)/2) := by
  have hp2 := hp.two_le
  have width : bitLength (p:ℤ) = p.size := max_eq_right (show 1 ≤ p.size from Nat.size_pos.mpr hp.pos)
  rw [width]
  have w2 : 2 ≤ p.size := by apply Nat.lt_size.mpr; omega
  have small := Nat.lt_size.mp (show p.size-1 < p.size by omega)
  have step : 2^p.size = 2^(p.size-1) * 2 := by
    rw [←pow_succ]; congr 1; omega
  have four : 2^p.size = 2^(p.size-2)*4 := by
    calc
      2^p.size = 2^((p.size-2)+2) := congrArg (2^·) (by omega)
      _ = _ := by rw [pow_add]; norm_num
  omega

/-- Almost-sure success and an expected cubic total charge for the complete
costed computation, on independent uniform w-bit words. This charges failed
and discarded draws as well as the successful EEA read-out. -/
theorem expected_trial_work {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) (draw : ℕ → Ω → RawWord p)
    (law : ∀ i, HasLaw (draw i) (PMF.uniformOfFintype (RawWord p)).toMeasure μ)
    (indep : iIndepFun draw μ) :
    let A := acceptedWords p
    let w := bitLength (p : ℤ)
    μ {ω | ∃ i, draw i ω ∈ A} = 1 ∧
    (∫⁻ ω, (sourceFirstAccept draw A ω + 1 : ℝ≥0∞) ∂μ) =
      ((2^w : ℕ) : ℝ≥0∞) / (((p-1)/2 : ℕ) : ℝ≥0∞) ∧
    (∫⁻ ω, (sourceRejectionCost draw A (fun x => (trial p x.val).2) ω : ℝ≥0∞) ∂μ) ≤
      832 * (w : ℝ≥0∞)^3 := by
  classical
  let A := acceptedWords p
  let w := bitLength (p : ℤ)
  let q := PMF.uniformOfFintype (RawWord p)
  let K := (p-1)/2
  let N := 2^w
  letI : Fintype A := Fintype.ofFinite A
  have hk : 0 < K := by have hp := (Fact.out : p.Prime).two_le; dsimp [K]; omega
  have hn : 0 < N := by dsimp [N]; positivity
  have hn0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  have hk0 : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk.ne'
  have cardA : Fintype.card A = K := (Nat.card_eq_fintype_card.symm).trans (acceptedWords_card p hp4)
  have measureA : q.toMeasure A = (K : ℝ≥0∞) / N := by
    simpa only [cardA,Fintype.card_fin] using
      PMF.toMeasure_uniformOfFintype_apply A (Set.to_countable A).measurableSet
  have positive : 0 < q.toMeasure A := measureA ▸ ENNReal.div_pos hk0 (ENNReal.natCast_ne_top _)
  have recip : (q.toMeasure A)⁻¹ = (N : ℝ≥0∞) / K := by
    rw [measureA,ENNReal.inv_div (Or.inl (ENNReal.natCast_ne_top N)) (Or.inl hn0)]
  have ratio : (N : ℝ≥0∞) / K ≤ 4 := by
    apply (ENNReal.div_le_iff hk0 (ENNReal.natCast_ne_top K)).mpr
    exact_mod_cast capacity_le_four_hits p Fact.out hp4
  obtain ⟨done,_,count,cost,_⟩ := generate_and_test_analysis μ q draw law indep A positive
    (fun x => (trial p x.val).2) (fun x => x.val)
  refine ⟨done,?_,?_⟩
  · simpa only [Nat.cast_add, Nat.cast_one] using count.trans recip
  · change (∫⁻ ω, (sourceRejectionCost draw A (fun x => (trial p x.val).2) ω : ℝ≥0∞) ∂μ) ≤ _
    rw [cost, div_eq_mul_inv, recip]
    have av : (∫⁻ x, ((trial p x.val).2 : ℝ≥0∞) ∂q.toMeasure) ≤ (208*w^3 : ℕ) := by
      calc
        _ ≤ ∫⁻ _, ((208*w^3 : ℕ) : ℝ≥0∞) ∂q.toMeasure :=
          lintegral_mono fun x => (Nat.cast_le (α := ℝ≥0∞)).mpr (trial_spec p x.val Fact.out hp4).2.2
        _ = _ := by simp
    calc
      _ ≤ ((208*w^3 : ℕ) : ℝ≥0∞) * 4 := mul_le_mul' av ratio
      _ = _ := by push_cast; ring

/-- On every tape that eventually passes the trial, the first accepted output
is a certified representation of p as a sum of two integer squares. -/
theorem first_trial_output {Ω : Type*} (p : ℕ) (hp : p.Prime) (hp4 : p%4=1)
    (draw : ℕ → Ω → RawWord p) (ω : Ω) (hit : ∃ n, draw n ω ∈ acceptedWords p) :
    ∃ r t : ℤ, (trial p (draw (sourceFirstAccept draw (acceptedWords p) ω) ω).val).1 = some (r,t) ∧
      (p : ℤ) = r^2+t^2 := by
  let y := (draw (sourceFirstAccept draw (acceptedWords p) ω) ω).val
  have hy : good p y := Nat.sInf_mem (s := {n : ℕ | draw n ω ∈ acceptedWords p}) hit
  have spec := trial_spec p y hp hp4
  obtain ⟨pair,hpair⟩ := Option.isSome_iff_exists.mp (spec.1.mpr hy)
  exact ⟨pair.1,pair.2,hpair,spec.2.1 _ _ hpair⟩

end TwoSquaresComputation


namespace TwoSquaresMachine.BlockTime

open ANTLocal.IntRAM Assembly
open ANTLocal.RandomIntRAM (deterministicCode)

private def At (P : Program) (pc : ℕ) (code : Program) : Prop :=
  ∀ i < code.length, P.getD (pc+i) .halt = code.getD i .halt

private theorem at_left {P pc a b} (loc : At P pc (a++b)) : At P pc a := by
  intro i hi
  rw [loc i (by simp; omega)]
  simp [List.getD_eq_getElem?_getD,List.getElem?_append_left hi]
private theorem at_right {P pc a b} (loc : At P pc (a++b)) : At P (pc+a.length) b := by
  intro i hi
  rw [Nat.add_assoc,loc _ (by simp; omega)]
  simp [List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_add_right _ _)]

private def code (b : Block) (pc : ℕ) := deterministicCode (b.emit pc)
private theorem code_seq (a b : Block) (pc : ℕ) :
    code (seq a b) pc = code a pc ++ code b (pc+a.length) := by simp [code,seq,deterministicCode]

/-- Bounds on the stable base registers and the three loop indices used by
multiplication and restoring division. The arrays themselves may contain any integers. -/
def Layout (w : ℕ) (m : Memory) : Prop :=
  m span = (w:ℤ) ∧ (∀ b, 32≤b → b≤48 → 64≤m b) ∧
    ∀ i, (i=productIndex ∨ i=divisionIndex ∨ i=lane) → 0≤m i

private def index (i : ℕ) : Bool := i==productIndex || i==divisionIndex || i==lane
private def scalar (d : ℕ) := d<32 ∧ d≠span ∧ index d=false
private def direct : Operand → Prop
  | .indirect _ => False
  | _ => True
private def operand (m : Memory) : Operand → ℤ
  | .constant n => n | .direct r => m r | .indirect _ => 0
private theorem read_operand {m : Memory} {x : Operand} (h : direct x) :
    IntRAM.read m x = some (operand m x) := by cases x <;> simp_all [direct,operand,IntRAM.read]

private theorem layout_write {w m d z} (h : Layout w m) (hw : d≠span)
    (hb : d<32 ∨ 48<d) (hc : index d = false ∨ 0≤z) :
    Layout w (Function.update m d z) := by
  obtain ⟨hs,bs,ix⟩ := h
  refine ⟨by simpa [Function.update_of_ne hw.symm] using hs,?_,?_⟩
  · intro b b1 b2
    simpa [Function.update_of_ne (by omega : b≠d)] using bs b b1 b2
  · intro i hi
    by_cases he : i=d
    · subst i
      rcases hc with no|ok
      · rcases hi with rfl|rfl|rfl <;> simp [index] at no
      · simpa using ok
    · simpa [Function.update_of_ne he] using ix i hi

private theorem layout_scalar {w m d z} (h : Layout w m) (dOK : scalar d) :
    Layout w (Function.update m d z) := layout_write h dOK.2.1 (.inl dOK.1) (.inl dOK.2.2)
private theorem layout_high {w m d z} (h : Layout w m) (hd : 64≤d) :
    Layout w (Function.update m d z) := by
  apply layout_write h (by change d≠5; omega) (.inr (by omega)) (.inl ?_)
  simp [index,productIndex,divisionIndex,lane]
  omega
private theorem layout_index {w m i z} (h : Layout w m) (hi : index i = true) (hz : 0≤z) :
    Layout w (Function.update m i z) := by
  simp [index,productIndex,divisionIndex,lane] at hi
  exact layout_write h (by change i≠5; omega) (.inl (by omega)) (.inr hz)

private def Frame (changes : List ℕ) (m n : Memory) : Prop :=
  ∀ k<64, k∉changes → n k=m k
private theorem frame_refl (m : Memory) (L : List ℕ) : Frame L m m := fun _ _ _ => rfl
private theorem frame_trans {U V : List ℕ} {a b c : Memory} (x : Frame U a b) (y : Frame V b c) :
    Frame (U++V) a c := by
  intro k hk h
  simp only [List.mem_append,not_or] at h
  exact (y k hk h.2).trans (x k hk h.1)
private theorem frame_update (m : Memory) (d : ℕ) (z : ℤ) : Frame [d] m (Function.update m d z) := by
  intro i _ ne
  exact Function.update_of_ne (by simpa using ne) ..
private theorem frame_high (m : Memory) (d : ℕ) (z : ℤ) (h : 64≤d) :
    Frame [] m (Function.update m d z) := by
  intro i hi _
  exact Function.update_of_ne (by omega : i≠d) ..

private def Certified (b : Block) (duration : ℕ → ℕ) (writes : List ℕ) : Prop :=
  (∀ pc, (code b pc).length = b.length) ∧
  ∀ (P : Program) pc w m, At P pc (code b pc) → Layout w m →
    ∃ t out, t≤duration w ∧ run P ⟨pc,m⟩ t = some ⟨pc+b.length,out⟩ ∧
      Layout w out ∧ Frame writes m out

private theorem run_add {P : Program} {s t u : State} {m n : ℕ}
    (h : run P s m = some t) (k : run P t n = some u) : run P s (m+n) = some u := by
  have cmp (n : ℕ) : run P s (m+n) = run P t n := by
    induction n with
    | zero => exact h
    | succ n ih => simp [run, ih]
  rw [cmp,k]

private theorem empty_cert : Certified empty (fun _ => 0) [] :=
  ⟨fun _ => rfl,fun _ _ _ m _ h => ⟨0,m,le_rfl,rfl,h,frame_refl m []⟩⟩

private theorem seq_cert {a b A B U V} (x : Certified a A U) (y : Certified b B V) :
    Certified (seq a b) (fun w => A w+B w) (U++V) := by
  constructor
  · intro pc
    rw [code_seq,List.length_append,x.1,y.1]
    rfl
  intro P pc w m loc safe
  rw [code_seq] at loc
  obtain ⟨t,out,ht,rt,st,ft⟩ := x.2 P pc w m (at_left loc) safe
  have right := at_right loc
  rw [x.1] at right
  obtain ⟨v,fin,hv,rv,sv,fv⟩ := y.2 P _ w out right st
  refine ⟨t+v,fin,Nat.add_le_add ht hv,?_,sv,frame_trans ft fv⟩
  simpa only [seq,Nat.add_assoc] using run_add rt rv

private def operation (op : Arithmetic) (a b : ℤ) : ℤ :=
  match op with | .sub => a-b | .mul => a*b | _ => a+b

private theorem op_cert (op : Arithmetic) (notDiv : op≠.div) (d : ℕ) (ds : scalar d)
    (x y : Operand) (xs : direct x) (ys : direct y) :
    Certified (ar op d x y) (fun _ => 1) [d] := by
  refine ⟨fun _ => rfl,?_⟩
  intro P pc w m loc safe
  let z := operation op (operand m x) (operand m y)
  have f : P.getD pc .halt = .arithmetic op x y (.direct d) := loc 0 (by change 0<1; decide)
  have hz : arithmetic op (operand m x) (operand m y) = some z := by
    cases op <;> simp_all [z,operation,arithmetic]
  refine ⟨1,Function.update m d z,le_rfl,?_,layout_scalar safe ds,frame_update m d z⟩
  change step P ⟨pc,m⟩ = _
  unfold step
  rw [f]
  simp only [read_operand xs,read_operand ys, address]
  change (arithmetic op (operand m x) (operand m y)).bind _ = _
  rw [hz]
  rfl

private theorem get_run (d bank i : ℕ) (dst : scalar d) (bl : 32≤bank) (bu : bank≤48)
    (P : Program) (pc w : ℕ) (m : Memory) (loc : At P pc (code (get d bank i) pc))
    (H : Layout w m) (ni : 0 ≤ m i) :
    ∃ t v, t ≤ 2 ∧ run P ⟨pc,m⟩ t = some ⟨pc+(get d bank i).length,v⟩ ∧
      Layout w v ∧ Frame [ptr,d] m v := by
  have bi := H.2.1 bank bl bu
  let pos := m bank+m i
  let u := Function.update m ptr pos
  let v := Function.update u d (m pos.toNat)
  have big : 64 ≤ pos.toNat := by dsimp [pos]; omega
  have r1 : run P ⟨pc,m⟩ 1=some ⟨pc+1,u⟩ := by
    change step P ⟨pc,m⟩ = _
    unfold step
    rw [show P.getD pc .halt = .arithmetic .add (reg bank) (reg i) (.direct ptr) from loc 0 (by change 0<2; decide)]
    simp [IntRAM.read,arithmetic,address,u,pos]
  have r2 : step P ⟨pc+1,u⟩ = some ⟨pc+2,v⟩ := by
    unfold step
    rw [show P.getD (pc+1) .halt = .arithmetic .add (ind ptr) (imm 0) (.direct d) from loc 1 (by change 1<2; decide)]
    simp (disch := omega) [IntRAM.read,arithmetic,address,u,v,ptr,Function.update_apply,
      show 0≤pos by dsimp [pos]; omega]
  refine ⟨2,v,le_rfl,by change (run P ⟨pc,m⟩ 1).bind _ = _; rw [r1]; exact r2,?_,?_⟩
  · exact layout_scalar (layout_scalar H (by unfold scalar index; decide : scalar ptr)) dst
  · exact frame_trans (frame_update m _ _) (frame_update u _ _)

private theorem get_cert (d bank i : ℕ) (dst : scalar d) (bl : 32≤bank) (bu : bank≤48)
    (ix : index i=true) : Certified (get d bank i) (fun _ => 2) [ptr,d] := by
  refine ⟨fun _ => rfl,?_⟩
  intro P pc w m loc h
  exact get_run d bank i dst bl bu P pc w m loc h (h.2.2 i (by simpa [index,or_assoc] using ix))

private theorem set_cert (bank i : ℕ) (x : Operand) (bl : 32≤bank) (bu : bank≤48)
    (ix : index i=true) (xs : direct x) : Certified (set bank i x) (fun _ => 2) [ptr] := by
  refine ⟨fun _ => rfl,?_⟩
  intro P pc w m loc H
  have bi := H.2.1 bank bl bu
  have ni : 0≤m i := H.2.2 i (by simpa [index,or_assoc] using ix)
  let pos := m bank+m i
  let u := Function.update m ptr pos
  let v := Function.update u pos.toNat (operand u x)
  have big : 64 ≤ pos.toNat := by dsimp [pos]; omega
  have r1 : run P ⟨pc,m⟩ 1=some ⟨pc+1,u⟩ := by
    change step P ⟨pc,m⟩ = _
    unfold step
    rw [show P.getD pc .halt = .arithmetic .add (reg bank) (reg i) (.direct ptr) from loc 0 (by change 0<2; decide)]
    simp [IntRAM.read,arithmetic,address,u,pos]
  have r2 : step P ⟨pc+1,u⟩ = some ⟨pc+2,v⟩ := by
    unfold step
    rw [show P.getD (pc+1) .halt = .arithmetic .add x (imm 0) (.indirect ptr) from loc 1 (by change 1<2; decide)]
    simp only [read_operand xs]
    simp [IntRAM.read,arithmetic,address,u,v,show 0≤pos by dsimp [pos]; omega]
  refine ⟨2,v,le_rfl,by change (run P ⟨pc,m⟩ 1).bind _ = _; rw [r1]; exact r2,?_,?_⟩
  · exact layout_high (layout_scalar H (by unfold scalar index; decide : scalar ptr)) big
  · exact frame_trans (frame_update m _ _) (frame_high u _ _ big)

private theorem at_head {P pc i tl} (h : At P pc (i::tl)) : P.getD pc .halt=i :=
  h 0 (by simp)
private theorem at_tail {P pc i tl} (h : At P pc (i::tl)) : At P (pc+1) tl := by
  intro n hn
  simpa [List.getD_eq_getElem?_getD,show pc+1+n=pc+(n+1) by omega] using h (n+1) (by simp; omega)

private theorem jump_step {P pc dst m} (f : P.getD pc .halt = .branch .eq (imm 0) (imm 0) dst) :
    step P ⟨pc,m⟩ = some ⟨dst,m⟩ := by unfold step; rw [f]; simp [IntRAM.read,comparison]

private theorem skip_cert (test : Comparison) (x y : Operand) {b B L} (H : Certified b B L)
    (xd : direct x) (yd : direct y) :
    Certified (skipOn test x y b) (fun w => 1+B w) L := by
  have emit (pc : ℕ) : code (skipOn test x y b) pc =
      .branch test x y (pc+1+b.length) :: code b (pc+1) := rfl
  constructor
  · intro pc
    rw [emit,List.length_cons,H.1]; change b.length+1=1+b.length; omega
  intro P pc w m loc safe
  rw [emit] at loc
  have guard : step P ⟨pc,m⟩ =
      some ⟨if comparison test (operand m x) (operand m y) then pc+1+b.length else pc+1,m⟩ := by
    unfold step
    rw [at_head loc]
    simp only [read_operand xd,read_operand yd]
    rfl
  cases h : comparison test (operand m x) (operand m y) with
  | true =>
    refine ⟨1,m,by dsimp; omega,?_,safe,frame_refl m L⟩
    change step P _ = _
    simpa [h,skipOn,Nat.add_assoc] using guard
  | false =>
    obtain ⟨t,v,ht,runB,hs,hf⟩ := H.2 P _ w m (at_tail loc) safe
    have first : run P ⟨pc,m⟩ 1 = some ⟨pc+1,m⟩ := by change step P _ = _; simpa [h] using guard
    exact ⟨1+t,v,Nat.add_le_add_left ht 1,by simpa [skipOn,Nat.add_assoc] using run_add first runB,hs,hf⟩

private def shiftIndex (downward : Bool) (i : ℕ) : Block := bump i (if downward then -1 else 1)
private def payload (downward : Bool) (i : ℕ) (body : Block) :=
  if downward then seq (shiftIndex true i) body else seq body (shiftIndex false i)
private def iterBlock (downward : Bool) (i : ℕ) (body : Block) :=
  if downward then down i (reg span) body else up i (reg span) body
private def loopValue (downward : Bool) (w j : ℕ) : ℤ := if downward then (w:ℤ)-j else j

private theorem frame_loop {L : List ℕ} {i : ℕ} {a b c : Memory}
    (u : Frame (i::L) a b) (v : Frame (i::L) b c) : Frame (i::L) a c :=
  fun k hk hn => (v _ hk hn).trans (u _ hk hn)

private theorem incr_run (P : Program) (pc w i : ℕ) (m : Memory) (desc : Bool)
    (loc : At P pc (code (shiftIndex desc i) pc)) (s : Layout w m) (ix : index i=true)
    (pos : 0≤m i + (if desc then -1 else 1)) :
    let z := m i + (if desc then -1 else 1)
    let v := Function.update m i z
    run P ⟨pc,m⟩ 1 = some ⟨pc+1,v⟩ ∧ Layout w v ∧ Frame [i] m v := by
  refine ⟨?_,layout_index s ix pos,frame_update m i _⟩
  change step P ⟨pc,m⟩ = _
  unfold step
  rw [show P.getD pc .halt = .arithmetic .add (reg i) (imm (if desc then -1 else 1))
    (.direct i) from loc 0 (by change 0<1; decide)]
  simp [IntRAM.read,arithmetic,address]

private theorem payload_len (desc : Bool) (i : ℕ) {b B L} (H : Certified b B L) (pc : ℕ) :
    (code (payload desc i b) pc).length = b.length+1 := by
  cases desc <;> simp [payload,code_seq,H.1,show ∀ d i pc, (code (shiftIndex d i) pc).length=1
    from fun _ _ _ => rfl,Nat.add_comm]
private theorem payload_size (desc : Bool) (i : ℕ) (b : Block) :
    (payload desc i b).length=b.length+1 := by cases desc <;> simp [payload,seq,shiftIndex,bump,ar,op,Nat.add_comm]

private theorem payload_run (desc : Bool) (i : ℕ) {b B L} (H : Certified b B L)
    (ix : index i=true) (fi : i∉L) (P : Program) (pc w j : ℕ) (m : Memory)
    (loc : At P pc (code (payload desc i b) pc)) (safe : Layout w m) (hj : j<w)
    (cur : m i=loopValue desc w j) :
    ∃ t out, t≤B w+1 ∧ run P ⟨pc,m⟩ t = some ⟨pc+(b.length+1),out⟩ ∧ Layout w out ∧
      Frame (i::L) m out ∧ out i=loopValue desc w (j+1) := by
  have ilt : i<64 := by simp [index,productIndex,divisionIndex,lane] at ix; omega
  cases desc with
  | false =>
    change At P pc (code (seq b (shiftIndex false i)) pc) at loc
    rw [code_seq] at loc
    obtain ⟨t,v,ht,bodyRun,sv,frame⟩ := H.2 P _ w m (at_left loc) safe
    have right := at_right loc
    rw [H.1] at right
    have same := frame i ilt fi
    have hv : v i=(j:ℤ) := same.trans cur
    obtain ⟨inc,ss,ff⟩ := incr_run P _ w i v false right sv ix (by simp [hv]; omega)
    refine ⟨t+1,_,by omega,by simpa [Nat.add_assoc] using run_add bodyRun inc,ss,?_,?_⟩
    · intro k hk hn
      simp only [List.mem_cons,not_or] at hn
      exact (ff k hk (by simpa using hn.1)).trans (frame k hk hn.2)
    · simp [loopValue,hv]
  | true =>
    change At P pc (code (seq (shiftIndex true i) b) pc) at loc
    rw [code_seq] at loc
    have mi : m i=(w:ℤ)-j := cur
    have pos : 0≤m i+(if true then -1 else 1) := by simp [mi]; omega
    obtain ⟨inc,ss,ff⟩ := incr_run P pc w i m true (at_left loc) safe ix pos
    have right : At P (pc+1) (code b (pc+1)) := at_right loc
    obtain ⟨t,v,ht,bodyRun,sv,frame⟩ := H.2 P _ w _ right ss
    refine ⟨1+t,v,by omega,?_,sv,?_,?_⟩
    · rw [show pc+(b.length+1)=pc+1+b.length by omega]
      exact run_add inc bodyRun
    · intro k hk hn
      simp only [List.mem_cons,not_or] at hn
      exact (frame k hk hn.2).trans (ff k hk (by simpa using hn.1))
    · rw [frame _ ilt fi]
      simp [loopValue,mi]
      omega

private def endTest (d : Bool) := if d then Comparison.le else Comparison.ge
private def endRight (d : Bool) : Operand := if d then imm 0 else reg span
private def firstVal (d : Bool) : Operand := if d then reg span else imm 0

private theorem iter_size (desc : Bool) (i : ℕ) (b : Block) :
    (iterBlock desc i b).length = b.length+4 := by
  cases desc <;> simp [iterBlock,up,down,blocks,seq,empty,loopUntil,put,bump,ar,op] <;> omega
private theorem iter_code (desc : Bool) (i : ℕ) (b : Block) (pc : ℕ) :
    code (iterBlock desc i b) pc =
      .arithmetic .add (firstVal desc) (imm 0) (.direct i) ::
      .branch (endTest desc) (reg i) (endRight desc) (pc+(b.length+4)) ::
      code (payload desc i b) (pc+2) ++ [.branch .eq (imm 0) (imm 0) (pc+1)] := by
  cases desc <;> simp [code,iterBlock,up,down,blocks,seq,empty,loopUntil,payload,firstVal,endTest,
    endRight,shiftIndex,put,bump,ar,op,deterministicCode,jump,List.map_append,Nat.add_assoc,
    Nat.add_comm,Nat.add_left_comm]

private theorem iter_cert (desc : Bool) (i : ℕ) {b B L} (H : Certified b B L)
    (ix : index i=true) (fi : i∉L) :
    Certified (iterBlock desc i b) (fun w => 2+w*(3+B w)) (i::L) := by
  constructor
  · intro pc
    simp [iter_code,payload_len desc i H,iter_size]
  intro P pc w m loc safe
  rw [iter_code] at loc
  let u := Function.update m i (loopValue desc w 0)
  have init : run P ⟨pc,m⟩ 1 = some ⟨pc+1,u⟩ := by
    change step P ⟨pc,m⟩ = _
    unfold step
    rw [at_head loc]
    cases desc <;> simp [IntRAM.read,arithmetic,address,firstVal,loopValue,u,safe.1]
  have start : Layout w u := layout_index safe ix (by cases desc <;> simp [loopValue])
  have after := at_tail (at_tail loc)
  have bodyLoc : At P (pc+2) (code (payload desc i b) (pc+2)) := at_left after
  have back := at_head (at_right after)
  rw [payload_len desc i H] at back
  have guard (v : Memory) (j : ℕ) (sv : Layout w v) (hidx : v i=loopValue desc w j) (hj : j≤w) :
      step P ⟨pc+1,v⟩ = some ⟨if j=w then pc+(b.length+4) else pc+2,v⟩ := by
    unfold step
    rw [at_head (at_tail loc)]
    cases desc <;> simp [IntRAM.read,comparison,endTest,endRight,loopValue,sv.1] at hidx ⊢ <;>
      rw [hidx] <;> split_ifs <;> simp_all <;> omega
  have stages (j : ℕ) (hj : j≤w) :
      ∃ t v, t≤1+j*(3+B w) ∧ run P ⟨pc,m⟩ t = some ⟨pc+1,v⟩ ∧ Layout w v ∧
        Frame (i::L) m v ∧ v i=loopValue desc w j := by
    induction j with
    | zero =>
      refine ⟨1,u,by omega,init,start,?_,by simp [u]⟩
      intro k _ ne
      exact Function.update_of_ne (fun eq => ne (List.mem_cons.mpr (.inl eq))) ..
    | succ j ih =>
      have lt : j<w := by omega
      obtain ⟨t,v,ht,r,sv,frame,ind⟩ := ih (by omega)
      have pass : run P ⟨pc+1,v⟩ 1 = some ⟨pc+2,v⟩ := by change step P _ = _; simpa [lt.ne] using guard v j sv ind (by omega)
      obtain ⟨tb,z,htb,rb,sz,fz,indz⟩ := payload_run desc i H ix fi P _ w j v bodyLoc sv lt ind
      have jb : run P ⟨pc+2+(b.length+1),z⟩ 1 = some ⟨pc+1,z⟩ := jump_step back
      refine ⟨((t+1)+tb)+1,z,?_,run_add (run_add (run_add r pass) rb) jb,sz,frame_loop frame fz,indz⟩
      rw [Nat.succ_mul]
      omega
  obtain ⟨t,v,ht,r,sv,frame,ind⟩ := stages w le_rfl
  have quit : run P ⟨pc+1,v⟩ 1 = some ⟨pc+(b.length+4),v⟩ := by change step P _ = _; simpa using guard v w sv ind le_rfl
  exact ⟨t+1,v,by dsimp; omega,by simpa [iter_size] using run_add r quit,sv,frame⟩

private structure Bound (b : Block) where
  ticks : ℕ → ℕ
  changes : List ℕ
  valid : Certified b ticks changes
private def nilB : Bound empty := ⟨_,_,empty_cert⟩
private def consB {a b} (x : Bound a) (y : Bound b) : Bound (seq a b) :=
  ⟨_,_,seq_cert x.valid y.valid⟩
private def branchB {b} (t : Comparison) (a c : Operand) (x : Bound b)
    (ha : direct a) (hc : direct c) : Bound (skipOn t a c b) :=
  ⟨_,_,skip_cert t a c x.valid ha hc⟩
private def loopB (d : Bool) (i : ℕ) {b} (x : Bound b)
    (ix : index i=true) (fresh : i∉x.changes) : Bound (iterBlock d i b) :=
  ⟨_,_,iter_cert d i x.valid ix fresh⟩
private def arB (op : Arithmetic) (d : ℕ) (x y : Operand) (h : op≠.div) (hs : scalar d)
    (hx : direct x) (hy : direct y) : Bound (ar op d x y) := ⟨_,_,op_cert op h d hs x y hx hy⟩
private def getB (d bank i : ℕ) (hs : scalar d) (lo : 32≤bank) (hi : bank≤48)
    (ix : index i=true) : Bound (get d bank i) := ⟨_,_,get_cert d bank i hs lo hi ix⟩
private def setB (bank i : ℕ) (x : Operand) (lo : 32≤bank) (hi : bank≤48)
    (ix : index i=true) (hx : direct x) : Bound (set bank i x) := ⟨_,_,set_cert bank i x lo hi ix hx⟩

private def legalBank (b : ℕ) : Prop := 32≤b ∧ b≤48
-- Derived certificates.
private def clearB (dest : ℕ) (hdest : legalBank dest) : Bound (clearWord dest) :=

    (loopB false lane (setB dest lane (imm 0) hdest.1 hdest.2 (by decide) trivial) (by decide) (of_decide_eq_true rfl))

private def copyB (a dest : ℕ) (ha : legalBank a) (hdest : legalBank dest) : Bound (copyWord a dest) :=

    (loopB false lane
    (consB (getB xDigit a lane (by unfold scalar index; decide) ha.1 ha.2 (by decide))
    (consB (setB dest lane (reg xDigit) hdest.1 hdest.2 (by decide) trivial) nilB)) (by decide) (of_decide_eq_true rfl))

private def shiftB (a : ℕ) (low : Operand) (ha : legalBank a) (hlow : direct low) : Bound (shiftOne a low) :=

    (consB (arB .add carry (low) (imm 0) (by decide) (by unfold scalar index; decide) hlow trivial)
    (consB
    (loopB false lane
    (consB (getB xDigit a lane (by unfold scalar index; decide) ha.1 ha.2 (by decide))
    (consB (setB a lane (reg carry) ha.1 ha.2 (by decide) trivial)
    (consB (arB .add carry (reg xDigit) (imm 0) (by decide) (by unfold scalar index; decide) trivial trivial) nilB))) (by decide) (of_decide_eq_true rfl)) nilB))

private def compareB (a b : ℕ) (ha : legalBank a) (hb : legalBank b) : Bound (compareWords a b) :=

    (consB (arB .add ord (imm 0) (imm 0) (by decide) (by unfold scalar index; decide) trivial trivial)
    (consB
    (loopB false lane
    (consB (getB xDigit a lane (by unfold scalar index; decide) ha.1 ha.2 (by decide))
    (consB (getB yDigit b lane (by unfold scalar index; decide) hb.1 hb.2 (by decide))
    (consB
    (branchB .eq (reg xDigit) (reg yDigit) (arB .sub ord (reg xDigit) (reg yDigit) (by decide) (by unfold scalar index; decide) trivial trivial) trivial trivial) nilB))) (by decide) (of_decide_eq_true rfl)) nilB))

private def combineB (sub : Bool) (a b dest : ℕ) (ha : legalBank a) (hb : legalBank b) (hdest : legalBank dest) : Bound (combine sub a b dest) :=
  match sub with
  | false =>
    (consB (arB .add carry (imm 0) (imm 0) (by decide) (by unfold scalar index; decide) trivial trivial)
    (consB
    (loopB false lane
    (consB (getB xDigit a lane (by unfold scalar index; decide) ha.1 ha.2 (by decide))
    (consB (getB yDigit b lane (by unfold scalar index; decide) hb.1 hb.2 (by decide))
    (consB
    (consB (arB .add value (reg xDigit) (reg yDigit) (by decide) (by unfold scalar index; decide) trivial trivial)
    (consB (arB .add value (reg value) (reg carry) (by decide) (by unfold scalar index; decide) trivial trivial)
    (consB (arB .add carry (imm 0) (imm 0) (by decide) (by unfold scalar index; decide) trivial trivial)
    (consB
    (branchB .lt (reg value) (imm 2)
    (consB (arB .add value (reg value) (imm (-2)) (by decide) (by unfold scalar index; decide) trivial trivial)
    (consB (arB .add carry (imm 1) (imm 0) (by decide) (by unfold scalar index; decide) trivial trivial) nilB)) trivial trivial) nilB))))
    (consB (setB dest lane (reg value) hdest.1 hdest.2 (by decide) trivial) nilB)))) (by decide) (of_decide_eq_true rfl)) nilB))
  | true =>
    (consB (arB .add carry (imm 0) (imm 0) (by decide) (by unfold scalar index; decide) trivial trivial)
    (consB
    (loopB false lane
    (consB (getB xDigit a lane (by unfold scalar index; decide) ha.1 ha.2 (by decide))
    (consB (getB yDigit b lane (by unfold scalar index; decide) hb.1 hb.2 (by decide))
    (consB
    (consB (arB .sub value (reg xDigit) (reg yDigit) (by decide) (by unfold scalar index; decide) trivial trivial)
    (consB (arB .sub value (reg value) (reg carry) (by decide) (by unfold scalar index; decide) trivial trivial)
    (consB (arB .add carry (imm 0) (imm 0) (by decide) (by unfold scalar index; decide) trivial trivial)
    (consB
    (branchB .ge (reg value) (imm 0)
    (consB (arB .add value (reg value) (imm 2) (by decide) (by unfold scalar index; decide) trivial trivial)
    (consB (arB .add carry (imm 1) (imm 0) (by decide) (by unfold scalar index; decide) trivial trivial) nilB)) trivial trivial) nilB))))
    (consB (setB dest lane (reg value) hdest.1 hdest.2 (by decide) trivial) nilB)))) (by decide) (of_decide_eq_true rfl)) nilB))

private def multiplyB (a b dest : ℕ) (ha : legalBank a) (hb : legalBank b) (hdest : legalBank dest) : Bound (multiply a b dest) :=

    (consB (clearB accumulator (by unfold legalBank; decide))
    (consB (copyB a term ha (by unfold legalBank; decide))
    (consB
    (loopB false productIndex
    (consB (getB outerBit b productIndex (by unfold scalar index; decide) hb.1 hb.2 (by decide))
    (consB
    (branchB .eq (reg outerBit) (imm 0) (combineB false accumulator term accumulator (by unfold legalBank; decide) (by unfold legalBank; decide) (by unfold legalBank; decide)) trivial trivial)
    (consB (shiftB term (imm 0) (by unfold legalBank; decide) trivial) nilB))) (by decide) (of_decide_eq_true rfl))
    (consB (copyB accumulator dest (by unfold legalBank; decide) hdest) nilB))))

private def divideB (a b : ℕ) (ha : legalBank a) (hb : legalBank b) : Bound (divide a b) :=

    (consB (clearB quotient (by unfold legalBank; decide))
    (consB (clearB residue (by unfold legalBank; decide))
    (consB
    (loopB true divisionIndex
    (consB (getB outerBit a divisionIndex (by unfold scalar index; decide) ha.1 ha.2 (by decide))
    (consB (shiftB residue (reg outerBit) (by unfold legalBank; decide) trivial)
    (consB (compareB residue b (by unfold legalBank; decide) hb)
    (consB
    (branchB .lt (reg ord) (imm 0)
    (consB (combineB true residue b residue (by unfold legalBank; decide) hb (by unfold legalBank; decide))
    (consB (setB quotient divisionIndex (imm 1) (by decide) (by decide) (by decide) trivial) nilB)) trivial trivial) nilB)))) (by decide) (of_decide_eq_true rfl)) nilB)))

private def mulReduceB (a b dest : ℕ) (ha : legalBank a) (hb : legalBank b) (hdest : legalBank dest) : Bound (mulReduce a b dest) :=

    (consB (multiplyB a b product ha hb (by unfold legalBank; decide))
    (consB (divideB product modulus (by unfold legalBank; decide) (by unfold legalBank; decide))
    (consB (copyB residue dest (by unfold legalBank; decide) hdest) nilB)))


private theorem invoke {b} (C : Bound b) (P : Program) (pc w : ℕ) (m : Memory)
    (loc : Timing.Occurs P pc b) (safe : Layout w m) :
    ∃ t out, t≤C.ticks w ∧ run P ⟨pc,m⟩ t = some ⟨pc+b.length,out⟩ ∧ Layout w out := by
  have h : At P pc (code b pc) := by
    intro i hi
    rw [C.valid.1] at hi
    exact loc ⟨i,hi⟩
  obtain ⟨t,out,ht,r,ok,_⟩ := C.valid.2 P pc w m h safe
  exact ⟨t,out,ht,r,ok⟩

/-- The whole shift-and-add program runs within this quadratic instruction bound
for every content of its input arrays and all enabled embedded branches. -/
theorem multiply_run_bound (P : Program) (pc w a b dest : ℕ) (m : Memory)
    (ha : 32≤a ∧ a≤48) (hb : 32≤b ∧ b≤48) (hd : 32≤dest ∧ dest≤48)
    (loc : Timing.Occurs P pc (multiply a b dest)) (safe : Layout w m) :
    ∃ t out, t≤8+31*w+23*w^2 ∧ run P ⟨pc,m⟩ t = some ⟨pc+(multiply a b dest).length,out⟩ ∧
      Layout w out := by
  have h := invoke (multiplyB a b dest ha hb hd) P pc w m loc safe
  have eq : (multiplyB a b dest ha hb hd).ticks w = 8+31*w+23*w^2 := by
    dsimp [multiplyB,clearB,copyB,combineB,shiftB,consB,nilB,arB,getB,setB,loopB,branchB]
    ring
  simpa only [eq] using h

/-- The whole restoring long division block, including comparison, conditional
subtraction, quotient stores, shifts and initial clears, takes quadratic time. -/
theorem divide_run_bound (P : Program) (pc w a b : ℕ) (m : Memory)
    (ha : 32≤a ∧ a≤48) (hb : 32≤b ∧ b≤48)
    (loc : Timing.Occurs P pc (divide a b)) (safe : Layout w m) :
    ∃ t out, t≤6+27*w+32*w^2 ∧ run P ⟨pc,m⟩ t = some ⟨pc+(divide a b).length,out⟩ ∧
      Layout w out := by
  have h := invoke (divideB a b ha hb) P pc w m loc safe
  have eq : (divideB a b ha hb).ticks w = 6+27*w+32*w^2 := by
    dsimp [divideB,clearB,compareB,combineB,shiftB,consB,nilB,arB,getB,setB,loopB,branchB]
    ring
  simpa only [eq] using h

/-- A complete multiplication followed by restoring reduction and copying the
remainder back to the destination. The bound includes every indirect access. -/
theorem mulReduce_run_bound (P : Program) (pc w a b dest : ℕ) (m : Memory)
    (ha : 32≤a ∧ a≤48) (hb : 32≤b ∧ b≤48) (hd : 32≤dest ∧ dest≤48)
    (loc : Timing.Occurs P pc (mulReduce a b dest)) (safe : Layout w m) :
    ∃ t out, t≤16+65*w+55*w^2 ∧
      run P ⟨pc,m⟩ t = some ⟨pc+(mulReduce a b dest).length,out⟩ ∧ Layout w out := by
  have h := invoke (mulReduceB a b dest ha hb hd) P pc w m loc safe
  have eq : (mulReduceB a b dest ha hb hd).ticks w = 16+65*w+55*w^2 := by
    dsimp [mulReduceB,multiplyB,divideB,clearB,copyB,compareB,combineB,shiftB,consB,nilB,
      arB,getB,setB,loopB,branchB]
    ring
  simpa only [eq] using h

-- The static sublist is checked against the actual emitted multiplication and division instructions.
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1600000 in
private theorem firstModularProduct : Timing.Occurs attemptProgram 122 (mulReduce power base power) := by
  unfold Timing.Occurs
  decide

/-- The first full modular product of the actual deterministic attempt, from entry
to return, has a bound independent of the generator and the contents of the arrays. -/
theorem attempt_modular_product (w : ℕ) (m : Memory) (safe : Layout w m) :
    ∃ t out, t≤16+65*w+55*w^2 ∧ run attemptProgram ⟨122,m⟩ t =
      some ⟨122+(mulReduce power base power).length,out⟩ ∧ Layout w out :=
  mulReduce_run_bound _ _ _ _ _ _ m (by decide) (by decide) (by decide) firstModularProduct safe

end TwoSquaresMachine.BlockTime

namespace TwoSquaresMachine.InputRelocation

open ANTLocal.IntRAM Assembly
open ANTLocal.RandomIntRAM (deterministicCode)

def instructions (pc : ℕ) : Program :=
  [.branch .lt (reg 1) (imm 2) (pc+5),
    .arithmetic .add (ind 1) (imm 0) (.indirect 0),
    .arithmetic .add (reg 0) (imm (-1)) (.direct 0),
    .arithmetic .add (reg 1) (imm (-1)) (.direct 1),
    .branch .eq (imm 0) (imm 0) pc]

/-- The input copy loop starts at this displacement in setup. -/
def displacement (random : Bool) : ℕ := if random then 2 else 4

/-- The exact instruction window in setup, including jump targets, implements
the backward overlapping relocation loop. -/
theorem setup_fetch (random : Bool) (pc : ℕ) (j : Fin 5) :
    (deterministicCode ((setup random).emit pc)).getD (displacement random+j.val) .halt =
      (instructions (pc+displacement random)).getD j.val .halt := by
  cases random <;> fin_cases j <;> rfl

private structure Invariant (orig : Memory) (last i : ℕ) (mem : Memory) : Prop where
  source : mem 1 = (i : ℤ)
  dest : mem 0 = (i+256 : ℕ)
  remaining : ∀ j, 2 ≤ j → j ≤ i → mem j = orig j
  copied : ∀ j, i < j → j ≤ last → mem (j+256) = orig j

private theorem append_run {P : Program} {s t u : State} {m n : ℕ}
    (h : run P s m = some t) (k : run P t n = some u) : run P s (m+n) = some u := by
  have comp (j : ℕ) : run P s (m+j) = run P t j := by
    induction j with
    | zero => exact h
    | succ j ih => simp [run, ih]
  rw [comp, k]

private theorem cycle {P : Program} {pc : ℕ} {orig m : Memory} {last i : ℕ}
    (fetch : ∀ j : Fin 5, P.getD (pc+j.val) .halt = (instructions pc).getD j.val .halt)
    (hi : 2 ≤ i) (inv : Invariant orig last i m) :
    ∃ m', run P ⟨pc,m⟩ 5 = some ⟨pc,m'⟩ ∧ Invariant orig last (i-1) m' := by
  let m1 := Function.update m (i+256) (orig i)
  let m2 := Function.update m1 0 (i-1+256 : ℕ)
  let m3 := Function.update m2 1 (i-1 : ℕ)
  have runner {n : ℕ} {s t u : State} (a : run P s n = some t)
      (b : step P t = some u) : run P s (n+1) = some u := by simp [run,a,b]
  have t0 : run P ⟨pc,m⟩ 0 = some ⟨pc,m⟩ := rfl
  have t1 : run P ⟨pc,m⟩ 1 = some ⟨pc+1,m⟩ := by
    apply runner t0
    unfold step
    rw [show P.getD pc .halt = .branch .lt (reg 1) (imm 2) (pc+5) from fetch 0]
    simp [IntRAM.read, comparison, inv.source]
    omega
  have t2 : run P ⟨pc,m⟩ 2 = some ⟨pc+2,m1⟩ := by
    apply runner t1
    unfold step
    rw [show P.getD (pc+1) .halt = .arithmetic .add (ind 1) (imm 0) (.indirect 0) from fetch 1]
    have hp : 0 ≤ (i : ℤ) + 256 := by omega
    have hn : ((i : ℤ) + 256).toNat = i+256 := by omega
    simp [IntRAM.read, arithmetic, address, inv.dest, inv.source, m1, inv.remaining i hi le_rfl,
      hp, hn, Nat.add_assoc]
  have t3 : run P ⟨pc,m⟩ 3 = some ⟨pc+3,m2⟩ := by
    apply runner t2
    unfold step
    rw [show P.getD (pc+2) .halt = .arithmetic .add (reg 0) (imm (-1)) (.direct 0) from fetch 2]
    have hm : m1 0 = (i+256 : ℕ) := by
      simp (disch := omega) [m1, Function.update_apply, inv.dest]
    have he : ((i+256 : ℕ) : ℤ) + -1 = ((i-1+256 : ℕ) : ℤ) := by omega
    simp only [IntRAM.read, arithmetic, address, hm]
    change some (⟨pc+3, Function.update m1 0 (((i+256 : ℕ) : ℤ) + -1)⟩ : State) = some ⟨pc+3,m2⟩
    rw [he]
  have t4 : run P ⟨pc,m⟩ 4 = some ⟨pc+4,m3⟩ := by
    apply runner t3
    unfold step
    rw [show P.getD (pc+3) .halt = .arithmetic .add (reg 1) (imm (-1)) (.direct 1) from fetch 3]
    have hm : m2 1 = (i : ℤ) := by
      simp (disch := omega) [m2, m1, Function.update_apply, inv.source]
    have he : (i : ℤ) + -1 = ((i-1 : ℕ) : ℤ) := by omega
    simp only [IntRAM.read, arithmetic, address, hm]
    change some (⟨pc+4, Function.update m2 1 ((i : ℤ) + -1)⟩ : State) = some ⟨pc+4,m3⟩
    rw [he]
  have t5 : run P ⟨pc,m⟩ 5 = some ⟨pc,m3⟩ := by
    apply runner t4
    unfold step
    rw [show P.getD (pc+4) .halt = .branch .eq (imm 0) (imm 0) pc from fetch 4]
    simp [IntRAM.read, comparison]
  refine ⟨m3, t5, ?_⟩
  refine ⟨by simp [m3], by simp [m3,m2], ?_, ?_⟩
  · intro j hj hji
    simpa (disch := omega) [m3, m2, m1, Function.update_apply, show j ≠ 1 by omega,
      show j ≠ 0 by omega, show j ≠ i+256 by omega] using inv.remaining j hj (by omega)
  · intro j hj hjLast
    by_cases he : j = i
    · subst j
      simp (disch := omega) [m3, m2, m1, Function.update_apply]
    · simpa (disch := omega) [m3, m2, m1, Function.update_apply, show j+256 ≠ 1 by omega,
        show j+256 ≠ 0 by omega, show j+256 ≠ i+256 by omega] using
        inv.copied j (by omega) hjLast

/-- Exact instruction count and memory effect of the overlapping input move,
for any initial encoded length. Backward copying works for lengths greater
than 256 as well as for short inputs. -/
theorem run_relocation {P : Program} {pc last : ℕ} {orig m : Memory}
    (fetch : ∀ j : Fin 5, P.getD (pc+j.val) .halt = (instructions pc).getD j.val .halt)
    (hlast : 1 ≤ last) (hs : m 1 = (last : ℤ)) (hd : m 0 = (last+256 : ℕ))
    (hin : ∀ j, 2 ≤ j → j ≤ last → m j = orig j) :
    ∃ m', run P ⟨pc,m⟩ (5*(last-1)+1) = some ⟨pc+5,m'⟩ ∧
      m' 0 = 257 ∧ m' 1 = 1 ∧ ∀ j, 2 ≤ j → j ≤ last → m' (j+256) = orig j := by
  have full (j : ℕ) (hj : j ≤ last-1) :
      ∃ t, run P ⟨pc,m⟩ (5*j) = some ⟨pc,t⟩ ∧ Invariant orig last (last-j) t := by
    induction j with
    | zero => exact ⟨m, by simp [run], by simpa using (⟨hs, hd, hin, by omega⟩ : Invariant orig last last m)⟩
    | succ j ih =>
      obtain ⟨t, hr, hiMem⟩ := ih (by omega)
      obtain ⟨t', hstep, ht'⟩ := cycle fetch (by omega) hiMem
      refine ⟨t', by simpa [Nat.mul_succ] using append_run hr hstep, ?_⟩
      simpa [Nat.sub_sub] using ht'
  obtain ⟨t, hr, ht⟩ := full (last-1) le_rfl
  have he : last - (last-1) = 1 := by omega
  rw [he] at ht
  have endStep : step P ⟨pc,t⟩ = some ⟨pc+5,t⟩ := by
    unfold step
    rw [show P.getD pc .halt = .branch .lt (reg 1) (imm 2) (pc+5) from fetch 0]
    norm_num [IntRAM.read, comparison, ht.source]
  exact ⟨t, append_run hr (show run P ⟨pc,t⟩ 1 = some ⟨pc+5,t⟩ from endStep),
    ht.dest, ht.source, fun j hj hjLast ↦ ht.copied j (by omega) hjLast⟩

end TwoSquaresMachine.InputRelocation

namespace TwoSquaresMachine.InputRelocation

open ANTLocal.IntRAM Assembly
open ANTLocal.RandomIntRAM (deterministicCode)

private def setupInput (random : Bool) (p g : ℤ) : List ℤ :=
  if random then [p] else [p,g]

private def initialization (random : Bool) : Program :=
  if random then
    [.arithmetic .add (reg 2) (imm 2) (.direct 1),
      .arithmetic .add (reg 1) (imm 256) (.direct 0)]
  else
    [.arithmetic .add (reg 2) (imm 4) (.direct 0),
      .arithmetic .add (reg 2) (ind 0) (.direct 1),
      .arithmetic .add (reg 1) (imm 4) (.direct 1),
      .arithmetic .add (reg 1) (imm 256) (.direct 0)]

private theorem init_fetch (random : Bool) (pc : ℕ) (j : Fin (displacement random)) :
    (deterministicCode ((setup random).emit pc)).getD j.val .halt =
      (initialization random).getD j.val .halt := by
  cases random <;> fin_cases j <;> rfl

private theorem inputCount (random : Bool) (p g : ℤ) :
    (serialize (setupInput random p g)).length =
      if random then (binaryDigits p.natAbs).length + 3
      else (binaryDigits p.natAbs).length + (binaryDigits g.natAbs).length + 5 := by
  cases random <;> simp [setupInput, serialize, serializeInteger] <;> omega

private theorem readFirstLength (random : Bool) (p g : ℤ) :
    inputMemory (setupInput random p g) 2 = ((binaryDigits p.natAbs).length : ℤ) := by
  cases random <;> rfl

private theorem readSecondLength (p g : ℤ) :
    inputMemory (setupInput false p g) ((binaryDigits p.natAbs).length + 4) =
      ((binaryDigits g.natAbs).length : ℤ) := by
  let pbits := (binaryDigits p.natAbs).map Int.ofNat
  have hd : pbits.length = (binaryDigits p.natAbs).length := by simp [pbits]
  have serialized : serialize (setupInput false p g) =
      2 :: (if p < 0 then 1 else 0) :: (pbits.length : ℤ) ::
      (pbits ++ serializeInteger g) := by
    simp [setupInput, serialize, serializeInteger, pbits]
  rw [inputMemory, serialized, ← hd]
  change ((pbits ++ serializeInteger g).getD (pbits.length+1) 0) = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_succ _),
    show pbits.length + 1 - pbits.length = 1 by omega]
  rfl

private theorem next_run {P : Program} {s t u : State} {n : ℕ}
    (h : run P s n = some t) (k : step P t = some u) : run P s (n+1) = some u := by
  simp [run,h,k]

private theorem addRead {P : Program} {pc a dst : ℕ} {m : Memory} {c : ℤ}
    (h : P.getD pc .halt = .arithmetic .add (reg a) (imm c) (.direct dst)) :
    step P ⟨pc,m⟩ = some ⟨pc+1, Function.update m dst (m a+c)⟩ := by
  unfold step
  rw [h]
  simp [IntRAM.read, arithmetic, address]

private theorem initializeInput {P : Program} {pc : ℕ} (random : Bool) (p g : ℤ)
    (fetch : ∀ j : Fin (displacement random),
      P.getD (pc+j.val) .halt = (initialization random).getD j.val .halt) :
    let orig := inputMemory (setupInput random p g)
    let last := (serialize (setupInput random p g)).length-1
    ∃ m, run P ⟨pc,orig⟩ (displacement random) = some ⟨pc+displacement random,m⟩ ∧
      m 1 = (last : ℤ) ∧ m 0 = (last+256 : ℕ) ∧ ∀ j, 2 ≤ j → m j = orig j := by
  let w := (binaryDigits p.natAbs).length
  let u := (binaryDigits g.natAbs).length
  cases random with
  | true =>
    let orig := inputMemory (setupInput true p g)
    let m1 := Function.update orig 1 ((w+2 : ℕ) : ℤ)
    let m2 := Function.update m1 0 ((w+2+256 : ℕ) : ℤ)
    have hw : orig 2 = (w : ℤ) := readFirstLength true p g
    have hn : (serialize (setupInput true p g)).length - 1 = w+2 := by
      simp [inputCount,w] <;> omega
    have h1 : run P ⟨pc,orig⟩ 1 = some ⟨pc+1,m1⟩ := by
      exact next_run rfl (by simpa [hw, m1] using addRead (m := orig) (fetch ⟨0, by decide⟩))
    have h2 : run P ⟨pc,orig⟩ 2 = some ⟨pc+2,m2⟩ := by
      apply next_run h1
      simpa [m2,m1,Nat.cast_add] using addRead (m := m1) (fetch ⟨1, by decide⟩)
    refine ⟨m2, h2, ?_, ?_, ?_⟩
    · simp [hn,m2,m1]
    · simp [hn,m2]
    · intro j hj
      simp (disch := omega) [m2,m1,Function.update_apply, orig]
  | false =>
    let orig := inputMemory (setupInput false p g)
    let m1 := Function.update orig 0 ((w+4 : ℕ) : ℤ)
    let m2 := Function.update m1 1 ((w+u : ℕ) : ℤ)
    let m3 := Function.update m2 1 ((w+u+4 : ℕ) : ℤ)
    let m4 := Function.update m3 0 ((w+u+4+256 : ℕ) : ℤ)
    have hw : orig 2 = (w : ℤ) := readFirstLength false p g
    have hu : orig (w+4) = (u : ℤ) := readSecondLength p g
    have hn : (serialize (setupInput false p g)).length - 1 = w+u+4 := by
      simp [inputCount,w,u] <;> omega
    have h1 : run P ⟨pc,orig⟩ 1 = some ⟨pc+1,m1⟩ := by
      exact next_run rfl (by simpa [hw,m1] using addRead (m := orig) (fetch ⟨0, by decide⟩))
    have h2 : run P ⟨pc,orig⟩ 2 = some ⟨pc+2,m2⟩ := by
      apply next_run h1
      unfold step
      rw [show P.getD (pc+1) .halt = .arithmetic .add (reg 2) (ind 0) (.direct 1) from fetch ⟨1, by decide⟩]
      have hi : 0 ≤ (w : ℤ) + 4 := by omega
      have hNat : ((w : ℤ) + 4).toNat = w+4 := by omega
      have hm : m1 (w+4) = orig (w+4) := by
        simp (disch := omega) [m1,Function.update_apply]
      simp [IntRAM.read, arithmetic, address, m2, m1, hw, hi, hNat, hm, hu, Function.update_apply,
        Nat.add_assoc]
    have h3 : run P ⟨pc,orig⟩ 3 = some ⟨pc+3,m3⟩ := by
      apply next_run h2
      simpa [m3,m2,Nat.cast_add] using addRead (m := m2) (fetch ⟨2, by decide⟩)
    have h4 : run P ⟨pc,orig⟩ 4 = some ⟨pc+4,m4⟩ := by
      apply next_run h3
      simpa [m4,m3,Nat.cast_add] using addRead (m := m3) (fetch ⟨3, by decide⟩)
    refine ⟨m4, h4, ?_, ?_, ?_⟩
    · simp [hn,m4,m3]
    · simp [hn,m4]
    · intro j hj
      simp (disch := omega) [m4,m3,m2,m1,Function.update_apply, orig]

/-- From canonical encoded input, the initialization and relocation prefix
actually runs the stated linear number of instructions and places the digit
count and all remaining input fields starting at address 258. -/
theorem setup_relocates (P : Program) (pc : ℕ) (random : Bool) (p g : ℤ)
    (loc : ∀ j < displacement random + 5,
      P.getD (pc+j) .halt = (deterministicCode ((setup random).emit pc)).getD j .halt) :
    let args := if random then [p] else [p,g]
    let n := (serialize args).length
    ∃ m, run P ⟨pc, inputMemory args⟩ (displacement random + (5*(n-2)+1)) =
        some ⟨pc+displacement random+5,m⟩ ∧
      m 0 = 257 ∧ m 1 = 1 ∧
      m 258 = ((binaryDigits p.natAbs).length : ℤ) ∧
      ∀ j, 2 ≤ j → j < n → m (j+256) = inputMemory args j := by
  let args := setupInput random p g
  let n := (serialize args).length
  let last := n-1
  have hi (j : Fin (displacement random)) :
      P.getD (pc+j.val) .halt = (initialization random).getD j.val .halt :=
    (loc j.val (by omega)).trans (init_fetch random pc j)
  obtain ⟨m,hs,h1,h0,hkeep⟩ := initializeInput random p g hi
  have hf (j : Fin 5) :
      P.getD (pc+displacement random+j.val) .halt =
        (instructions (pc+displacement random)).getD j.val .halt := by
    rw [Nat.add_assoc, loc (displacement random+j.val) (by omega), setup_fetch]
  have hn : 3 ≤ n := by
    unfold n args
    rw [inputCount]
    cases random <;> simp
  obtain ⟨m',hr,h0',h1',hpoly⟩ :=
    run_relocation hf (by omega : 1 ≤ last) h1 h0 (fun j h _ => hkeep j h)
  have hFuel : last-1 = n-2 := by omega
  rw [hFuel] at hr
  refine ⟨m', append_run hs hr, h0', h1', ?_, ?_⟩
  · exact (hpoly 2 le_rfl (by omega)).trans (readFirstLength random p g)
  · intro j h hj
    change j < n at hj
    exact hpoly j h (by omega)

/-- The actual two-squares attempt relocates its two encoded inputs before
decoding the digit arrays. -/
theorem attempt_relocates (p g : ℤ) :
    let n := (serialize [p,g]).length
    ∃ m, run attemptProgram ⟨0, inputMemory [p,g]⟩ (4 + (5*(n-2)+1)) =
        some ⟨9,m⟩ ∧
      m 0 = 257 ∧ m 1 = 1 ∧
      m 258 = ((binaryDigits p.natAbs).length : ℤ) ∧
      ∀ j, 2 ≤ j → j < n → m (j+256) = inputMemory [p,g] j := by
  apply setup_relocates attemptProgram 0 false p g
  have atPrefix (i : Fin 9) :
      attemptProgram.getD (0+i.val) .halt =
        (deterministicCode ((setup false).emit 0)).getD i.val .halt := by
    fin_cases i <;> rfl
  exact fun j hj ↦ atPrefix ⟨j,hj⟩

/-- The deterministic opening prefix of the randomized program relocates
the canonical encoding of its sole input before any random bit is drawn. -/
theorem randomized_prefix_relocates (p : ℤ) :
    let n := (serialize [p]).length
    ∃ m, run (deterministicCode randomizedProgram) ⟨0, inputMemory [p]⟩ (2 + (5*(n-2)+1)) =
        some ⟨7,m⟩ ∧
      m 0 = 257 ∧ m 1 = 1 ∧
      m 258 = ((binaryDigits p.natAbs).length : ℤ) ∧
      ∀ j, 2 ≤ j → j < n → m (j+256) = inputMemory [p] j := by
  apply setup_relocates (deterministicCode randomizedProgram) 0 true p 0
  have atPrefix (i : Fin 7) :
      (deterministicCode randomizedProgram).getD (0+i.val) .halt =
        (deterministicCode ((setup true).emit 0)).getD i.val .halt := by
    fin_cases i <;> rfl
  exact fun j hj ↦ atPrefix ⟨j,hj⟩

end TwoSquaresMachine.InputRelocation

namespace TwoSquaresMachine.Timing
open ANTLocal.RandomIntRAM
open scoped ENNReal

/-- A finite window may end in the middle of a new trial. A uniform upper bound
on its surviving mass suffices; the execution need not return to one fixed
instruction address after each window. All times are RandomIntRAM instructions. -/
theorem expectedTime_of_window_survival (P : RandomIntRAM.Program) (no : NoOracle P)
    (input : List ℤ) (start width : ℕ) (hw : 0 < width) (retry : ℝ≥0∞)
    (survival : ∀ n s, s ∈ (run P noOracles input (start+width*n)).support →
      s.status = .running → runMean (runSegment P s width) runningWeight ≤ retry) :
    expectedTime P noOracles input ≤ (start : ℝ≥0∞) + width * (1-retry)⁻¹ := by
  have live (n : ℕ) :
      runMean (run P noOracles input (start+width*n)) runningWeight ≤ retry^n := by
    induction n with
    | zero =>
      rw [pow_zero,←mean_const (run P noOracles input (start+width*0)) 1]
      exact mean_mono _ (fun s _ => by unfold runningWeight; split <;> simp)
    | succ n ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,run_add_segment,mean_bind,pow_succ]
      refine le_trans ?_ (mul_le_mul_left ih retry)
      rw [← mean_scale]
      apply mean_mono
      intro s hs
      by_cases hr : s.status = .running
      · simpa [runningWeight,hr] using survival n s hs hr
      · simp [segment_absorbed P s hr,mean_pure,runningWeight,hr]
  have upper (n : ℕ) : runMean (run P noOracles input (start+width*n)) spent ≤
      (start : ℝ≥0∞) + (∑ i ∈ Finset.range n, retry^i) * width := by
    induction n with
    | zero =>
      simp only [Nat.mul_zero,Nat.add_zero,Finset.range_zero,Finset.sum_empty,zero_mul,add_zero]
      rw [←mean_const (run P noOracles input start) (start : ℝ≥0∞)]
      apply mean_mono
      intro s hs
      have bridge := run_add_segment P input 0 start
      simp only [zero_add,run,PMF.pure_bind] at bridge
      rw [bridge] at hs
      have bound : s.time ≤ start := by
        simpa [initial] using segment_clock_le P no (initial input) start s hs
      change (s.time : ℝ≥0∞) ≤ start
      exact_mod_cast bound
    | succ n ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc,run_add_segment,mean_bind,
        Finset.sum_range_succ,add_mul,← add_assoc]
      refine le_trans ?_ (add_le_add ih (mul_le_mul_left (live n) width))
      rw [←mean_scale,←mean_add]
      apply mean_mono
      intro s _
      by_cases hr : s.status = .running
      · simp only [runningWeight,hr,if_true,one_mul]
        rw [←mean_const (runSegment P s width) (spent s + width)]
        apply mean_mono
        intro v hv
        change (v.time : ℝ≥0∞) ≤ s.time + width
        exact_mod_cast segment_clock_le P no s width v hv
      · simp [segment_absorbed P s hr,mean_pure,runningWeight,hr]
  change (⨆ n, runMean (run P noOracles input n) spent) ≤ _
  rw [sup_at_rounds _ (clock_mono P no input) start width hw,mul_comm (width : ℝ≥0∞)]
  apply iSup_le
  intro n
  apply (upper n).trans
  apply add_le_add_right
  apply mul_le_mul_left
  rw [← ENNReal.tsum_geometric]
  exact ENNReal.sum_le_tsum _

end TwoSquaresMachine.Timing

namespace TwoSquaresMachine.Draw
open ANTLocal.IntRAM Assembly
open ANTLocal.RandomIntRAM (runSegment noOracles)
private abbrev code := RandomIntRAM.deterministicCode randomizedProgram
private abbrev rs (pc : ℕ) (m : Memory) (t : ℕ) : RandomIntRAM.State := ⟨⟨pc,m⟩,.running,t⟩

private theorem f91 : code.getD 91 .halt = .arithmetic .add (imm 0) (imm 0) (.direct lane) := rfl
private theorem f92 : code.getD 92 .halt = .branch .ge (reg lane) (reg width) 97 := rfl
private theorem f93 : code.getD 93 .halt = .arithmetic .add (reg generator) (reg lane) (.direct ptr) := rfl
private theorem f94 : randomizedProgram.getD 94 (.deterministic .halt) = .bit (.indirect ptr) := rfl
private theorem f95 : code.getD 95 .halt = .arithmetic .add (reg lane) (imm 1) (.direct lane) := rfl
private theorem f96 : code.getD 96 .halt = .branch .eq (imm 0) (imm 0) 92 := rfl

/-- One update per consumed bit, including the changed address and lane registers. -/
def insertBit (m : Memory) (base i : ℕ) (b : Fin 2) : Memory :=
  Function.update (Function.update (Function.update m ptr ((base+i : ℕ) : ℤ))
    (base+i) (b.val : ℤ)) lane ((i+1 : ℕ) : ℤ)

private theorem deterministicStep {i j : ℕ} {m u : Memory} (time : ℕ)
    (h : IntRAM.step code ⟨i,m⟩ = some ⟨j,u⟩) :
    RandomIntRAM.step randomizedProgram noOracles (rs i m time) = PMF.pure (rs j u (time+1)) := by
  have e : IntRAM.run code ⟨i,m⟩ 1 = some ⟨j,u⟩ := h
  simpa only [runSegment, PMF.pure_bind] using Timing.runSegment_of_projection _ _ _ time 1 e

private theorem cycle (base w i time : ℕ) (m : Memory) (hb : 48 < base)
    (hm : m generator = (base : ℤ)) (hw : m width = (w : ℤ)) (hi : m lane = (i : ℤ))
    (hlt : i < w) :
    runSegment randomizedProgram (rs 92 m time) 5 =
      (PMF.uniformOfFintype (Fin 2)).map (fun b => rs 92 (insertBit m base i b) (time+5)) := by
  let a := base+i
  let m₁ := Function.update m ptr (a : ℤ)
  let m₂ (b : Fin 2) := Function.update m₁ a (b.val : ℤ)
  have a0 : 48 < a := by dsimp [a]; omega
  have h₁ : RandomIntRAM.step randomizedProgram noOracles (rs 92 m time) =
      PMF.pure (rs 93 m (time+1)) := by
    apply deterministicStep
    simp only [IntRAM.step, f92]
    simp [IntRAM.read,comparison,hi,hw,hlt]
  have h₂ : RandomIntRAM.step randomizedProgram noOracles (rs 93 m (time+1)) =
      PMF.pure (rs 94 m₁ (time+2)) := by
    apply deterministicStep
    simp only [IntRAM.step, f93]
    simp [IntRAM.read,arithmetic,address,hm,hi,m₁,a]
  have h₃ : RandomIntRAM.step randomizedProgram noOracles (rs 94 m₁ (time+2)) =
      (PMF.uniformOfFintype (Fin 2)).map (fun b => rs 95 (m₂ b) (time+3)) := by
    have readptr : m₁ ptr = (a : ℤ) := Function.update_self ..
    have e := f94
    rw [List.getD_eq_getElem?_getD] at e
    simp [RandomIntRAM.step,rs,e,address,readptr,m₂]
  have h₄ (b : Fin 2) : RandomIntRAM.step randomizedProgram noOracles (rs 95 (m₂ b) (time+3)) =
      PMF.pure (rs 96 (insertBit m base i b) (time+4)) := by
    apply deterministicStep
    have l : m₂ b lane = (i : ℤ) := by
      simpa [m₂,m₁,Function.update_of_ne (show lane ≠ a by change 13 ≠ a; omega),
        Function.update_of_ne (show lane ≠ ptr by decide)] using hi
    simp only [IntRAM.step, f95]
    simp [IntRAM.read,arithmetic,address,insertBit,m₂,m₁,a,
      Function.update_of_ne (show lane ≠ base+i by change 13 ≠ base+i; omega),
      Function.update_of_ne (show lane ≠ ptr by decide),hi]
  have h₅ (b : Fin 2) : RandomIntRAM.step randomizedProgram noOracles
      (rs 96 (insertBit m base i b) (time+4)) = PMF.pure (rs 92 (insertBit m base i b) (time+5)) := by
    apply deterministicStep
    simp only [IntRAM.step, f96]
    simp [IntRAM.read,comparison]
  simp only [runSegment, PMF.pure_bind, h₁, h₂, h₃]
  rw [PMF.bind_map]
  rw [PMF.bind_bind]
  change _ = (PMF.uniformOfFintype (Fin 2)).bind _
  congr 1
  funext b
  simp [Function.comp_def, h₄, h₅]

end TwoSquaresMachine.Draw

namespace TwoSquaresMachine.Draw
open ANTLocal.IntRAM Assembly
open ANTLocal.RandomIntRAM (runSegment noOracles)

private def filled (m : Memory) (base : ℕ) :
    (n : ℕ) → (Fin n → Fin 2) → Memory
  | 0, _ => Function.update m lane 0
  | n+1, bits => insertBit (filled m base n (Fin.init bits)) base n (bits (Fin.last n))

private theorem filled_layout (m : Memory) (base : ℕ) (hb : 48 < base)
    (n : ℕ) (bits : Fin n → Fin 2) :
    (filled m base n bits) width = m width ∧
    (filled m base n bits) generator = m generator ∧ (filled m base n bits) lane = (n : ℤ) ∧
    ∀ i : Fin n, (filled m base n bits) (base + i.val) = ((bits i).val : ℤ) := by
  induction n with
  | zero => simp [filled,Function.update_apply,lane,width,generator]
  | succ n ih =>
    have old := ih (Fin.init bits)
    have regW : width ≠ base+n := by change 3 ≠ base+n; omega
    have regG : generator ≠ base+n := by change 33 ≠ base+n; omega
    refine ⟨?_,?_,?_,?_⟩
    · simpa [filled,insertBit,Function.update_of_ne regW,width,lane,ptr] using old.1
    · simpa [filled,insertBit,Function.update_of_ne regG,generator,lane,ptr] using old.2.1
    · simp [filled,insertBit]
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [filled,insertBit,Function.update_of_ne (show base+n ≠ lane by change base+n ≠ 13; omega)]
      · have h := old.2.2.2 j
        simpa [filled,insertBit,Function.update_of_ne (show base+j.val ≠ lane by change base+j.val ≠ 13; omega),
          Function.update_of_ne (show base+j.val ≠ ptr by change base+j.val ≠ 19; omega),
          Function.update_of_ne (show base+j.val ≠ base+n by omega),Fin.init] using h

private theorem segment_add (s : RandomIntRAM.State) (k d : ℕ) :
    runSegment randomizedProgram s (k+d) =
      (runSegment randomizedProgram s k).bind (fun t => runSegment randomizedProgram t d) := by
  induction d with
  | zero => simp [runSegment]
  | succ d ih => rw [Nat.add_succ,runSegment,ih,PMF.bind_bind]; rfl

private theorem snoc_uniform {α : Type*} (n : ℕ) (f : (Fin (n+1) → Fin 2) → α) :
    (PMF.uniformOfFintype (Fin n → Fin 2)).bind
      (fun u => (PMF.uniformOfFintype (Fin 2)).map (fun b => f (Fin.snoc u b))) =
      (PMF.uniformOfFintype (Fin (n+1) → Fin 2)).map f := by
  let e := (Equiv.prodComm (Fin n → Fin 2) (Fin 2)).trans (Fin.snocEquiv (fun _ : Fin (n+1) => Fin 2))
  rw [← RandomIntRAM.uniform_transport e, ← RandomIntRAM.uniform_pair, PMF.map_comp, PMF.map_bind]
  congr 1
  funext x
  rw [PMF.map_comp]
  rfl

/-- Starting at the draw instruction, every one of the 2^w possible binary
buffers is sampled uniformly and exactly 2+5w instructions elapse.
This is the distribution of the original randomized instruction list. -/
theorem uniform_buffer (m : Memory) (base w time : ℕ) (hb : 48 < base)
    (hm : m generator = (base : ℤ)) (hw : m width = (w : ℤ)) :
    (runSegment randomizedProgram ⟨⟨91,m⟩,.running,time⟩ (2+5*w)).map
      (fun s => (s.core.pc, s.time, fun i : Fin w => s.core.memory (base+i.val))) =
      (PMF.uniformOfFintype (Fin w → Fin 2)).map
        (fun b => (97, time+(2+5*w),fun i => ((b i).val : ℤ))) := by
  let start := rs 91 m time
  have loop (n : ℕ) (hn : n ≤ w) :
      runSegment randomizedProgram start (1+5*n) =
        (PMF.uniformOfFintype (Fin n → Fin 2)).map
          (fun b => rs 92 (filled m base n b) (time+(1+5*n))) := by
    induction n with
    | zero =>
      have first : RandomIntRAM.step randomizedProgram noOracles start =
          PMF.pure (rs 92 (Function.update m lane 0) (time+1)) := by
        apply deterministicStep
        simp only [IntRAM.step,f91]
        simp [IntRAM.read,address,arithmetic]
      change _ = (PMF.uniformOfFintype (Fin 0 → Fin 2)).map
        (Function.const _ (rs 92 (Function.update m lane 0) (time+1)))
      rw [PMF.map_const]
      simpa [runSegment] using first
    | succ n ih =>
      rw [show 1+5*(n+1) = (1+5*n)+5 by omega, segment_add, ih (by omega), PMF.bind_map]
      calc
        _ = (PMF.uniformOfFintype (Fin n → Fin 2)).bind (fun u =>
              (PMF.uniformOfFintype (Fin 2)).map (fun b =>
                rs 92 (filled m base (n+1) (Fin.snoc u b)) (time+(1+5*(n+1))))) := by
          congr 1
          funext u
          have st := filled_layout m base hb n u
          have step := cycle base w n (time+(1+5*n)) (filled m base n u) hb (st.2.1.trans hm)
            (st.1.trans hw) st.2.2.1 (by omega)
          simpa [filled, Fin.init_snoc,Fin.snoc_last,show time+(1+5*n)+5 = time+(1+5*(n+1)) by omega] using step
        _ = _ := by
          simpa only [show 1+5*n+5 = 1+5*(n+1) by omega] using
            snoc_uniform n (fun b => rs 92 (filled m base (n+1) b) (time+(1+5*(n+1))))
  have finish (b : Fin w → Fin 2) :
      RandomIntRAM.step randomizedProgram noOracles (rs 92 (filled m base w b) (time+(1+5*w))) =
        PMF.pure (rs 97 (filled m base w b) (time+(2+5*w))) := by
    rw [show time+(2+5*w) = (time+(1+5*w))+1 by omega]
    apply deterministicStep
    have inv := filled_layout m base hb w b
    simp only [IntRAM.step,f92]
    simp [IntRAM.read,comparison,inv.2.2.1,inv.1,hw]
  rw [show 2+5*w = (1+5*w)+1 by omega,runSegment,loop w le_rfl,PMF.bind_map,PMF.map_bind]
  congr 1
  funext b
  simp only [Function.comp_apply,finish,PMF.pure_map]
  congr 2
  apply Prod.ext (by dsimp; omega)
  funext i
  exact (filled_layout m base hb w b).2.2.2 i

end TwoSquaresMachine.Draw

namespace TwoSquaresMachine.Draw
open ANTLocal.IntRAM Assembly RandomIntRAM
open MeasureTheory
open scoped ENNReal

/-- Interpret the w consecutive cells as little-endian binary digits. -/
def decodedWord (w : ℕ) (cells : Fin w → ℤ) : ℕ := ∑ i, (cells i).toNat * 2 ^ i.val

/-- The actual program, upon finishing its fair-bit loop, has drawn a uniform
natural number from [0, 2^w). -/
theorem uniform_word (m : Memory) (base w time : ℕ) (hb : 48 < base)
    (hm : m generator = (base : ℤ)) (hw : m width = (w : ℤ)) :
    (runSegment randomizedProgram ⟨⟨91,m⟩,.running,time⟩ (2+5*w)).map
      (fun s => decodedWord w (fun i => s.core.memory (base+i.val))) =
      (PMF.uniformOfFintype (Fin (2^w))).map Fin.val := by
  let readBuf (z : ℕ × ℕ × (Fin w → ℤ)) := decodedWord w z.2.2
  have e := congrArg (PMF.map readBuf) (uniform_buffer m base w time hb hm hw)
  rw [PMF.map_comp,PMF.map_comp] at e
  refine e.trans ?_
  rw [← RandomIntRAM.uniform_transport (finFunctionFinEquiv (n := w) (m := 2)),PMF.map_comp]
  congr 1

/-- Exact mass of the candidates satisfying the book's arithmetic acceptance
criterion, in the actual RAM immediately before its range comparison. -/
theorem qualifying_word_mass (m : Memory) (base p time : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1)
    (hb : 48 < base) (hm : m generator = (base : ℤ))
    (hw : m width = (bitLength (p : ℤ) : ℤ)) :
    let w := bitLength (p : ℤ)
    ((runSegment randomizedProgram ⟨⟨91,m⟩,.running,time⟩ (2+5*w)).map
      (fun s => decodedWord w (fun i => s.core.memory (base+i.val)))).toMeasure
        {a | TwoSquaresComputation.good p a} =
        (((p-1)/2 : ℕ) : ℝ≥0∞) / ((2^w : ℕ) : ℝ≥0∞) := by
  classical
  dsimp only
  let w := bitLength (p : ℤ)
  rw [uniform_word m base w time hb hm hw]
  let A := TwoSquaresComputation.acceptedWords p
  letI : Fintype A := Fintype.ofFinite A
  have count : Fintype.card A = (p-1)/2 :=
    Nat.card_eq_fintype_card.symm.trans (TwoSquaresComputation.acceptedWords_card p hp4)
  rw [PMF.toMeasure_map_apply _ _ _ (measurable_of_countable _) (Set.to_countable _).measurableSet]
  change (PMF.uniformOfFintype (Fin (2^w))).toMeasure A = _
  simpa only [count,Fintype.card_fin] using
    PMF.toMeasure_uniformOfFintype_apply A (Set.to_countable A).measurableSet

end TwoSquaresMachine.Draw

namespace TwoSquaresMachine.BankLayout

open ANTLocal.IntRAM Assembly
open ANTLocal.RandomIntRAM (deterministicCode)

/-- The concrete stack of consecutive disjoint binary word banks. -/
def baseAddress (s j : ℕ) : ℕ := 300 + (j+1)*s

def widthOp : Instruction := .arithmetic .add (reg 258) (imm 0) (.direct width)
def spanScale : Instruction := .arithmetic .mul (reg width) (imm 2) (.direct span)
def spanAdd : Instruction := .arithmetic .add (reg span) (imm 2) (.direct span)
def limitOp : Instruction := .arithmetic .add (reg span) (imm 1) (.direct roundLimit)
def bankScale (j : ℕ) : Instruction :=
  .arithmetic .mul (reg span) (imm (j+1 : ℕ)) (.direct (modulus+j))
def bankAdd (j : ℕ) : Instruction :=
  .arithmetic .add (reg (modulus+j)) (imm 300) (.direct (modulus+j))

/-- The exact contiguous instructions from the actual setup, just after the
input move through the last base-register update. -/
structure Located (P : Program) (pc : ℕ) : Prop where
  widthOp : P.getD pc .halt = BankLayout.widthOp
  spanScale : P.getD (pc+1) .halt = BankLayout.spanScale
  spanAdd : P.getD (pc+2) .halt = BankLayout.spanAdd
  limitOp : P.getD (pc+3) .halt = BankLayout.limitOp
  bankScale : ∀ j < 17, P.getD (pc+4+2*j) .halt = BankLayout.bankScale j
  bankAdd : ∀ j < 17, P.getD (pc+4+2*j+1) .halt = BankLayout.bankAdd j

set_option maxRecDepth 4000 in
theorem located_setup (random : Bool) (P : Program) (pc start : ℕ)
    (hstart : start = InputRelocation.displacement random + 5)
    (loc : ∀ j < 38,
      P.getD (pc+start+j) .halt = (deterministicCode ((setup random).emit pc)).getD (start+j) .halt) :
    Located P (pc+start) := by
  subst start
  refine ⟨(loc 0 (by decide)).trans ?_, (loc 1 (by decide)).trans ?_,
    (loc 2 (by decide)).trans ?_, (loc 3 (by decide)).trans ?_, ?_, ?_⟩
  · cases random <;> rfl
  · cases random <;> rfl
  · cases random <;> rfl
  · cases random <;> rfl
  · have eq (j : Fin 17) :
      (deterministicCode ((setup random).emit pc)).getD
        (InputRelocation.displacement random+5+(4+2*j.val)) .halt = bankScale j := by
      cases random <;> fin_cases j <;> rfl
    intro j hj
    rw [Nat.add_assoc]
    exact (loc (4+2*j) (by omega)).trans (eq ⟨j,hj⟩)
  · have eq (j : Fin 17) :
      (deterministicCode ((setup random).emit pc)).getD
        (InputRelocation.displacement random+5+(4+2*j.val+1)) .halt = bankAdd j := by
      cases random <;> fin_cases j <;> rfl
    intro j hj
    rw [Nat.add_assoc, Nat.add_assoc]
    exact (loc (4+2*j+1) (by omega)).trans (eq ⟨j,hj⟩)

private theorem addStep {P : Program} {pc a d : ℕ} {m : Memory} {x : ℤ}
    (h : P.getD pc .halt = .arithmetic .add (reg a) (imm x) (.direct d)) :
    step P ⟨pc,m⟩ = some ⟨pc+1,Function.update m d (m a+x)⟩ := by
  unfold step
  rw [h]
  rfl

private theorem mulStep {P : Program} {pc a d : ℕ} {m : Memory} {x : ℤ}
    (h : P.getD pc .halt = .arithmetic .mul (reg a) (imm x) (.direct d)) :
    step P ⟨pc,m⟩ = some ⟨pc+1,Function.update m d (m a*x)⟩ := by
  unfold step
  rw [h]
  rfl

private theorem execNext {P : Program} {s t u : State} {n : ℕ}
    (r : run P s n = some t) (h : step P t = some u) : run P s (n+1) = some u := by
  simp [run,r,h]

private theorem prepareWidths {P : Program} {pc w : ℕ} {m : Memory}
    (loc : Located P pc) (h : m 258 = (w : ℤ)) :
    ∃ out, run P ⟨pc,m⟩ 4 = some ⟨pc+4,out⟩ ∧
      out width = (w : ℤ) ∧ out span = (2*w+2 : ℕ) ∧ out roundLimit = (2*w+3 : ℕ) ∧
      ∀ j, j ≠ width → j ≠ span → j ≠ roundLimit → out j = m j := by
  let m1 := Function.update m width (w : ℤ)
  let m2 := Function.update m1 span ((2*w : ℕ) : ℤ)
  let m3 := Function.update m2 span ((2*w+2 : ℕ) : ℤ)
  let m4 := Function.update m3 roundLimit ((2*w+3 : ℕ) : ℤ)
  have r1 : run P ⟨pc,m⟩ 1 = some ⟨pc+1,m1⟩ :=
    execNext rfl (by simpa [h,m1] using addStep (m := m) loc.widthOp)
  have r2 : run P ⟨pc,m⟩ 2 = some ⟨pc+2,m2⟩ :=
    execNext r1 (by simpa [m2,m1,Nat.cast_mul,mul_comm] using mulStep (m := m1) loc.spanScale)
  have r3 : run P ⟨pc,m⟩ 3 = some ⟨pc+3,m3⟩ :=
    execNext r2 (by simpa [m3,m2,Nat.cast_add,Nat.cast_mul] using addStep (m := m2) loc.spanAdd)
  have r4 : run P ⟨pc,m⟩ 4 = some ⟨pc+4,m4⟩ :=
    execNext r3 (by simpa [m4,m3,Nat.cast_add,Nat.cast_mul,add_assoc] using addStep (m := m3) loc.limitOp)
  refine ⟨m4,r4,?_,?_,?_,?_⟩
  · simp [m4,m3,m2,m1,width,span,roundLimit]
  · simp [m4,m3,span,roundLimit]
  · simp [m4]
  · intro j hj hs hr
    simp [m4,m3,m2,m1,Function.update_apply,hj,hs,hr]

private theorem allocateOne {P : Program} {pc s j : ℕ} {m : Memory}
    (loc : Located P pc) (hj : j < 17) (hs : m span = (s : ℤ)) :
    run P ⟨pc+4+2*j,m⟩ 2 =
      some ⟨pc+4+2*(j+1),Function.update m (modulus+j) (baseAddress s j : ℕ)⟩ := by
  let m' := Function.update m (modulus+j) ((s*(j+1 : ℕ) : ℕ) : ℤ)
  have r1 : run P ⟨pc+4+2*j,m⟩ 1 = some ⟨pc+4+2*j+1,m'⟩ :=
    execNext rfl (by simpa [m',hs,Nat.cast_mul] using mulStep (m := m) (loc.bankScale j hj))
  have he : pc+4+2*j+1+1 = pc+4+2*(j+1) := by omega
  rw [← he]
  have hv : ((s : ℤ) * ((j : ℤ)+1)) + 300 = (baseAddress s j : ℕ) := by
    simp [baseAddress,Nat.cast_add,Nat.cast_mul]
    ring
  have hm := addStep (m := m') (loc.bankAdd j hj)
  rw [show m' (modulus+j) = ((s : ℤ) * ((j : ℤ)+1)) by simp [m',Nat.cast_add,Nat.cast_mul],hv] at hm
  apply execNext r1
  simpa [m'] using hm

/-- All 38 actual setup instructions establish the concrete base addresses
and preserve the relocated input, which lives above the descriptor registers. -/
theorem run_layout (P : Program) (pc w : ℕ) (m : Memory) (loc : Located P pc)
    (h : m 258 = (w : ℤ)) :
    let s := 2*w+2
    ∃ out, run P ⟨pc,m⟩ 38 = some ⟨pc+38,out⟩ ∧
      out width = (w : ℤ) ∧ out span = (s : ℤ) ∧ out roundLimit = (s+1 : ℕ) ∧
      (∀ j < 17, out (modulus+j) = (baseAddress s j : ℕ)) ∧
      ∀ j, j ≠ width → j ≠ span → j ≠ roundLimit →
        (j < modulus ∨ outputBase < j) → out j = m j := by
  obtain ⟨prepared,hr,hw,hs,hl,hframe⟩ := prepareWidths loc h
  let s := 2*w+2
  have progress (i : ℕ) (hi : i ≤ 17) :
      ∃ out, run P ⟨pc,m⟩ (4+2*i) = some ⟨pc+4+2*i,out⟩ ∧
        (∀ j < i, out (modulus+j) = (baseAddress s j : ℕ)) ∧
        ∀ j, j < modulus ∨ modulus+i ≤ j → out j = prepared j := by
    induction i with
    | zero => exact ⟨prepared,hr,by omega,by simp⟩
    | succ i ih =>
      obtain ⟨out,he,hbefore,hframe'⟩ := ih (by omega)
      have hh : out span = (s : ℤ) := (hframe' span (.inl (by decide))).trans hs
      let updated := Function.update out (modulus+i) (baseAddress s i : ℕ)
      have hh' := allocateOne loc (by omega : i < 17) hh
      have hr' : run P ⟨pc,m⟩ ((4+2*i)+2) = some ⟨pc+4+2*(i+1),updated⟩ :=
        InputRelocation.append_run he hh'
      refine ⟨updated,by simpa [Nat.mul_succ,Nat.add_assoc] using hr',?_,?_⟩
      · intro j hj
        by_cases ht : j = i
        · subst j
          simp [updated]
        · rw [show updated (modulus+j) = out (modulus+j) by
                simp [updated,Function.update_apply,ht]]
          exact hbefore j (by omega)
      · intro j hj
        have hn : j ≠ modulus+i := by omega
        simpa [updated,Function.update_apply,hn] using hframe' j (by omega)
  obtain ⟨out,he,banks,keep⟩ := progress 17 le_rfl
  refine ⟨out,he,?_,?_,?_,banks,?_⟩
  · exact (keep width (.inl (by decide))).trans hw
  · exact (keep span (.inl (by decide))).trans hs
  · exact (keep roundLimit (.inl (by decide))).trans hl
  · intro j ha hb hc hd
    have hh : j < modulus ∨ modulus+17 ≤ j := by
      rcases hd with h | h
      · exact Or.inl h
      · exact Or.inr (show 49 ≤ j by exact h)
    exact (keep j hh).trans (hframe j ha hb hc)

/-- Different indices in distinct banks cannot alias, even at arbitrary
input word size. -/
theorem banks_disjoint (s j k i q : ℕ) (hj : j < k) (hi : i < s) :
    baseAddress s j + i < baseAddress s k + q := by
  have h : j+2 ≤ k+1 := by omega
  have hbase : (j+1)*s+s ≤ (k+1)*s := by
    rw [← Nat.add_one_mul]
    exact Nat.mul_le_mul_right _ h
  unfold baseAddress
  omega

/-- The lowest relocated address and all following packed fields for a
deterministic input fit below the first binary word bank. -/
theorem input_before_banks (w gammaWidth i j : ℕ) (hg : gammaWidth ≤ w)
    (hi : i ≤ 256+w+gammaWidth+4) :
    i < baseAddress (2*w+2) j := by
  have h : 2*w+2 ≤ (j+1)*(2*w+2) := Nat.le_mul_of_pos_left _ (Nat.succ_pos j)
  unfold baseAddress
  omega

end TwoSquaresMachine.BankLayout

namespace TwoSquaresMachine.BankLayout

open ANTLocal.IntRAM Assembly
open ANTLocal.RandomIntRAM (deterministicCode)

/-- The actual setup prefix through all 17 consecutive bank descriptors,
for either canonical one-input or two-input encoding. -/
theorem setup_layout (P : Program) (pc : ℕ) (random : Bool) (p g : ℤ)
    (loc : ∀ j < InputRelocation.displacement random + 43,
      P.getD (pc+j) .halt = (deterministicCode ((setup random).emit pc)).getD j .halt) :
    let args := if random then [p] else [p,g]
    let n := (serialize args).length
    let w := (binaryDigits p.natAbs).length
    let s := 2*w+2
    ∃ out,
      run P ⟨pc,inputMemory args⟩ (InputRelocation.displacement random + (5*(n-2)+1) + 38) =
        some ⟨pc+InputRelocation.displacement random+43,out⟩ ∧
      out width = (w : ℤ) ∧ out span = (s : ℤ) ∧ out roundLimit = (s+1 : ℕ) ∧
      (∀ j < 17, out (modulus+j) = (baseAddress s j : ℕ)) ∧
      ∀ j, 2 ≤ j → j < n → out (j+256) = inputMemory args j := by
  obtain ⟨m,hr,_,_,hw,hcopy⟩ := InputRelocation.setup_relocates P pc random p g
    (fun j hj ↦ loc j (by omega))
  let start := InputRelocation.displacement random+5
  have atLayout : Located P (pc+start) :=
    located_setup random P pc start rfl (by
      intro j hj
      rw [Nat.add_assoc]
      exact loc (start+j) (by dsimp [start]; omega))
  obtain ⟨out,hexec,h1,h2,h3,h4,hkeep⟩ :=
    run_layout P (pc+start) (binaryDigits p.natAbs).length m atLayout hw
  have hr' : run P ⟨pc,inputMemory (if random then [p] else [p,g])⟩
        (InputRelocation.displacement random + (5*((serialize (if random then [p] else [p,g])).length-2)+1) + 38) =
      some ⟨pc+start+38,out⟩ :=
    InputRelocation.append_run (by simpa [start,Nat.add_assoc] using hr) hexec
  refine ⟨out,by simpa [start,Nat.add_assoc] using hr',h1,h2,h3,h4,?_⟩
  intro j hj hlen
  have hsame := hkeep (j+256) (by change j+256≠3; omega) (by change j+256≠5; omega)
    (by change j+256≠10; omega) (.inr (by change 48<j+256; omega))
  exact hsame.trans (hcopy j hj hlen)

end TwoSquaresMachine.BankLayout

namespace TwoSquaresMachine.BankLayout

open ANTLocal.IntRAM Assembly
open ANTLocal.RandomIntRAM (deterministicCode)

/-- The relocated canonical payload at address 259 consists exactly of the
modulus bits in little-endian order. -/
theorem modulus_payload (P : Program) (pc : ℕ) (random : Bool) (p g : ℤ)
    (loc : ∀ j < InputRelocation.displacement random + 43,
      P.getD (pc + j) .halt = (deterministicCode ((setup random).emit pc)).getD j .halt) :
    let args := if random then [p] else [p,g]
    let n := (serialize args).length
    let w := (binaryDigits p.natAbs).length
    let s := 2*w+2
    ∃ out,
      run P ⟨pc,inputMemory args⟩ (InputRelocation.displacement random + (5*(n-2)+1) + 38) =
        some ⟨pc+InputRelocation.displacement random+43,out⟩ ∧
      out width = (w : ℤ) ∧ out span = (s : ℤ) ∧ out roundLimit = (s+1 : ℕ) ∧
      (∀ j < 17, out (modulus+j) = (baseAddress s j : ℕ)) ∧
      ∀ i < w, out (259+i) = ((binaryDigits p.natAbs).getD i 0 : ℤ) := by
  obtain ⟨out,hr,hw,hs,hl,hbanks,hcopy⟩ := setup_layout P pc random p g loc
  refine ⟨out,hr,hw,hs,hl,hbanks,?_⟩
  intro i hi
  let bits := binaryDigits p.natAbs
  let pre := bits.map Int.ofNat
  let extra := if random then [] else serializeInteger g
  have henc : serialize (if random then [p] else [p,g]) =
      (if random then 1 else 2) :: (if p<0 then 1 else 0) :: (bits.length : ℤ) :: (pre ++ extra) := by
    cases random <;> simp [serialize,serializeInteger,bits,pre,extra]
  change i < bits.length at hi
  have hb : i < pre.length := by simpa [pre] using hi
  have hb' : i + 3 < (serialize (if random then [p] else [p,g])).length := by
    rw [henc]
    simp only [List.length_cons,List.length_append]
    omega
  have same := hcopy (i+3) (by omega) hb'
  rw [show i+3+256 = 259+i by omega, inputMemory, henc] at same
  rw [same]
  change (pre ++ extra).getD i 0 = (bits.getD i 0 : ℤ)
  simp [List.getD_eq_getElem?_getD,List.getElem?_append_left hb,pre,
    List.getElem?_eq_getElem hi]

/-- The full bank layout as reached by the genuine deterministic attempt,
before clearing or loading its modulus word. -/
theorem attempt_modulus_payload (p g : ℤ) :
    let n := (serialize [p,g]).length
    let w := (binaryDigits p.natAbs).length
    let s := 2*w+2
    ∃ out,
      run attemptProgram ⟨0,inputMemory [p,g]⟩ (4 + (5*(n-2)+1) + 38) =
        some ⟨47,out⟩ ∧
      out width = (w : ℤ) ∧ out span = (s : ℤ) ∧ out roundLimit = (s+1 : ℕ) ∧
      (∀ j < 17, out (modulus+j) = (baseAddress s j : ℕ)) ∧
      ∀ i < w, out (259+i) = ((binaryDigits p.natAbs).getD i 0 : ℤ) := by
  apply modulus_payload attemptProgram 0 false p g
  have fetch (i : Fin 47) :
      attemptProgram.getD (0+i.val) .halt =
        (deterministicCode ((setup false).emit 0)).getD i.val .halt := by
    fin_cases i <;> rfl
  exact fun j hj ↦ fetch ⟨j,hj⟩

end TwoSquaresMachine.BankLayout

namespace TwoSquaresMachine.BankLayout

open ANTLocal.IntRAM Assembly
open ANTLocal.RandomIntRAM (deterministicCode)

private def clearCode (pc bank : ℕ) : Program :=
  [.arithmetic .add (imm 0) (imm 0) (.direct lane),
    .branch .ge (reg lane) (reg span) (pc+6),
    .arithmetic .add (reg bank) (reg lane) (.direct ptr),
    .arithmetic .add (imm 0) (imm 0) (.indirect ptr),
    .arithmetic .add (reg lane) (imm 1) (.direct lane),
    .branch .eq (imm 0) (imm 0) (pc+1)]

private theorem clearCode_eq (pc bank : ℕ) :
    deterministicCode ((clearWord bank).emit pc) = clearCode pc bank := rfl

private structure ClearInv (orig : Memory) (s addr bank j : ℕ) (m : Memory) : Prop where
  hslot : m bank = (addr : ℤ)
  hspan : m span = (s : ℤ)
  hlane : m lane = (j : ℤ)
  zeroed : ∀ i < j, m (addr+i) = 0
  keep : ∀ k, k ≠ lane → k ≠ ptr → (k < addr ∨ addr+j ≤ k) → m k = orig k

private theorem clearCycle {P : Program} {pc bank addr s j : ℕ} {orig m : Memory}
    (loc : ∀ i : Fin 6, P.getD (pc+i.val) .halt = (clearCode pc bank).getD i.val .halt)
    (hb : 32 ≤ bank ∧ bank ≤ 48) (ha : 64 ≤ addr) (hj : j < s)
    (h : ClearInv orig s addr bank j m) :
    ∃ m', run P ⟨pc+1,m⟩ 5 = some ⟨pc+1,m'⟩ ∧ ClearInv orig s addr bank (j+1) m' := by
  let a := addr+j
  let m1 := Function.update m ptr (a : ℤ)
  let m2 := Function.update m1 a 0
  let m3 := Function.update m2 lane ((j+1 : ℕ) : ℤ)
  have r0 : run P ⟨pc+1,m⟩ 0 = some ⟨pc+1,m⟩ := rfl
  have r1 : run P ⟨pc+1,m⟩ 1 = some ⟨pc+2,m⟩ := by
    apply execNext r0
    unfold step
    rw [show P.getD (pc+1) .halt = .branch .ge (reg lane) (reg span) (pc+6) from loc 1]
    simp [IntRAM.read,comparison,h.hlane,h.hspan,hj.not_ge]
  have r2 : run P ⟨pc+1,m⟩ 2 = some ⟨pc+3,m1⟩ := by
    apply execNext r1
    unfold step
    rw [show P.getD (pc+2) .halt = .arithmetic .add (reg bank) (reg lane) (.direct ptr) from loc 2]
    simp [IntRAM.read,arithmetic,address,h.hslot,h.hlane,m1,a,Nat.cast_add]
  have r3 : run P ⟨pc+1,m⟩ 3 = some ⟨pc+4,m2⟩ := by
    apply execNext r2
    unfold step
    rw [show P.getD (pc+3) .halt = .arithmetic .add (imm 0) (imm 0) (.indirect ptr) from loc 3]
    simp [IntRAM.read,arithmetic,address,m2,m1]
  have r4 : run P ⟨pc+1,m⟩ 4 = some ⟨pc+5,m3⟩ := by
    apply execNext r3
    have he : m2 lane = (j : ℤ) := by
      simp (disch := omega) [m2,m1,a,lane,ptr,Function.update_apply,h.hlane]
    simpa [m3,he,Nat.cast_add] using
      (addStep (m := m2) (show P.getD (pc+4) .halt =
        .arithmetic .add (reg lane) (imm 1) (.direct lane) from loc 4))
  have r5 : run P ⟨pc+1,m⟩ 5 = some ⟨pc+1,m3⟩ := by
    apply execNext r4
    unfold step
    rw [show P.getD (pc+5) .halt = .branch .eq (imm 0) (imm 0) (pc+1) from loc 5]
    simp [IntRAM.read,comparison]
  refine ⟨m3,r5,?_,?_,by simp [m3],?_,?_⟩
  · simpa (disch := omega) [m3,m2,m1,a,lane,ptr,Function.update_apply] using h.hslot
  · simpa (disch := omega) [m3,m2,m1,a,lane,ptr,span,Function.update_apply] using h.hspan
  · intro i hi
    by_cases he : i = j
    · subst i
      simp (disch := omega) [m3,m2,a,lane,Function.update_apply]
    · simpa (disch := omega) [m3,m2,m1,a,lane,ptr,Function.update_apply,
        show addr+i ≠ addr+j by omega] using h.zeroed i (by omega)
  · intro k hk hl hh
    have hn : k ≠ a := by dsimp [a]; omega
    simpa [m3,m2,m1,Function.update_apply,hn,hk,hl] using h.keep k hk hl (by omega)

/-- The concrete clearWord block takes exactly five instructions per lane,
plus entry and exit. It clears only the indicated bank and two scratch registers. -/
theorem clear_word_run (P : Program) (pc s addr bank : ℕ) (orig : Memory)
    (hb : 32 ≤ bank ∧ bank ≤ 48) (ha : 64 ≤ addr)
    (hw : orig span = (s : ℤ)) (hbank : orig bank = (addr : ℤ))
    (loc : ∀ i : Fin 6, P.getD (pc+i.val) .halt =
      (deterministicCode ((clearWord bank).emit pc)).getD i.val .halt) :
    ∃ out, run P ⟨pc,orig⟩ (5*s+2) = some ⟨pc+6,out⟩ ∧
      out bank = (addr : ℤ) ∧ out span = (s : ℤ) ∧ out lane = (s : ℤ) ∧
      (∀ i < s, out (addr+i) = 0) ∧
      ∀ k, k ≠ lane → k ≠ ptr → (k < addr ∨ addr+s ≤ k) → out k = orig k := by
  have fetch (i : Fin 6) := loc i
  simp only [clearCode_eq] at fetch
  have init : run P ⟨pc,orig⟩ 1 = some ⟨pc+1,Function.update orig lane 0⟩ := by
    apply execNext (n := 0) (t := ⟨pc,orig⟩) rfl
    unfold step
    rw [show P.getD pc .halt = .arithmetic .add (imm 0) (imm 0) (.direct lane) from fetch 0]
    rfl
  have progress (j : ℕ) (hj : j ≤ s) :
      ∃ out, run P ⟨pc,orig⟩ (1+5*j) = some ⟨pc+1,out⟩ ∧ ClearInv orig s addr bank j out := by
    induction j with
    | zero =>
      refine ⟨_,by simpa using init,?_,?_,by simp,by omega,?_⟩
      · simpa (disch := omega) [lane,Function.update_apply] using hbank
      · simp [span,lane,hw]
      · intro k hk
        simp [Function.update_apply,hk]
    | succ j ih =>
      obtain ⟨m,hr,hm⟩ := ih (by omega)
      obtain ⟨m',hr',hm'⟩ := clearCycle fetch hb ha (by omega) hm
      exact ⟨m',by simpa [Nat.mul_succ,Nat.add_assoc] using InputRelocation.append_run hr hr',hm'⟩
  obtain ⟨out,hr,hout⟩ := progress s le_rfl
  have exit : step P ⟨pc+1,out⟩ = some ⟨pc+6,out⟩ := by
    unfold step
    rw [show P.getD (pc+1) .halt = .branch .ge (reg lane) (reg span) (pc+6) from fetch 1]
    simp [IntRAM.read,comparison,hout.hlane,hout.hspan]
  refine ⟨out,?_,hout.hslot,hout.hspan,hout.hlane,hout.zeroed,hout.keep⟩
  rw [show 5*s+2 = (1+5*s)+1 by omega]
  exact execNext hr exit

end TwoSquaresMachine.BankLayout

namespace TwoSquaresMachine.BankLayout

open ANTLocal.IntRAM Assembly
open ANTLocal.RandomIntRAM (deterministicCode)

private def loadCode (pc bank n src : ℕ) : Program :=
  [.arithmetic .add (imm (src : ℕ)) (imm 0) (.direct inputPtr),
    .arithmetic .add (imm 0) (imm 0) (.direct lane),
    .branch .ge (reg lane) (reg n) (pc+8),
    .arithmetic .add (reg bank) (reg lane) (.direct ptr),
    .arithmetic .add (ind inputPtr) (imm 0) (.indirect ptr),
    .arithmetic .add (reg inputPtr) (imm 1) (.direct inputPtr),
    .arithmetic .add (reg lane) (imm 1) (.direct lane),
    .branch .eq (imm 0) (imm 0) (pc+2)]

private theorem loadCode_eq (pc bank n src : ℕ) :
    deterministicCode ((blocks [put inputPtr (imm (src : ℕ)),
      up lane (reg n) (blocks [set bank lane (ind inputPtr), bump inputPtr])]).emit pc) =
      loadCode pc bank n src := rfl

private structure LoadInv (orig : Memory) (w dst bank header src j : ℕ)
    (m : Memory) : Prop where
  hbank : m bank = (dst : ℤ)
  hwidth : m header = (w : ℤ)
  hlane : m lane = (j : ℤ)
  hin : m inputPtr = (src+j : ℕ)
  copied : ∀ i < j, m (dst+i) = orig (src+i)
  keep : ∀ k, k ≠ lane → k ≠ ptr → k ≠ inputPtr →
    (k < dst ∨ dst+j ≤ k) → m k = orig k

private theorem loadCycle {P : Program} {pc w dst bank header src j : ℕ} {orig m : Memory}
    (loc : ∀ i : Fin 8, P.getD (pc+i.val) .halt = (loadCode pc bank header src).getD i.val .halt)
    (hb : 32 ≤ bank ∧ bank ≤ 48) (hs : 64 ≤ src) (hd : src+w ≤ dst)
    (hh : header = width ∨ header = argumentWidth) (hj : j < w)
    (h : LoadInv orig w dst bank header src j m) :
    ∃ m', run P ⟨pc+2,m⟩ 6 = some ⟨pc+2,m'⟩ ∧
      LoadInv orig w dst bank header src (j+1) m' := by
  let a := dst+j
  let b := src+j
  let m1 := Function.update m ptr (a : ℤ)
  let m2 := Function.update m1 a (orig b)
  let m3 := Function.update m2 inputPtr ((src+(j+1) : ℕ) : ℤ)
  let m4 := Function.update m3 lane ((j+1 : ℕ) : ℤ)
  have hn : header = 3 ∨ header = 4 := hh
  have t0 : run P ⟨pc+2,m⟩ 0 = some ⟨pc+2,m⟩ := rfl
  have t1 : run P ⟨pc+2,m⟩ 1 = some ⟨pc+3,m⟩ := by
    apply execNext t0
    unfold step
    rw [show P.getD (pc+2) .halt = .branch .ge (reg lane) (reg header) (pc+8) from loc 2]
    simp [IntRAM.read,comparison,h.hlane,h.hwidth,hj.not_ge]
  have t2 : run P ⟨pc+2,m⟩ 2 = some ⟨pc+4,m1⟩ := by
    apply execNext t1
    unfold step
    rw [show P.getD (pc+3) .halt = .arithmetic .add (reg bank) (reg lane) (.direct ptr) from loc 3]
    simp [IntRAM.read,arithmetic,address,h.hbank,h.hlane,m1,a,Nat.cast_add]
  have t3 : run P ⟨pc+2,m⟩ 3 = some ⟨pc+5,m2⟩ := by
    apply execNext t2
    unfold step
    rw [show P.getD (pc+4) .halt = .arithmetic .add (ind inputPtr) (imm 0) (.indirect ptr) from loc 4]
    have he : m1 inputPtr = (b : ℤ) := by simpa [m1,inputPtr,ptr,b] using h.hin
    have hbEq : m1 b = orig b := by
      simp (disch := omega) [m1,b,ptr,Function.update_apply]
      exact h.keep b (by change src+j ≠ 13; omega) (by change src+j ≠ 19; omega)
        (by change src+j ≠ 20; omega) (.inl (by dsimp [b]; omega))
    simp [IntRAM.read,arithmetic,address,m2,he,hbEq,
      show m1 ptr = (a : ℤ) by simp [m1]]
  have t4 : run P ⟨pc+2,m⟩ 4 = some ⟨pc+6,m3⟩ := by
    apply execNext t3
    have he : m2 inputPtr = (b : ℤ) := by
      simpa (disch := omega) [m2,m1,a,b,inputPtr,ptr,Function.update_apply] using h.hin
    simpa [m3,he,b,Nat.cast_add,add_assoc] using
      (addStep (m := m2) (show P.getD (pc+5) .halt =
        .arithmetic .add (reg inputPtr) (imm 1) (.direct inputPtr) from loc 5))
  have t5 : run P ⟨pc+2,m⟩ 5 = some ⟨pc+7,m4⟩ := by
    apply execNext t4
    have he : m3 lane = (j : ℤ) := by
      simpa (disch := omega) [m3,m2,m1,a,inputPtr,lane,ptr,Function.update_apply] using h.hlane
    simpa [m4,he,Nat.cast_add] using
      (addStep (m := m3) (show P.getD (pc+6) .halt =
        .arithmetic .add (reg lane) (imm 1) (.direct lane) from loc 6))
  have t6 : run P ⟨pc+2,m⟩ 6 = some ⟨pc+2,m4⟩ := by
    apply execNext t5
    unfold step
    rw [show P.getD (pc+7) .halt = .branch .eq (imm 0) (imm 0) (pc+2) from loc 7]
    simp [IntRAM.read,comparison]
  refine ⟨m4,t6,?_,?_,by simp [m4],by simp [m4,m3,lane,inputPtr],?_,?_⟩
  · simpa (disch := omega) [m4,m3,m2,m1,a,lane,ptr,inputPtr,Function.update_apply] using h.hbank
  · simpa (disch := omega) [m4,m3,m2,m1,a,lane,ptr,inputPtr,Function.update_apply] using h.hwidth
  · intro i hi
    by_cases he : i = j
    · subst i
      simp (disch := omega) [m4,m3,m2,a,b,lane,inputPtr,Function.update_apply]
    · simpa (disch := omega) [m4,m3,m2,m1,a,lane,ptr,inputPtr,Function.update_apply,
        show dst+i ≠ dst+j by omega] using h.copied i (by omega)
  · intro k hk hl hp hk'
    have hneq : k ≠ a := by dsimp [a]; omega
    simpa [m4,m3,m2,m1,Function.update_apply,hneq,hk,hl,hp] using h.keep k hk hl hp (by omega)

/-- The concrete packed-bit loader, also used by modulus initialization,
takes exactly six instructions per digit and three entry and exit instructions. -/
theorem load_word_run (P : Program) (pc w dst bank header src : ℕ) (orig : Memory)
    (hb : 32 ≤ bank ∧ bank ≤ 48) (hs : 64 ≤ src) (hd : src+w ≤ dst)
    (hh : header = width ∨ header = argumentWidth)
    (hbank : orig bank = (dst : ℤ)) (hwidth : orig header = (w : ℤ))
    (loc : ∀ i : Fin 8, P.getD (pc+i.val) .halt =
      (deterministicCode ((blocks [put inputPtr (imm (src : ℕ)),
        up lane (reg header) (blocks [set bank lane (ind inputPtr), bump inputPtr])]).emit pc)).getD i.val .halt) :
    ∃ out, run P ⟨pc,orig⟩ (6*w+3) = some ⟨pc+8,out⟩ ∧
      out bank = (dst : ℤ) ∧ out header = (w : ℤ) ∧
      out lane = (w : ℤ) ∧ out inputPtr = (src+w : ℕ) ∧
      (∀ i < w, out (dst+i) = orig (src+i)) ∧
      ∀ k, k ≠ lane → k ≠ ptr → k ≠ inputPtr →
        (k < dst ∨ dst+w ≤ k) → out k = orig k := by
  have fetch (i : Fin 8) := loc i
  simp only [loadCode_eq] at fetch
  let m1 := Function.update orig inputPtr (src : ℤ)
  let m2 := Function.update m1 lane 0
  have hn : header = 3 ∨ header = 4 := hh
  have one : run P ⟨pc,orig⟩ 1 = some ⟨pc+1,m1⟩ := by
    apply execNext (n := 0) (t := ⟨pc,orig⟩) rfl
    unfold step
    rw [show P.getD pc .halt = .arithmetic .add (imm (src : ℕ)) (imm 0) (.direct inputPtr) from fetch 0]
    simp [IntRAM.read,arithmetic,address,m1]
  have two : run P ⟨pc,orig⟩ 2 = some ⟨pc+2,m2⟩ := by
    apply execNext one
    unfold step
    rw [show P.getD (pc+1) .halt = .arithmetic .add (imm 0) (imm 0) (.direct lane) from fetch 1]
    rfl
  have progress (j : ℕ) (hj : j ≤ w) :
      ∃ out, run P ⟨pc,orig⟩ (2+6*j) = some ⟨pc+2,out⟩ ∧
        LoadInv orig w dst bank header src j out := by
    induction j with
    | zero =>
      refine ⟨m2, by simpa using two, ?_, ?_, by simp [m2],
        by simp [m2,m1,lane,inputPtr], by omega, ?_⟩
      · simpa (disch := omega) [m2,m1,lane,inputPtr,Function.update_apply] using hbank
      · simpa (disch := omega) [m2,m1,lane,inputPtr,Function.update_apply] using hwidth
      · intro k hk _ hki
        simp [m2,m1,Function.update_apply,hk,hki]
    | succ j ih =>
      obtain ⟨m,hr,hm⟩ := ih (by omega)
      obtain ⟨m',hr',hm'⟩ := loadCycle fetch hb hs hd hh (by omega) hm
      exact ⟨m',by simpa [Nat.mul_succ,Nat.add_assoc] using InputRelocation.append_run hr hr',hm'⟩
  obtain ⟨out,hr,hout⟩ := progress w le_rfl
  have exit : step P ⟨pc+2,out⟩ = some ⟨pc+8,out⟩ := by
    unfold step
    rw [show P.getD (pc+2) .halt = .branch .ge (reg lane) (reg header) (pc+8) from fetch 2]
    simp [IntRAM.read,comparison,hout.hlane,hout.hwidth]
  refine ⟨out,?_,hout.hbank,hout.hwidth,hout.hlane,hout.hin,hout.copied,hout.keep⟩
  rw [show 6*w+3 = (2+6*w)+1 by omega]
  exact execNext hr exit

end TwoSquaresMachine.BankLayout

namespace TwoSquaresMachine.BankLayout

open ANTLocal.IntRAM Assembly
open ANTLocal.RandomIntRAM (deterministicCode)

/-- Interpret the bank as a little-endian natural number for the mathematical
specification. The machine itself retains the individual bits. -/
def wordNat (m : Memory) (addr len : ℕ) : ℕ :=
  Nat.ofDigits 2 ((List.range len).map fun i ↦ (m (addr+i)).toNat)

private theorem word_value {m : Memory} {addr s : ℕ} (n : ℕ)
    (hw : (binaryDigits n).length ≤ s)
    (hb : ∀ i < (binaryDigits n).length, m (addr+i) = ((binaryDigits n).getD i 0 : ℤ))
    (hz : ∀ i, (binaryDigits n).length ≤ i → i < s → m (addr+i) = 0) :
    wordNat m addr s = n := by
  let w := (binaryDigits n).length
  have same : ((List.range w).map fun i ↦ (m (addr+i)).toNat) = binaryDigits n := by
    apply List.ext_getElem (by simp [w])
    intro i hi hi'
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi'] using
      congrArg Int.toNat (hb i hi')
  have base : wordNat m addr w = n := by
    unfold wordNat
    rw [same]
    by_cases h : n = 0
    · simp [binaryDigits,h,Nat.ofDigits]
    · simp [binaryDigits,h,Nat.ofDigits_digits]
  suffices pad : ∀ t : ℕ, w ≤ t → t ≤ s → wordNat m addr t = n from pad s hw le_rfl
  intro t ht h'
  induction t with
  | zero => simpa [show w = 0 by omega] using base
  | succ t ih =>
    by_cases eq : t+1 = w
    · simpa [eq] using base
    · have le : w ≤ t := by omega
      have hzero : m (addr+t) = 0 := hz t le (by omega)
      unfold wordNat
      simp [List.range_succ,Nat.ofDigits_append,hzero,Nat.ofDigits]
      exact ih le (by omega)

/-- The actual deterministic attempt has copied every canonical digit of the
modulus into its separate zero-padded word by program counter 61. The recorded
natural value of that word is exactly the original modulus magnitude. -/
theorem attempt_loads_modulus (p g : ℤ) :
    let n := (serialize [p,g]).length
    let w := (binaryDigits p.natAbs).length
    let s := 2*w+2
    let addr := baseAddress s 0
    ∃ out,
      run attemptProgram ⟨0,inputMemory [p,g]⟩ (4 + (5*(n-2)+1) + 38 + (5*s+2) + (6*w+3)) =
        some ⟨61,out⟩ ∧
      out width = (w : ℤ) ∧ out span = (s : ℤ) ∧ out roundLimit = (s+1 : ℕ) ∧
      (∀ j < 17, out (modulus+j) = (baseAddress s j : ℕ)) ∧
      (∀ i < w, out (addr+i) = ((binaryDigits p.natAbs).getD i 0 : ℤ)) ∧
      (∀ i, w ≤ i → i < s → out (addr+i) = 0) ∧ wordNat out addr s = p.natAbs := by
  let w := (binaryDigits p.natAbs).length
  let s := 2*w+2
  let addr := baseAddress s 0
  obtain ⟨m,hr,hw,hs,hl,hbanks,hbits⟩ := attempt_modulus_payload p g
  have ha : addr = 300+s := by simp [addr,baseAddress]
  have haddr : 64 ≤ addr := by omega
  have hclear (i : Fin 6) : attemptProgram.getD (47+i.val) .halt =
      (deterministicCode ((clearWord modulus).emit 47)).getD i.val .halt := by
    fin_cases i <;> rfl
  obtain ⟨cleared,hRun,hBank,hSpan,_,hZeros,hKeep⟩ :=
    clear_word_run attemptProgram 47 s addr modulus m (by decide) haddr hs (hbanks 0 (by decide)) hclear
  have hW : cleared width = (w : ℤ) :=
    (hKeep width (by decide) (by decide) (.inl (by change 3<addr; omega))).trans hw
  have hload (i : Fin 8) : attemptProgram.getD (53+i.val) .halt =
      (deterministicCode ((blocks [put inputPtr (imm (259 : ℕ)),
        up lane (reg width) (blocks [set modulus lane (ind inputPtr), bump inputPtr])]).emit 53)).getD i.val .halt := by
    fin_cases i <;> rfl
  have hgap : 259+w ≤ addr := by dsimp [s] at ha; omega
  obtain ⟨out,hLoad,_,hWidth,_,_,hCopy,hFrame⟩ :=
    load_word_run attemptProgram 53 w addr modulus width 259 cleared
      (by decide) (by decide) hgap (.inl rfl) hBank hW hload
  have hDigits (i : ℕ) (hi : i < w) :
      out (addr+i) = ((binaryDigits p.natAbs).getD i 0 : ℤ) := by
    have hh := hKeep (259+i)
      (by change 259+i≠13; omega) (by change 259+i≠19; omega) (.inl (by omega))
    exact (hCopy i hi).trans (hh.trans (hbits i hi))
  have hTail (i : ℕ) (hi : w ≤ i) (hi' : i < s) : out (addr+i) = 0 := by
    have hh := hFrame (addr+i)
      (by change addr+i≠13; omega) (by change addr+i≠19; omega)
      (by change addr+i≠20; omega) (.inr (by omega))
    exact hh.trans (hZeros i hi')
  have hLower (k : ℕ) (hk : k < addr) (h1 : k ≠ lane) (h2 : k ≠ ptr) (h3 : k ≠ inputPtr) :
      out k = m k :=
    (hFrame k h1 h2 h3 (.inl hk)).trans (hKeep k h1 h2 (.inl hk))
  refine ⟨out,InputRelocation.append_run (InputRelocation.append_run hr hRun) hLoad,
    hWidth,(hLower span (by change 5<addr; omega) (by decide) (by decide) (by decide)).trans hs,
    (hLower roundLimit (by change 10<addr; omega) (by decide) (by decide) (by decide)).trans hl,
    ?_,hDigits,hTail,word_value p.natAbs (by change w ≤ s; dsimp [s]; omega) hDigits hTail⟩
  intro j hj
  refine (hLower (modulus+j) (by change 32+j<addr; omega) ?_ ?_ ?_).trans (hbanks j hj)
  · change 32+j≠13
    omega
  · change 32+j≠19
    omega
  · change 32+j≠20
    omega

end TwoSquaresMachine.BankLayout

namespace TwoSquaresMachine.Multiplication

open ANTLocal.IntRAM Assembly Timing

/-- Reach the specified state within a counted number of actual instructions. -/
def Path (P : Program) (s u : State) (bound : ℕ) : Prop :=
  ∃ t≤bound, run P s t = some u

theorem path_trans {P : Program} {s v u : State} {a b : ℕ}
    (x : Path P s v a) (y : Path P v u b) : Path P s u (a+b) := by
  obtain ⟨i,hi,r⟩ := x
  obtain ⟨j,hj,t⟩ := y
  have app (k : ℕ) : run P s (i+k) = run P v k := by
    induction k with
    | zero => exact r
    | succ k ih => simp [run,ih]
  exact ⟨i+j,Nat.add_le_add hi hj,(app j).trans t⟩

theorem path1 {P : Program} {s u : State} (h : step P s = some u) : Path P s u 1 :=
  ⟨1,le_rfl,h⟩

theorem bound_mono {P s u a b} (h : Path P s u a) (le : a≤b) : Path P s u b :=
  let ⟨t,ht,r⟩ := h; ⟨t,ht.trans le,r⟩

/-- Execution of an ascending loop once its body (including its final counter write)
has been verified. Its instruction bound includes its tests and backwards jumps. -/
theorem ascending {P : Program} {pc stop exit jump : ℕ} {m : Memory} {i lim : ℕ}
    (Inv : ℕ → Memory → Prop) (bodyCost : ℕ)
    (headOp : P.getD pc .halt = .arithmetic .add (imm 0) (imm 0) (.direct i))
    (testOp : P.getD (pc+1) .halt = .branch .ge (reg i) (reg lim) exit)
    (jumpOp : P.getD jump .halt = .branch .eq (imm 0) (imm 0) (pc+1))
    (init : Inv 0 (Function.update m i 0))
    (controls : ∀ j v, Inv j v → v i=(j:ℤ) ∧ v lim=(stop:ℤ))
    (body : ∀ j<stop, ∀ v, Inv j v → ∃ z,
      Path P ⟨pc+2,v⟩ ⟨jump,z⟩ bodyCost ∧ Inv (j+1) z) :
    ∃ out, Path P ⟨pc,m⟩ ⟨exit,out⟩ (2+stop*(2+bodyCost)) ∧ Inv stop out := by
  have stages (j : ℕ) (hj : j≤stop) : ∃ v, Path P ⟨pc,m⟩ ⟨pc+1,v⟩ (1+j*(2+bodyCost)) ∧ Inv j v := by
    induction j with
    | zero =>
      refine ⟨_,?_,init⟩
      simp only [Nat.zero_mul,Nat.add_zero]
      apply path1
      unfold step
      rw [headOp]
      simp [IntRAM.read,arithmetic,address]
    | succ j ih =>
      have lt : j<stop := by omega
      obtain ⟨v,pre,hold⟩ := ih (by omega)
      obtain ⟨ci,cl⟩ := controls _ _ hold
      have pass : Path P ⟨pc+1,v⟩ ⟨pc+2,v⟩ 1 := by
        apply path1; unfold step; rw [testOp]
        simp [IntRAM.read,comparison,ci,cl,show ¬stop≤j by omega]
      obtain ⟨z,r,next⟩ := body _ lt _ hold
      have back : Path P ⟨jump,z⟩ ⟨pc+1,z⟩ 1 := by
        apply path1; unfold step; rw [jumpOp]; simp [IntRAM.read,comparison]
      refine ⟨z,bound_mono (path_trans (path_trans (path_trans pre pass) r) back) ?_,next⟩
      rw [Nat.succ_mul]; omega
  obtain ⟨out,pre,endInv⟩ := stages stop le_rfl
  obtain ⟨ci,cl⟩ := controls _ _ endInv
  have done : Path P ⟨pc+1,out⟩ ⟨exit,out⟩ 1 := by
    apply path1; unfold step; rw [testOp]; simp [IntRAM.read,comparison,ci,cl]
  exact ⟨out,bound_mono (path_trans pre done) (by omega),endInv⟩

/-- The fixed allocation used by setup for the first two operands and the three
working words of its first modular product. -/
def addressOf (w bank : ℕ) := 300+(bank-31)*w
def registers (w : ℕ) (m : Memory) : Prop :=
  m span=(w:ℤ) ∧ ∀ bank, 32≤bank → bank≤48 → m bank=(addressOf w bank : ℤ)
def bits (m : Memory) (base w : ℕ) : Prop := ∀ j<w, m (base+j)=0 ∨ m (base+j)=1

def updateGet (m : Memory) (dst base j : ℕ) :=
  Function.update (Function.update m ptr (↑(base+j):ℤ)) dst (m (base+j))
def updateSet (m : Memory) (base j : ℕ) (v : ℤ) :=
  Function.update (Function.update m ptr (↑(base+j):ℤ)) (base+j) v

theorem get_pair {P : Program} {pc dst bank i base j : ℕ} {m : Memory}
    (op0 : P.getD pc .halt = .arithmetic .add (reg bank) (reg i) (.direct ptr))
    (op1 : P.getD (pc+1) .halt = .arithmetic .add (ind ptr) (imm 0) (.direct dst))
    (rh : m bank=(base:ℤ)) (ih : m i=(j:ℤ)) (big : 64≤base) :
    Path P ⟨pc,m⟩ ⟨pc+2,updateGet m dst base j⟩ 2 := by
  let n := Function.update m ptr (↑(base+j):ℤ)
  have a : Path P ⟨pc,m⟩ ⟨pc+1,n⟩ 1 := by
    apply path1; unfold step; rw [op0]; simp [IntRAM.read,arithmetic,address,rh,ih,n]
  have b : Path P ⟨pc+1,n⟩ ⟨pc+2,updateGet m dst base j⟩ 1 := by
    apply path1; unfold step; rw [op1]
    simp (disch := omega) [IntRAM.read,arithmetic,address,n,updateGet,ptr,
      show 0≤(base:ℤ)+j by positivity, show ((base:ℤ)+j).toNat=base+j by omega]
  exact path_trans a b

theorem set_pair {P : Program} {pc bank i base j : ℕ} {m : Memory} {x : Operand} {v : ℤ}
    (op0 : P.getD pc .halt = .arithmetic .add (reg bank) (reg i) (.direct ptr))
    (op1 : P.getD (pc+1) .halt = .arithmetic .add x (imm 0) (.indirect ptr))
    (rh : m bank=(base:ℤ)) (ih : m i=(j:ℤ)) (big : 64≤base)
    (valOK : IntRAM.read (Function.update m ptr (↑(base+j):ℤ)) x = some v) :
    Path P ⟨pc,m⟩ ⟨pc+2,updateSet m base j v⟩ 2 := by
  let n := Function.update m ptr (↑(base+j):ℤ)
  have a : Path P ⟨pc,m⟩ ⟨pc+1,n⟩ 1 := by
    apply path1; unfold step; rw [op0]; simp [IntRAM.read,arithmetic,address,rh,ih,n]
  have b : Path P ⟨pc+1,n⟩ ⟨pc+2,updateSet m base j v⟩ 1 := by
    apply path1; unfold step; rw [op1]
    have hv : IntRAM.read n x=some v := valOK
    simp only [hv]
    simp [IntRAM.read,arithmetic,address,n,updateSet,show 0≤(base:ℤ)+j by positivity,
      show ((base:ℤ)+j).toNat=base+j by omega]
  exact path_trans a b

theorem incr_step {P : Program} {pc i j : ℕ} {m : Memory}
    (op : P.getD pc .halt = .arithmetic .add (reg i) (imm 1) (.direct i)) (r : m i=(j:ℤ)) :
    Path P ⟨pc,m⟩ ⟨pc+1,Function.update m i (↑(j+1):ℤ)⟩ 1 := by
  apply path1; unfold step; rw [op]; simp [IntRAM.read,arithmetic,address,r]

/-- Frame used in word copying, clearing and shifting. The loop's own temporaries
and the already written prefix of the destination are the only cells it can alter. -/
def moveFrame (orig m : Memory) (d j : ℕ) : Prop :=
  ∀ k, k≠ptr → k≠xDigit → k≠lane → k≠carry → (k<d ∨ d+j≤k) → m k=orig k

private def movedDigit (copy : Bool) (orig : Memory) (a j : ℕ) : ℤ :=
  if copy then orig (a+j) else 0

private structure MoveInv (copy : Bool) (orig : Memory) (a d w j : ℕ) (m : Memory) : Prop where
  frame : moveFrame orig m d j
  index : m lane=(j:ℤ)
  prefixOK : ∀ k<j, m (d+k)=movedDigit copy orig a k

/-- The full copy or clear loop with the prefix and disjoint-memory guarantees
needed when it is followed by a different array subroutine. -/
theorem wordMove_run (copy : Bool) (P : Program) (pc src dst a d w : ℕ) (orig : Memory)
    (loc : Occurs P pc (if copy then copyWord src dst else clearWord dst))
    (rs : orig src=(a:ℤ)) (rd : orig dst=(d:ℤ)) (spanOK : orig span=(w:ℤ))
    (hs : 32≤src) (hsc : src<d) (hd : 32≤dst) (hdc : dst<d) (da : 64≤a) (dd : 64≤d)
    (compat : compatibleWords a d w) :
    let len := if copy then 8 else 6
    let cost := if copy then 2+7*w else 2+5*w
    ∃ out, Path P ⟨pc,orig⟩ ⟨pc+len,out⟩ cost ∧ moveFrame orig out d w ∧
      ∀ k<w, out (d+k)=if copy then orig (a+k) else 0 := by
  let len : ℕ := if copy then 8 else 6
  let cost : ℕ := if copy then 5 else 3
  let I := MoveInv copy orig a d w
  have controls (j v) (h : I j v) : v lane=(j:ℤ) ∧ v span=(w:ℤ) :=
    ⟨h.index,(h.frame span (by decide) (by decide) (by decide) (by decide)
      (.inl (by change 5<d; omega))).trans spanOK⟩
  have init : I 0 (Function.update orig lane 0) := by
    refine ⟨?_,by simp,by omega⟩
    intro k _ _ h _ _
    exact Function.update_of_ne h ..
  have stepBody (j : ℕ) (hj : j<w) (m : Memory) (h : I j m) :
      ∃ v, Path P ⟨pc+2,m⟩ ⟨pc+(len-1),v⟩ cost ∧ I (j+1) v := by
    let x := movedDigit copy orig a j
    have ha : m src=(a:ℤ) := (h.frame src (by change src≠19; omega) (by change src≠15; omega)
      (by change src≠13; omega) (by change src≠18; omega) (.inl hsc)).trans rs
    have hD : m dst=(d:ℤ) := (h.frame dst (by change dst≠19; omega) (by change dst≠15; omega)
      (by change dst≠13; omega) (by change dst≠18; omega) (.inl hdc)).trans rd
    have X : m (a+j) = orig (a+j) := by
      apply h.frame <;> first | change _≠19; omega | change _≠15; omega | change _≠13; omega
                              | change _≠18; omega | unfold compatibleWords at compat; omega
    let v := if copy then updateGet m xDigit a j else m
    let u := updateSet v d j x
    let z := Function.update u lane (↑(j+1):ℤ)
    have dest : v dst=(d:ℤ) := by
      cases copy <;> simp (disch := omega) [v,updateGet,xDigit,ptr,Function.update_apply,hD]
    have ind : v lane=(j:ℤ) := by
      cases copy <;> simp [v,updateGet,xDigit,ptr,lane,h.index]
    have ind2 : u lane=(j:ℤ) := by
      simpa (disch := omega) [u,updateSet,lane,ptr] using ind
    have frame {k} (p : k≠ptr) (xx : k≠xDigit) (ll : k≠lane) (ne : k ≠ d+j) : z k = m k := by
      cases copy <;> simp [z,u,v,updateGet,updateSet,Function.update_apply,p,xx,ll,ne]
    have latest : z (d+j) = x := by simp (disch := omega) [z,u,updateSet,lane]
    refine ⟨z,?_,?_,by simp [z],?_⟩
    · cases copy with
      | false =>
        have a2 := set_pair (P:=P) (pc:=pc+2) (x:=imm 0) (v:=0)
          (show P.getD (pc+2) .halt = _ from loc ⟨2,of_decide_eq_true rfl⟩)
          (show P.getD (pc+3) .halt = _ from loc ⟨3,of_decide_eq_true rfl⟩) hD h.index dd rfl
        have a3 := incr_step (P:=P) (pc:=pc+4)
          (show P.getD (pc+4) .halt = _ from loc ⟨4,of_decide_eq_true rfl⟩) ind2
        exact path_trans a2 a3
      | true =>
        have r0 := get_pair (P:=P) (pc:=pc+2) (dst:=xDigit)
          (show P.getD (pc+2) .halt = _ from loc ⟨2,of_decide_eq_true rfl⟩)
          (show P.getD (pc+3) .halt = _ from loc ⟨3,of_decide_eq_true rfl⟩) ha h.index da
        have vx : IntRAM.read (Function.update v ptr (↑(d+j):ℤ)) (reg xDigit)=some x := by
          simp [IntRAM.read,v,x,updateGet,movedDigit,xDigit,ptr,X]
        have r1 := set_pair (P:=P) (pc:=pc+4)
          (show P.getD (pc+4) .halt = _ from loc ⟨4,of_decide_eq_true rfl⟩)
          (show P.getD (pc+5) .halt = _ from loc ⟨5,of_decide_eq_true rfl⟩) dest ind dd vx
        have r2 := incr_step (P:=P) (pc:=pc+6)
          (show P.getD (pc+6) .halt = _ from loc ⟨6,of_decide_eq_true rfl⟩) ind2
        exact path_trans (path_trans r0 r1) r2
    · intro k p xx ll cc outside
      exact (frame p xx ll (by omega)).trans (h.frame k p xx ll cc (by omega))
    · intro k hk
      rcases Nat.lt_or_eq_of_le (show k≤j by omega) with pre|rfl
      · exact (frame (by change d+k≠19; omega) (by change d+k≠15; omega)
          (by change d+k≠13; omega) (by omega)).trans (h.prefixOK k pre)
      · exact latest
  have op0 : P.getD pc .halt = .arithmetic .add (imm 0) (imm 0) (.direct lane) := by
    cases copy <;> exact loc ⟨0,of_decide_eq_true rfl⟩
  have op1 : P.getD (pc+1) .halt = .branch .ge (reg lane) (reg span) (pc+len) := by
    cases copy <;> exact loc ⟨1,of_decide_eq_true rfl⟩
  have last : P.getD (pc+(len-1)) .halt = .branch .eq (imm 0) (imm 0) (pc+1) := by
    cases copy with
    | true => exact loc ⟨7,of_decide_eq_true rfl⟩
    | false => exact loc ⟨5,of_decide_eq_true rfl⟩
  obtain ⟨out,r,inv⟩ := ascending I cost op0 op1 last init controls stepBody
  refine ⟨out,bound_mono r ?_,inv.frame,inv.prefixOK⟩
  cases copy <;> simp [cost] <;> omega

/-- Full zero-fill left shift with its frame, retained digits and discarded top bit. -/
theorem shift_zero_run (P : Program) (pc bank d w : ℕ) (m : Memory)
    (loc : Occurs P pc (shiftOne bank (imm 0))) (hb : 32≤bank) (small : bank<d)
    (large : 64≤d) (rb : m bank=(d:ℤ)) (rw : m span=(w:ℤ)) :
    ∃ out, Path P ⟨pc,m⟩ ⟨pc+10,out⟩ (3+8*w) ∧ moveFrame m out d w ∧
      ∀ k<w, out (d+k) = if k=0 then 0 else m (d+(k-1)) := by
  let first := Function.update m carry 0
  let low := fun j : ℕ => if j=0 then (0:ℤ) else m (d+(j-1))
  let I := fun (j : ℕ) (u : Memory) => moveFrame m u d j ∧ u lane=(j:ℤ) ∧
    u carry=low j ∧ ∀ k<j, u (d+k)=low k
  have init1 : Path P ⟨pc,m⟩ ⟨pc+1,first⟩ 1 := by
    apply path1; unfold step
    rw [show P.getD pc .halt = .arithmetic .add (imm 0) (imm 0) (.direct carry)
      from loc ⟨0,of_decide_eq_true rfl⟩]
    simp [IntRAM.read,arithmetic,address,first]
  have init : I 0 (Function.update first lane 0) := by
    refine ⟨?_,by simp,by simp [first,low,lane,carry],by omega⟩
    intro k p xx ll cc _
    simp [first,Function.update_apply,ll,cc]
  have controls (j v) (h : I j v) : v lane=(j:ℤ) ∧ v span=(w:ℤ) :=
    ⟨h.2.1,(h.1 span (by decide) (by decide) (by decide) (by decide)
      (.inl (by change 5<d; omega))).trans rw⟩
  have body (j : ℕ) (hj : j<w) (u : Memory) (hu : I j u) :
      ∃ v, Path P ⟨pc+3,u⟩ ⟨pc+9,v⟩ 6 ∧ I (j+1) v := by
    have bankMem : u bank=(d:ℤ) := (hu.1 bank (by change bank≠19; omega)
      (by change bank≠15; omega) (by change bank≠13; omega) (by change bank≠18; omega)
      (.inl small)).trans rb
    have old : u (d+j)=m (d+j) := hu.1 _ (by change _≠19; omega) (by change _≠15; omega)
      (by change _≠13; omega) (by change _≠18; omega) (.inr le_rfl)
    let a := updateGet u xDigit d j
    let b := updateSet a d j (u carry)
    let c := Function.update b carry (u (d+j))
    let e := Function.update c lane (↑(j+1):ℤ)
    have q1 := get_pair (P:=P) (pc:=pc+3) (dst:=xDigit)
      (show P.getD (pc+3) .halt = _ from loc ⟨3,of_decide_eq_true rfl⟩)
      (show P.getD (pc+4) .halt = _ from loc ⟨4,of_decide_eq_true rfl⟩) bankMem hu.2.1 large
    have ba : a bank=(d:ℤ) := by
      simpa (disch := omega) [a,updateGet,xDigit,ptr,Function.update_apply] using bankMem
    have la : a lane=(j:ℤ) := by simpa [a,updateGet,xDigit,ptr,lane] using hu.2.1
    have va : IntRAM.read (Function.update a ptr (↑(d+j):ℤ)) (reg carry)=some (u carry) := by
      simp [IntRAM.read,a,updateGet,ptr,xDigit,carry]
    have q2 := set_pair (P:=P) (pc:=pc+5)
      (show P.getD (pc+5) .halt = _ from loc ⟨5,of_decide_eq_true rfl⟩)
      (show P.getD (pc+6) .halt = _ from loc ⟨6,of_decide_eq_true rfl⟩) ba la large va
    have q3 : Path P ⟨pc+7,b⟩ ⟨pc+8,c⟩ 1 := by
      apply path1; unfold step
      rw [show P.getD (pc+7) .halt = .arithmetic .add (reg xDigit) (imm 0) (.direct carry)
        from loc ⟨7,of_decide_eq_true rfl⟩]
      simp (disch := omega) [IntRAM.read,arithmetic,address,c,b,a,updateSet,updateGet,ptr,xDigit]
    have lc : c lane=(j:ℤ) := by
      simpa (disch := omega) [c,b,updateSet,ptr,lane,carry] using la
    have q4 := incr_step (P:=P) (pc:=pc+8)
      (show P.getD (pc+8) .halt = _ from loc ⟨8,of_decide_eq_true rfl⟩) lc
    have frame {k : ℕ} (p : k≠ptr) (xx : k≠xDigit) (ll : k≠lane) (cc : k≠carry)
        (ne : k≠d+j) : e k=u k := by
      simp [e,c,b,a,updateGet,updateSet,Function.update_apply,p,xx,ll,cc,ne]
    refine ⟨e,path_trans (path_trans (path_trans q1 q2) q3) q4,?_,by simp [e],?_,?_⟩
    · intro k p xx ll cc rr
      exact (frame p xx ll cc (by omega)).trans (hu.1 k p xx ll cc (by omega))
    · simp [e,c,lane,carry,low,old]
    · intro k hk
      rcases Nat.lt_or_eq_of_le (show k≤j by omega) with lt|rfl
      · exact (frame (by change _≠19; omega) (by change _≠15; omega) (by change _≠13; omega)
          (by change _≠18; omega) (by omega)).trans (hu.2.2.2 k lt)
      · simpa (disch := omega) [e,c,b,updateSet,lane,carry] using hu.2.2.1
  obtain ⟨out,r,inv⟩ := ascending I 6
    (show P.getD (pc+1) .halt = .arithmetic .add (imm 0) (imm 0) (.direct lane)
      from loc ⟨1,of_decide_eq_true rfl⟩)
    (show P.getD (pc+2) .halt = .branch .ge (reg lane) (reg span) (pc+10)
      from loc ⟨2,of_decide_eq_true rfl⟩)
    (show P.getD (pc+9) .halt = .branch .eq (imm 0) (imm 0) (pc+2)
      from loc ⟨9,of_decide_eq_true rfl⟩) init controls body
  exact ⟨out,bound_mono (path_trans init1 r) (by omega),inv.1,inv.2.2.2⟩

/-- Expansion of a shifted word including the bit removed at its high end. -/
theorem double_word {m n : Memory} {d w : ℕ}
    (h : ∀ i<w, n (d+i)=if i=0 then 0 else m (d+(i-1))) :
    wordValue n d w + 2^w*(if w=0 then 0 else m (d+(w-1))) = 2*wordValue m d w := by
  induction w with
  | zero => simp [wordValue]
  | succ w ih =>
    have prev := ih (fun i hi => h i (by omega))
    have cur := h w (by omega)
    simp only [Nat.add_one_sub_one,Nat.add_one_ne_zero,ite_false,wordValue,pow_succ]
    rw [cur]
    linear_combination prev

end TwoSquaresMachine.Multiplication
namespace TwoSquaresMachine.Multiplication

open ANTLocal.IntRAM Assembly Timing

private abbrev legal (b : ℕ) := 32≤b ∧ b≤48
private abbrev limb (w : ℕ) (m : Memory) (bank j : ℕ) := m (addressOf w bank+j)
private abbrev val (w : ℕ) (m : Memory) (bank : ℕ) := wordValue m (addressOf w bank) w
private abbrev binary (w : ℕ) (m : Memory) (bank : ℕ) := bits m (addressOf w bank) w

private theorem bank_large (w b : ℕ) : 64≤addressOf w b := by unfold addressOf; omega
private theorem intervals {w a b : ℕ} (lo : 32≤a) (lt : a<b) :
    addressOf w a+w ≤ addressOf w b := by
  have h := Nat.mul_le_mul_right w (show a-31+1 ≤ b-31 by omega)
  rw [Nat.add_mul,Nat.one_mul] at h
  unfold addressOf
  omega
private theorem compatibles (w : ℕ) {a d : ℕ} (ha : legal a) (hd : legal d) :
    compatibleWords (addressOf w a) (addressOf w d) w := by
  rcases lt_trichotomy a d with lt|eq|gt
  · exact Or.inr (.inl (intervals ha.1 lt))
  · exact Or.inl (congrArg _ eq)
  · exact Or.inr (.inr (intervals hd.1 gt))

private theorem valCongr {m n : Memory} {a b w : ℕ}
    (h : ∀ i<w, m (a+i)=n (b+i)) : wordValue m a w=wordValue n b w := by
  induction w with
  | zero => rfl
  | succ w ih => rw [wordValue,wordValue,h w (by omega),ih (fun i hi => h i (by omega))]

/-- Memory outside the destination word and the small internal registers. -/
private def Outside (w d : ℕ) (old new : Memory) : Prop :=
  ∀ k, ¬combineWorkRegister k → (k<addressOf w d ∨ addressOf w d+w≤k) → new k=old k

private theorem outside_move {w d : ℕ} {m n : Memory} (h : moveFrame m n (addressOf w d) w) :
    Outside w d m n := by
  intro k keep rr
  simp only [combineWorkRegister,not_or] at keep
  obtain ⟨laneK,ptrK,xK,yK,vK,cK⟩ := keep
  exact h k ptrK xK laneK cK rr

private theorem outside_reg {w d : ℕ} {m n : Memory} (h : Outside w d m n) (safe : registers w m) :
    registers w n := by
  constructor
  · exact (h span (by unfold combineWorkRegister; decide) (.inl (by have := bank_large w d; change 5<_; omega))).trans safe.1
  · intro k l u
    apply Eq.trans (h k ?_ (.inl (by have := bank_large w d; omega))) (safe.2 k l u)
    unfold combineWorkRegister
    change ¬ (k=13 ∨ k=19 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18)
    omega

private theorem outside_index {w d : ℕ} {m n : Memory} (h : Outside w d m n) :
    n productIndex=m productIndex := h _ (by unfold combineWorkRegister; decide)
      (.inl (by have := bank_large w d; change 11<_; omega))

private theorem outside_limb {w d b i : ℕ} {m n : Memory} (h : Outside w d m n)
    (hd : legal d) (hb : legal b) (ne : b≠d) (hi : i<w) : limb w n b i=limb w m b i := by
  apply h
  · have := bank_large w b
    unfold combineWorkRegister
    change ¬ (addressOf w b+i=13 ∨ addressOf w b+i=19 ∨ addressOf w b+i=15 ∨
      addressOf w b+i=16 ∨ addressOf w b+i=17 ∨ addressOf w b+i=18)
    omega
  · rcases lt_or_gt_of_ne ne with lt|gt
    · have := intervals (w:=w) hb.1 lt
      left; omega
    · have := intervals (w:=w) hd.1 gt
      right; omega

private theorem outside_val {w d b} {m n : Memory} (h : Outside w d m n)
    (hd : legal d) (hb : legal b) (ne : b≠d) : val w n b=val w m b :=
  valCongr (fun _ hi => outside_limb h hd hb ne hi)
private theorem outside_bits {w d b} {m n : Memory} (h : Outside w d m n)
    (hd : legal d) (hb : legal b) (ne : b≠d) (old : binary w m b) : binary w n b := by
  intro i hi
  change limb w n b i=0 ∨ limb w n b i=1
  rw [outside_limb h hd hb ne hi]
  exact old i hi

private theorem loadWord_run (copy : Bool) (P : Program) (pc w a d : ℕ) (m : Memory)
    (ha : legal a) (hd : legal d) (safe : registers w m)
    (loc : Occurs P pc (if copy then copyWord a d else clearWord d)) :
    let len := if copy then 8 else 6
    let dur := if copy then 2+7*w else 2+5*w
    ∃ out, Path P ⟨pc,m⟩ ⟨pc+len,out⟩ dur ∧ registers w out ∧ Outside w d m out ∧
      ∀ i<w, limb w out d i=if copy then limb w m a i else 0 := by
  have rd := safe.2 d hd.1 hd.2
  have ra := safe.2 a ha.1 ha.2
  have big := bank_large w d
  obtain ⟨out,r,f,h⟩ := wordMove_run copy P pc a d _ _ w m loc ra rd safe.1 ha.1
    (by have := ha.2; omega) hd.1 (by have := hd.2; omega) (bank_large w a) big (compatibles w ha hd)
  exact ⟨out,r,outside_reg (outside_move f) safe,outside_move f,h⟩

private theorem carry_cong {x y c M : ℤ} (h : x+M*c=y) : x≡y [ZMOD M] := by
  apply Int.modEq_iff_dvd.mpr
  exact ⟨c,by omega⟩

private structure ProductInv (w : ℕ) (orig : Memory) (j : ℕ) (m : Memory) : Prop where
  regs : registers w m
  index : m productIndex=(j:ℤ)
  multiplier : ∀ k<w, limb w m base k=limb w orig base k
  termBits : binary w m term
  accBits : binary w m accumulator
  termEq : val w m term ≡ val w orig power * 2^j [ZMOD 2^w]
  accEq : val w m accumulator ≡ val w orig power * wordValue orig (addressOf w base) j [ZMOD 2^w]

private theorem shift_fullIn (P : Program) (w : ℕ) (m : Memory) (safe : registers w m) (old : binary w m term)
    (loc : Occurs P 158 (shiftOne term (imm 0))) :
    ∃ n, Path P ⟨158,m⟩ ⟨168,n⟩ (3+8*w) ∧ registers w n ∧
      Outside w term m n ∧ binary w n term ∧ val w n term ≡ 2*val w m term [ZMOD 2^w] := by
  have big := bank_large w term
  obtain ⟨n,r,f,digits⟩ := shift_zero_run _ _ term (addressOf w term) w m loc
    (by decide) (by change 46<_; omega) big (safe.2 _ (by decide) (by decide)) safe.1
  have frame : Outside w term m n := outside_move f
  refine ⟨n,r,outside_reg frame safe,frame,?_,carry_cong (double_word digits)⟩
  intro i hi
  rw [digits i hi]
  by_cases z : i=0
  · simp [z]
  · simpa [z] using old (i-1) (by omega)

private theorem add_fullIn (P : Program) (w : ℕ) (m : Memory) (safe : registers w m) (A : binary w m accumulator)
    (B : binary w m term) (loc : Occurs P 141 (combine false accumulator term accumulator)) :
    ∃ n, Path P ⟨141,m⟩ ⟨158,n⟩ (3+15*w) ∧ registers w n ∧
      Outside w accumulator m n ∧ binary w n accumulator ∧
      val w n accumulator ≡ val w m accumulator+val w m term [ZMOD 2^w] := by
  have big := bank_large w accumulator
  obtain ⟨t,n,_,upper,r,_,bitsN,frame,eqn⟩ := combine_run false P 141
    accumulator term accumulator _ _ _ w m loc (by decide) (by decide) (by decide)
    (by change 47<_; omega) (by change 46<_; omega) (by change 47<_; omega)
    (by omega) (by have := bank_large w term; omega)
    (safe.2 accumulator (by decide) (by decide)) (safe.2 term (by decide) (by decide))
    (safe.2 accumulator (by decide) (by decide)) safe.1 (Or.inl rfl)
    (compatibles w (by decide : legal term) (by decide : legal accumulator)) A B
  have stable : Outside w accumulator m n := frame
  exact ⟨n,⟨t,upper,r⟩,outside_reg stable safe,stable,bitsN,carry_cong eqn⟩

private theorem shift_full (w : ℕ) (m : Memory) (safe : registers w m) (old : binary w m term)
    (loc : Occurs attemptProgram 158 (shiftOne term (imm 0))) :
    ∃ n, Path attemptProgram ⟨158,m⟩ ⟨168,n⟩ (3+8*w) ∧ registers w n ∧
      Outside w term m n ∧ binary w n term ∧ val w n term ≡ 2*val w m term [ZMOD 2^w] := by
  exact shift_fullIn attemptProgram w m safe old loc

private theorem add_full (w : ℕ) (m : Memory) (safe : registers w m) (A : binary w m accumulator)
    (B : binary w m term) (loc : Occurs attemptProgram 141 (combine false accumulator term accumulator)) :
    ∃ n, Path attemptProgram ⟨141,m⟩ ⟨158,n⟩ (3+15*w) ∧ registers w n ∧
      Outside w accumulator m n ∧ binary w n accumulator ∧
      val w n accumulator ≡ val w m accumulator+val w m term [ZMOD 2^w] := by
  exact add_fullIn attemptProgram w m safe A B loc

private theorem unchangedSmall {w : ℕ} {m n : Memory} (h : ∀ k, k≠ptr → k≠outerBit → n k=m k)
    (safe : registers w m) :
    registers w n ∧ n productIndex=m productIndex ∧
      ∀ b k, limb w n b k=limb w m b k := by
  refine ⟨⟨(h span (by decide) (by decide)).trans safe.1,?_⟩,h productIndex (by decide) (by decide),?_⟩
  · intro b l u
    exact (h b (by change b≠19; omega) (by change b≠23; omega)).trans (safe.2 b l u)
  · intro b k
    have := bank_large w b
    exact h _ (by change _≠19; omega) (by change _≠23; omega)

-- The static targets are landings in one multiplication of the complete trial.
set_option maxRecDepth 50000 in
private theorem moveLocations :
    Occurs attemptProgram 122 (clearWord accumulator) ∧
    Occurs attemptProgram 128 (copyWord power term) ∧
    Occurs attemptProgram 170 (copyWord accumulator product) := by
  refine ⟨?_,?_,?_⟩ <;> unfold Occurs <;> decide

private theorem sameBits {w a b} {u v : Memory} (eq : ∀ i<w, limb w u a i=limb w v b i)
    (H : binary w v b) : binary w u a := by
  intro i hi
  change limb w u a i=0 ∨ limb w u a i=1
  rw [eq i hi]
  exact H i hi

private theorem indexWrite {w : ℕ} {m : Memory} (j : ℕ) (safe : registers w m) :
    let n := Function.update m productIndex (↑j:ℤ)
    registers w n ∧ ∀ b i, limb w n b i=limb w m b i := by
  refine ⟨⟨by simpa [productIndex,span] using safe.1,?_⟩,?_⟩
  · intro k lo hi
    simpa (disch := omega) [productIndex,Function.update_apply] using safe.2 k lo hi
  · intro b i
    have := bank_large w b
    apply Function.update_of_ne
    change addressOf w b+i≠11
    omega

private theorem productColumn (w j : ℕ) (orig m : Memory) (hj : j<w) (H : ProductInv w orig j m)
    (multiplierBits : binary w orig base) :
    ∃ out, Path attemptProgram ⟨138,m⟩ ⟨169,out⟩ (10+23*w) ∧ ProductInv w orig (j+1) out := by
  let a := addressOf w base
  let n := updateGet m outerBit a j
  have mr := H.regs.2 base (by decide) (by decide)
  have load : Path attemptProgram ⟨138,m⟩ ⟨140,n⟩ 2 :=
    get_pair (by rfl) (by rfl) mr H.index (bank_large ..)
  have unchanged (k : ℕ) (p : k≠ptr) (o : k≠outerBit) : n k=m k := by
    simp [n,updateGet,Function.update_apply,p,o]
  obtain ⟨rn,eqIndex,eqWords⟩ := unchangedSmall unchanged H.regs
  have wordEq (b : ℕ) : val w n b=val w m b := valCongr (fun i _ => eqWords b i)
  have hn : ProductInv w orig j n :=
    ⟨rn,eqIndex.trans H.index,fun k hk => (eqWords base k).trans (H.multiplier k hk),
      sameBits (fun i _ => eqWords term i) H.termBits,
      sameBits (fun i _ => eqWords accumulator i) H.accBits,
      by rw [wordEq]; exact H.termEq,by rw [wordEq]; exact H.accEq⟩
  have digit : n outerBit=limb w orig base j := by simpa [n,updateGet,a] using H.multiplier j hj
  have dispatch : step attemptProgram ⟨140,n⟩ =
      some ⟨if n outerBit=0 then 158 else 141,n⟩ := by
    unfold step
    rw [show attemptProgram.getD 140 .halt = .branch .eq (reg outerBit) (imm 0) 158 from rfl]
    simp [IntRAM.read,comparison]
  let post := fun v : Memory => registers w v ∧ v productIndex=(j:ℤ) ∧
    (∀ k<w, limb w v base k=limb w orig base k) ∧ binary w v term ∧ binary w v accumulator ∧
    val w v term ≡ val w orig power*2^j [ZMOD 2^w] ∧
    val w v accumulator ≡ val w orig power * wordValue orig (addressOf w base) (j+1) [ZMOD 2^w]
  have addOrSkip : ∃ v, Path attemptProgram ⟨140,n⟩ ⟨158,v⟩ (4+15*w) ∧ post v := by
    rcases multiplierBits j hj with z|z
    · have tag : n outerBit=0 := digit.trans z
      have jump : Path attemptProgram ⟨140,n⟩ ⟨158,n⟩ 1 := path1 (by simpa [tag] using dispatch)
      refine ⟨n,bound_mono jump (by omega),hn.regs,hn.index,hn.multiplier,hn.termBits,hn.accBits,hn.termEq,?_⟩
      simpa [wordValue,z] using hn.accEq
    · have tag : n outerBit=1 := digit.trans z
      have enter : Path attemptProgram ⟨140,n⟩ ⟨141,n⟩ 1 := path1 (by simpa [tag] using dispatch)
      obtain ⟨v,run,sv,frame,bin,eq⟩ := add_full _ _ hn.regs hn.accBits hn.termBits attempt_combine_locations.1
      refine ⟨v,bound_mono (path_trans enter run) (by omega),sv,(outside_index frame).trans hn.index,
        fun k hk => (outside_limb frame (by decide) (by decide) (by decide : base≠accumulator) hk).trans
          (hn.multiplier k hk),outside_bits frame (by decide) (by decide) (by decide : term≠accumulator)
          hn.termBits,bin,?_,?_⟩
      · rw [outside_val frame (by decide) (by decide) (by decide : term≠accumulator)]
        exact hn.termEq
      · have hsum := eq.trans (hn.accEq.add hn.termEq)
        rw [wordValue,z,mul_one,mul_add]
        exact hsum
  obtain ⟨v,addRun,sv,iv,bv,tv,av,et,ea⟩ := addOrSkip
  obtain ⟨q,shift,sq,frame,bin,twice⟩ := shift_full w v sv tv attempt_shift_locations.1
  have incReg := (outside_index frame).trans iv
  have inc := incr_step (P:=attemptProgram) (pc:=168) (by rfl) incReg
  let out := Function.update q productIndex (↑(j+1):ℤ)
  obtain ⟨sr,unchangedWords⟩ := indexWrite (j+1) sq
  have vals (b : ℕ) : val w out b=val w q b := valCongr (fun i _ => unchangedWords b i)
  refine ⟨out,bound_mono (path_trans (path_trans (path_trans load addRun) shift) inc) (by omega),
    sr,by simp [out],?_,sameBits (fun i _ => unchangedWords term i) bin,?_,?_,?_⟩
  · intro k hk
    exact (unchangedWords base k).trans ((outside_limb frame (by decide) (by decide)
      (by decide : base≠term) hk).trans (bv k hk))
  · exact sameBits (fun i _ => unchangedWords accumulator i) (outside_bits frame (by decide)
      (by decide) (by decide : accumulator≠term) av)
  · rw [vals]
    convert twice.trans ((Int.ModEq.refl (n:=2^w) (2:ℤ)).mul et) using 1 <;> ring
  · rw [vals,outside_val frame (by decide) (by decide) (by decide : accumulator≠term)]
    exact ea

private theorem zero_of_digits {w d : ℕ} {m : Memory} (h : ∀ i<w, m (d+i)=0) : wordValue m d w=0 := by
  induction w with
  | zero => rfl
  | succ w ih => simp [wordValue,h w (by omega),ih (fun i hi => h i (by omega))]

private theorem wordsBound (addr s : ℕ) (m : Memory) (b : bits m addr s) :
    0≤wordValue m addr s ∧ wordValue m addr s < 2^s := by
  induction s with
  | zero => simp [wordValue]
  | succ s ih =>
    have earlier := ih (fun i hi => b i (by omega))
    rcases b s (by omega) with z|z <;> simp [wordValue,z,pow_succ] <;> omega

/-- Entry-to-exit correctness of the full 56-instruction multiplication block of
the actual deterministic attempt. The result is the product modulo the allocated
binary width, and the instruction bound holds on this very same execution. -/
theorem attempt_multiply_value (w : ℕ) (m : Memory) (safe : registers w m)
    (A : bits m (addressOf w power) w) (B : bits m (addressOf w base) w) :
    ∃ t out, t≤8+31*w+23*w^2 ∧ run attemptProgram ⟨122,m⟩ t=some ⟨178,out⟩ ∧
      bits out (addressOf w product) w ∧
      wordValue out (addressOf w product) w =
        (wordValue m (addressOf w power) w * wordValue m (addressOf w base) w) % (2^w) := by
  obtain ⟨cl,cr,cs,cf,hc⟩ := loadWord_run false attemptProgram 122 w accumulator accumulator m
    (by decide) (by decide) safe moveLocations.1
  obtain ⟨cp,pr,ps,pf,hp⟩ := loadWord_run true attemptProgram 128 w power term cl
    (by decide) (by decide) cs moveLocations.2.1
  let n := Function.update cp productIndex (0:ℤ)
  obtain ⟨sn,targetEq⟩ := indexWrite 0 ps
  have cZero (i : ℕ) (hi : i<w) : limb w n accumulator i=0 := by
    exact (targetEq accumulator i).trans ((outside_limb pf (by decide) (by decide)
      (by decide : accumulator≠term) hi).trans (hc i hi))
  have tCopy (i : ℕ) (hi : i<w) : limb w n term i=limb w m power i := by
    exact (targetEq term i).trans ((hp i hi).trans (outside_limb cf (by decide) (by decide)
      (by decide : power≠accumulator) hi))
  have init : ProductInv w m 0 n := by
    refine ⟨sn,by simp [n],?_,sameBits tCopy A,?_,?_,?_⟩
    · intro k hk
      exact (targetEq base k).trans ((outside_limb pf (by decide) (by decide) (by decide : base≠term)
        hk).trans (outside_limb cf (by decide) (by decide) (by decide : base≠accumulator) hk))
    · intro i hi
      exact Or.inl (cZero i hi)
    · have eq : val w n term=val w m power := valCongr tCopy
      rw [pow_zero,mul_one,eq]
    · rw [show val w n accumulator=0 from zero_of_digits cZero]
      simp [wordValue]
  obtain ⟨q,body,finish⟩ := ascending (i:=productIndex) (lim:=span) (pc:=136)
    (ProductInv w m) (10+23*w) (by rfl) (by rfl) (by rfl) init
    (fun _ _ inv => ⟨inv.index,inv.regs.1⟩) (fun j hj v hv => productColumn w j m v hj hv B)
  obtain ⟨out,store,_,_,digits⟩ := loadWord_run true attemptProgram 170 w accumulator product q
    (by decide) (by decide) finish.regs moveLocations.2.2
  have outBits := sameBits digits finish.accBits
  have outValue := valCongr digits
  have route := path_trans (path_trans (path_trans cr pr) body) store
  obtain ⟨t,ht,r⟩ := route
  refine ⟨t,out,?_,r,outBits,?_⟩
  · convert ht using 1 <;> dsimp <;> ring
  · have range' := wordsBound _ _ _ outBits
    rw [← Int.emod_eq_of_lt range'.1 range'.2,outValue]
    exact finish.accEq

/-- With the source's double-width product buffer, the numerical product fits.
Under this condition the same returning run produces the unreduced integer product. -/
theorem attempt_multiply_exact (w : ℕ) (m : Memory) (safe : registers w m)
    (A : bits m (addressOf w power) w) (B : bits m (addressOf w base) w)
    (fit : wordValue m (addressOf w power) w * wordValue m (addressOf w base) w < 2^w) :
    ∃ t out, t≤8+31*w+23*w^2 ∧ run attemptProgram ⟨122,m⟩ t=some ⟨178,out⟩ ∧
      bits out (addressOf w product) w ∧
      wordValue out (addressOf w product) w =
        wordValue m (addressOf w power) w * wordValue m (addressOf w base) w := by
  obtain ⟨t,out,ht,r,b,h⟩ := attempt_multiply_value w m safe A B
  have nn := mul_nonneg (wordsBound _ _ _ A).1 (wordsBound _ _ _ B).1
  exact ⟨t,out,ht,r,b,h.trans (Int.emod_eq_of_lt nn fit)⟩

end TwoSquaresMachine.Multiplication

namespace TwoSquaresMachine.Output
open IntRAM Assembly
private structure Layout (P : Program) (pc : ℕ) : Prop where
  f0 : P.getD (pc+0) .halt = .arithmetic .sub (reg outputPtr) (reg outputBase) (.direct 2)
  f1 : P.getD (pc+1) .halt = .arithmetic .add (reg outputBase) (imm 3) (.direct 0)
  f2 : P.getD (pc+2) .halt = .arithmetic .add (imm 3) (imm 0) (.direct 1)
  f3 : P.getD (pc+3) .halt = .branch .ge (reg 1) (reg 2) (pc+8)
  f4 : P.getD (pc+4) .halt = .arithmetic .add (ind 0) (imm 0) (.indirect 1)
  f5 : P.getD (pc+5) .halt = .arithmetic .add (reg 0) (imm 1) (.direct 0)
  f6 : P.getD (pc+6) .halt = .arithmetic .add (reg 1) (imm 1) (.direct 1)
  f7 : P.getD (pc+7) .halt = .branch .eq (imm 0) (imm 0) (pc+3)
  f8 : P.getD (pc+8) .halt = .arithmetic .sub (reg 0) (reg 2) (.direct 0)
  f9 : P.getD (pc+9) .halt = .arithmetic .add (reg 0) (imm 1) (.direct 1)
  f10 : P.getD (pc+10) .halt = .arithmetic .add (reg 0) (imm 2) (.direct 2)
  f11 : P.getD (pc+11) .halt = .arithmetic .add (ind 1) (imm 0) (.direct 1)
  f12 : P.getD (pc+12) .halt = .arithmetic .add (ind 2) (imm 0) (.direct 2)
  f13 : P.getD (pc+13) .halt = .arithmetic .add (ind 0) (imm 0) (.direct 0)
  f14 : P.getD (pc+14) .halt = .halt

private theorem run_add (P : Program) (s : State) (k n : ℕ) :
    run P s (k+n) = (run P s k).bind (fun t => run P t n) := by
  induction n with
  | zero => simp [run]
  | succ n ih => rw [Nat.add_succ, run, ih, Option.bind_assoc]; rfl

private structure Moving (m : Memory) (base n i : ℕ) (raw : ℕ → ℤ) : Prop where
  p0 : m 0 = ((base+i : ℕ) : ℤ)
  p1 : m 1 = (i : ℤ)
  p2 : m 2 = (n : ℤ)
  source : ∀ j < n, m (base+j) = raw j
  dest : ∀ j, 3 ≤ j → j < i → m j = raw j

private theorem move_body (P : Program) (pc base n i : ℕ) (raw : ℕ → ℤ) (m : Memory)
    (h : Layout P pc) (mn : 3 ≤ i) (lt : i < n) (bd : n ≤ base) (v : Moving m base n i raw) :
    ∃ m', run P ⟨pc+3,m⟩ 5 = some ⟨pc+3,m'⟩ ∧ Moving m' base n (i+1) raw := by
  obtain ⟨p0,p1,p2,src,dst⟩ := v
  let m1 := Function.update m i (raw i)
  let m2 := Function.update m1 0 (((base+i+1 : ℕ) : ℤ))
  let m3 := Function.update m2 1 (((i+1 : ℕ) : ℤ))
  have h30 : step P ⟨pc+3,m⟩ = some ⟨pc+4,m⟩ := by
    simp only [step,h.f3] <;> simp [IntRAM.read,comparison,reg,p1,p2,not_le_of_gt lt,Nat.add_assoc]
  have h40 : step P ⟨pc+4,m⟩ = some ⟨pc+5,m1⟩ := by
    simp only [step,h.f4] <;> simp [IntRAM.read,arithmetic,address,ind,imm,p0,p1,m1,src i lt,Nat.add_assoc,show 0 ≤ (base : ℤ) + i by omega, show ((base : ℤ) + i).toNat = base+i by omega]
  have h50 : step P ⟨pc+5,m1⟩ = some ⟨pc+6,m2⟩ := by
    simp only [step,h.f5] <;> simp [IntRAM.read,arithmetic,address,reg,imm,m1,m2,Function.update_of_ne (show 0 ≠ i by omega),p0,Nat.add_assoc,add_assoc]
  have h60 : step P ⟨pc+6,m2⟩ = some ⟨pc+7,m3⟩ := by
    simp only [step,h.f6] <;> simp [IntRAM.read,arithmetic,address,reg,imm,m1,m2,m3,Function.update_of_ne (show 1 ≠ i by omega),p1,Nat.add_assoc]
  have h70 : step P ⟨pc+7,m3⟩ = some ⟨pc+3,m3⟩ := by simp only [step,h.f7] <;> simp [IntRAM.read,comparison,imm]
  refine ⟨m3,by simp [run,h30,h40,h50,h60,h70],?_⟩
  constructor
  · simp [m3,m2,Nat.add_assoc]
  · simp [m3]
  · simp [m3,m2,m1,Function.update_of_ne (show 2≠i by omega),p2]
  · intro j hj
    simp [m3,m2,m1,Function.update_of_ne (show base+j≠1 by omega),
      Function.update_of_ne (show base+j≠0 by omega),Function.update_of_ne (show base+j≠i by omega),src j hj]
  · intro j hj hj'
    by_cases eq : j=i
    · simp [m3,m2,m1,eq,Function.update_of_ne (show i≠1 by omega),Function.update_of_ne (show i≠0 by omega)]
    · simp [m3,m2,m1,Function.update_of_ne (show j≠1 by omega),
        Function.update_of_ne (show j≠0 by omega),Function.update_of_ne eq,dst j hj (by omega)]

private theorem move_many (P : Program) (pc base n : ℕ) (raw : ℕ → ℤ)
    (h : Layout P pc) (bd : n ≤ base) (k i : ℕ) (m : Memory) (mi : 3 ≤ i) (last : i + k = n)
    (v : Moving m base n i raw) :
    ∃ m', run P ⟨pc+3,m⟩ (5*k) = some ⟨pc+3,m'⟩ ∧ Moving m' base n n raw := by
  induction k generalizing i m with
  | zero => exact ⟨m,rfl,by simpa using (show i = n by omega) ▸ v⟩
  | succ k ih =>
    obtain ⟨a,first,ready⟩ := move_body P pc base n i raw m h mi (by omega) bd v
    obtain ⟨b,rest,done⟩ := ih (i+1) a (by omega) (by omega) ready
    exact ⟨b, by rw [show 5*(k+1)=5+5*k by omega,run_add,first];exact rest,done⟩

private theorem move_finish (P : Program) (pc base n : ℕ) (raw : ℕ → ℤ) (m : Memory)
    (h : Layout P pc) (low : 3 ≤ n) (bd : n ≤ base) (v : Moving m base n n raw) :
    ∃ m', run P ⟨pc+3,m⟩ 7 = some ⟨pc+14,m'⟩ ∧ ∀ j<n, m' j=raw j := by
  obtain ⟨p0,p1,p2,src,dst⟩ := v
  let a := Function.update m 0 (base : ℤ)
  let b := Function.update a 1 ((base+1 : ℕ) : ℤ)
  let c := Function.update b 2 ((base+2 : ℕ) : ℤ)
  let d := Function.update c 1 (raw 1)
  let e := Function.update d 2 (raw 2)
  let f := Function.update e 0 (raw 0)
  have h3 : step P ⟨pc+3,m⟩ = some ⟨pc+8,m⟩ := by simp only [step,h.f3] <;> simp [IntRAM.read,comparison,reg,p1,p2]
  have h8 : step P ⟨pc+8,m⟩ = some ⟨pc+9,a⟩ := by
    simp only [step,h.f8] <;> simp [IntRAM.read,arithmetic,address,reg,p0,p2,a,Nat.add_assoc]
  have h9 : step P ⟨pc+9,a⟩ = some ⟨pc+10,b⟩ := by
    simp only [step,h.f9] <;> simp [IntRAM.read,arithmetic,address,reg,imm,a,b,Nat.add_assoc]
  have h10 : step P ⟨pc+10,b⟩ = some ⟨pc+11,c⟩ := by
    simp only [step,h.f10] <;> simp [IntRAM.read,arithmetic,address,reg,imm,a,b,c,Nat.add_assoc]
  have h11 : step P ⟨pc+11,c⟩ = some ⟨pc+12,d⟩ := by
    simp only [step,h.f11] <;> simp [IntRAM.read,arithmetic,address,ind,imm,c,b,a,d,Nat.add_assoc,
      Function.update_of_ne (show base+1≠0 by omega), Function.update_of_ne (show base+1≠1 by omega),
      Function.update_of_ne (show base+1≠2 by omega),src 1 (by omega), show 0 ≤ (base : ℤ)+1 by omega, show ((base : ℤ)+1).toNat = base+1 by omega]
  have h12 : step P ⟨pc+12,d⟩ = some ⟨pc+13,e⟩ := by
    simp only [step,h.f12] <;> simp [IntRAM.read,arithmetic,address,ind,imm,c,b,a,d,e,Nat.add_assoc,
      Function.update_of_ne (show base+2≠0 by omega), Function.update_of_ne (show base+2≠1 by omega),
      Function.update_of_ne (show base+2≠2 by omega),src 2 (by omega), show 0 ≤ (base : ℤ)+2 by omega, show ((base : ℤ)+2).toNat = base+2 by omega]
  have h13 : step P ⟨pc+13,e⟩ = some ⟨pc+14,f⟩ := by
    have hb : m base=raw 0 := by simpa using src 0 (by omega)
    simp only [step,h.f13] <;> simp [IntRAM.read,arithmetic,address,ind,imm,c,b,a,d,e,f,Nat.add_assoc,
      Function.update_of_ne (show base≠0 by omega), Function.update_of_ne (show base≠1 by omega),
      Function.update_of_ne (show base≠2 by omega),hb]
  refine ⟨f,by simp [run,h3,h8,h9,h10,h11,h12,h13],?_⟩
  intro j hj
  by_cases h0 : j=0
  · simp [f,h0]
  by_cases h1 : j=1
  · simp [f,e,d,h1]
  by_cases h2 : j=2
  · simp [f,e,h2]
  simp [f,e,d,c,b,a,Function.update_of_ne h0,Function.update_of_ne h1,
    Function.update_of_ne h2,dst j (by omega) hj]

private theorem relocate (P : Program) (pc base : ℕ) (xs : List ℤ) (m : Memory)
    (h : Layout P pc)
    (h0 : m outputBase=(base : ℤ)) (hp : m outputPtr=((base+(serialize xs).length : ℕ) : ℤ))
    (low : 3 ≤ (serialize xs).length) (bd : (serialize xs).length≤base)
    (encoded : ∀ j < (serialize xs).length, m (base+j)=(serialize xs).getD j 0) :
    ∃ final : State, run P ⟨pc,m⟩ (5*((serialize xs).length-3)+10)=some final ∧
      final.pc = pc+14 ∧ P.getD final.pc .halt=.halt ∧ outputMatches final.memory xs := by
  let n := (serialize xs).length
  let raw := fun j => (serialize xs).getD j 0
  let a := Function.update m 2 (n : ℤ)
  let b := Function.update a 0 (((base+3 : ℕ) : ℤ))
  let c := Function.update b 1 3
  have f0 : P.getD pc .halt = .arithmetic .sub (reg outputPtr) (reg outputBase) (.direct 2) := by simpa only [Nat.add_zero] using h.f0
  have hs0 : step P ⟨pc,m⟩ = some ⟨pc+1,a⟩ := by
    simp only [step,f0] <;> simp [IntRAM.read,arithmetic,address,reg,hp,h0,a,n]
  have hs1 : step P ⟨pc+1,a⟩ = some ⟨pc+2,b⟩ := by
    simp only [step,h.f1] <;> simp [IntRAM.read,arithmetic,address,reg,imm,outputBase,h0,a,b,Nat.add_assoc]
  have hs2 : step P ⟨pc+2,b⟩ = some ⟨pc+3,c⟩ := by
    simp only [step,h.f2] <;> simp [IntRAM.read,arithmetic,address,reg,imm,c,Nat.add_assoc]
  have ready : Moving c base n 3 raw := by
    refine ⟨by simp [c,b],by simp [c],by simp [c,b,a],?_,by omega⟩
    intro j hj
    simp [c,b,a,Function.update_of_ne (show base+j≠1 by omega),
      Function.update_of_ne (show base+j≠0 by omega),Function.update_of_ne (show base+j≠2 by omega),
      encoded j hj,raw]
  obtain ⟨d,mid,hd⟩ := move_many P pc base n raw h bd (n-3) 3 c (by decide) (by omega) ready
  obtain ⟨e,post,match'⟩ := move_finish P pc base n raw d h low bd hd
  have pre : run P ⟨pc,m⟩ 3=some ⟨pc+3,c⟩ := by simp [run,hs0,hs1,hs2]
  refine ⟨⟨pc+14,e⟩,?_,rfl,h.f14,match'⟩
  change run P ⟨pc,m⟩ (5*(n-3)+10) = _
  rw [show 5*(n-3)+10=3+(5*(n-3)+7) by omega,run_add,pre,Option.bind_some,
    run_add,mid,Option.bind_some]
  exact post

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem det_layout : Layout attemptProgram 834 := by constructor <;> rfl

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem rand_layout : Layout (RandomIntRAM.deterministicCode randomizedProgram) 843 := by
  constructor <;> rfl

/-- After either success encoder has serialized the output in its scratch array, its
actual trailing RAM instructions move that array back to the standard output addresses.
The first three cells are kept until last because cells 0, 1 and 2 serve as pointers. -/
theorem success_relocation (random : Bool) (base : ℕ) (xs : List ℤ) (m : Memory)
    (hb : m outputBase=(base : ℤ)) (hp : m outputPtr=((base+(serialize xs).length : ℕ) : ℤ))
    (low : 3 ≤ (serialize xs).length) (bd : (serialize xs).length≤base)
    (encoded : ∀ j < (serialize xs).length, m (base+j)=(serialize xs).getD j 0) :
    let code := if random then RandomIntRAM.deterministicCode randomizedProgram else attemptProgram
    let entry := if random then 843 else 834
    ∃ final : State, run code ⟨entry,m⟩ (5*((serialize xs).length-3)+10)=some final ∧
      final.pc = entry+14 ∧ code.getD final.pc .halt=.halt ∧ outputMatches final.memory xs := by
  cases random with
  | false => exact relocate _ _ _ _ _ det_layout hb hp low bd encoded
  | true => exact relocate _ _ _ _ _ rand_layout hb hp low bd encoded

set_option maxRecDepth 50000 in
private theorem rejectFetch :
    attemptProgram.getD 507 .halt=.branch .ne (reg accepted) (imm 0) 513 ∧
    attemptProgram.getD 508 .halt=.arithmetic .add (imm 1) (imm 0) (.direct 0) ∧
    attemptProgram.getD 509 .halt=.arithmetic .add (imm 0) (imm 0) (.direct 1) ∧
    attemptProgram.getD 510 .halt=.arithmetic .add (imm 1) (imm 0) (.direct 2) ∧
    attemptProgram.getD 511 .halt=.arithmetic .add (imm 0) (imm 0) (.direct 3) ∧
    attemptProgram.getD 512 .halt=.halt := by exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

set_option maxRecDepth 50000 in
/-- On a rejected witness the deterministic program writes the standard serialized
singleton [0] in four writes following the failed branch and immediately reaches HALT. -/
theorem reject_verified (m : Memory) (no : m accepted=0) :
    ∃ final : State, run attemptProgram ⟨507,m⟩ 5=some final ∧
      attemptProgram.getD final.pc .halt=.halt ∧ outputMatches final.memory [0] := by
  obtain ⟨branch,f0,f1,f2,f3,halt⟩ := rejectFetch
  let a := Function.update m 0 1
  let b := Function.update a 1 0
  let c := Function.update b 2 1
  let d := Function.update c 3 0
  have hbranch : step attemptProgram ⟨507,m⟩=some ⟨508,m⟩ := by
    simp only [step,branch] <;> simp [IntRAM.read,comparison,imm,no]
  have h0 : step attemptProgram ⟨508,m⟩=some ⟨509,a⟩ := by
    simp only [step,f0] <;> simp [IntRAM.read,arithmetic,address,imm,a]
  have h1 : step attemptProgram ⟨509,a⟩=some ⟨510,b⟩ := by
    simp only [step,f1] <;> simp [IntRAM.read,arithmetic,address,imm,b]
  have h2 : step attemptProgram ⟨510,b⟩=some ⟨511,c⟩ := by
    simp only [step,f2] <;> simp [IntRAM.read,arithmetic,address,imm,c]
  have h3 : step attemptProgram ⟨511,c⟩=some ⟨512,d⟩ := by
    simp only [step,f3] <;> simp [IntRAM.read,arithmetic,address,imm,d]
  refine ⟨⟨512,d⟩,by simp only [run,Option.bind_some,hbranch,h0,h1,h2,h3],halt,?_⟩
  intro i hi
  have v : serialize ([0] : List ℤ)=[1,0,1,0] := by decide
  rw [v] at hi ⊢
  have hi' : i<4 := hi
  interval_cases i <;> simp [d,c,b,a,List.getD]

set_option maxRecDepth 50000 in
/-- On the random machine the entire relocation segment is deterministic under
every distribution of fair bits and advances the physical clock by its exact length. -/
theorem random_success_relocation (time base : ℕ) (xs : List ℤ) (m : Memory)
    (hb : m outputBase=(base : ℤ)) (hp : m outputPtr=((base+(serialize xs).length : ℕ) : ℤ))
    (low : 3 ≤ (serialize xs).length) (bd : (serialize xs).length≤base)
    (encoded : ∀ j < (serialize xs).length, m (base+j)=(serialize xs).getD j 0) :
    let k := 5*((serialize xs).length-3)+10
    ∃ final : State, RandomIntRAM.runSegment randomizedProgram ⟨⟨843,m⟩,.running,time⟩ k =
      PMF.pure ⟨final,.running,time+k⟩ ∧ outputMatches final.memory xs ∧
      randomizedProgram.getD final.pc (.deterministic .halt) = .deterministic .halt := by
  obtain ⟨z,action,pc,halt,spec⟩ := success_relocation true base xs m hb hp low bd encoded
  have match_halt : randomizedProgram.getD z.pc (.deterministic .halt) = .deterministic .halt := by
    change z.pc = 857 at pc
    rw [pc]
    rfl
  exact ⟨z,Timing.runSegment_of_projection _ _ _ _ _ action,spec,match_halt⟩

end TwoSquaresMachine.Output

namespace TwoSquaresMachine.BlockTime
open ANTLocal.IntRAM Assembly
open ANTLocal.RandomIntRAM (deterministicCode)

private theorem outer_code (i lim first : ℕ) (b : Block) (pc : ℕ) :
    code (up i (reg lim) b (first : ℤ)) pc =
      .arithmetic .add (imm first) (imm 0) (.direct i) ::
      .branch .ge (reg i) (reg lim) (pc+(b.length+4)) ::
      (code b (pc+2) ++ [.arithmetic .add (reg i) (imm 1) (.direct i),
        .branch .eq (imm 0) (imm 0) (pc+1)]) := by
  simp [code,up,blocks,seq,empty,loopUntil,put,bump,ar,op,deterministicCode,jump,List.map_append,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem outer_run {i lim first : ℕ} {b : Block} (P : Program) (pc s n budget : ℕ)
    (m : Memory) (mi : scalar i) (ne : lim ≠ i) (safe : Layout s m) (hlim : m lim = ((first+n : ℕ):ℤ))
    (hlen : ∀ k, (code b k).length = b.length)
    (loc : At P pc (code (up i (reg lim) b (first : ℤ)) pc))
    (body : ∀ j < n, ∀ v, Layout s v → v i = ((first+j : ℕ):ℤ) →
      At P (pc+2) (code b (pc+2)) →
      ∃ t u, t ≤ budget ∧ run P ⟨pc+2,v⟩ t = some ⟨pc+2+b.length,u⟩ ∧
      Layout s u ∧ u i = v i ∧ u lim = v lim) :
    ∃ t out, t ≤ 2+n*(budget+3) ∧
      run P ⟨pc,m⟩ t = some ⟨pc+(b.length+4),out⟩ ∧ Layout s out := by
  rw [outer_code] at loc
  let a := Function.update m i (first : ℤ)
  have init : run P ⟨pc,m⟩ 1 = some ⟨pc+1,a⟩ := by
    change step P _ = _
    unfold step
    rw [at_head loc]
    simp [IntRAM.read,arithmetic,address,a]
  have post := at_tail (at_tail loc)
  have bl := at_left post
  have ll := at_right post
  rw [hlen] at ll
  have inc := at_head ll
  have back := at_head (at_tail ll)
  have guard (v : Memory) (j : ℕ) (k : v i = ((first+j : ℕ):ℤ)) (l : v lim = ((first+n : ℕ):ℤ))
      (le : j ≤ n) :
      step P ⟨pc+1,v⟩ = some ⟨if j=n then pc+(b.length+4) else pc+2,v⟩ := by
    unfold step
    rw [at_head (at_tail loc)]
    simp only [IntRAM.read,Option.bind_some,comparison,k,l]
    split_ifs <;> simp_all <;> omega
  have stages (j : ℕ) (le : j ≤ n) :
      ∃ t v, t ≤ 1+j*(budget+3) ∧ run P ⟨pc,m⟩ t = some ⟨pc+1,v⟩ ∧
      Layout s v ∧ v i = ((first+j : ℕ):ℤ) ∧ v lim = ((first+n : ℕ):ℤ) := by
    induction j with
    | zero =>
      refine ⟨1,a,by simp,init,layout_scalar safe mi,by simp [a],?_⟩
      simpa [a,Function.update_of_ne ne] using hlim
    | succ j ih =>
      have lt : j<n := by omega
      obtain ⟨t,v,ht,runv,sv,vi,vl⟩ := ih lt.le
      have pass : run P ⟨pc+1,v⟩ 1 = some ⟨pc+2,v⟩ := by
        change step P _ = _
        simpa only [if_neg lt.ne] using guard v j vi vl lt.le
      obtain ⟨d,u,hd,runu,su,ui,ul⟩ := body j lt v sv vi bl
      let z := Function.update u i ((first+(j+1) : ℕ):ℤ)
      have bumpRun : run P ⟨pc+2+b.length,u⟩ 1 = some ⟨pc+2+b.length+1,z⟩ := by
        change step P _ = _
        unfold step
        rw [inc]
        simp [IntRAM.read,arithmetic,address,z,ui,vi,add_assoc]
      have backRun : run P ⟨pc+2+b.length+1,z⟩ 1 = some ⟨pc+1,z⟩ := jump_step back
      refine ⟨t+1+d+1+1,z,?_,run_add (run_add (run_add (run_add runv pass) runu) bumpRun) backRun,
        layout_scalar su mi,by simp [z],?_⟩
      · rw [Nat.succ_mul]; omega
      · simpa [z,Function.update_of_ne ne] using ul.trans vl
  obtain ⟨t,u,ht,e,su,ui,ul⟩ := stages n le_rfl
  have stop : run P ⟨pc+1,u⟩ 1 = some ⟨pc+(b.length+4),u⟩ := by
    change step P _ = _
    simpa using guard u n ui ul le_rfl
  exact ⟨t+1,u,by omega,run_add e stop,su⟩

end TwoSquaresMachine.BlockTime

namespace TwoSquaresMachine.BlockTime
open ANTLocal.IntRAM Assembly

private def seedList : List Block :=
  [copyWord modulus prevR, copyWord power currR, clearWord prevT, copyWord unitWord currT,
   put searching (imm 1)]

private def rowBody := skipOn .eq (reg searching) (imm 0) (blocks [
  multiply currR currR product, compareWords product modulus,
  skipOn .gt (reg ord) (imm 0) (put searching (imm 0)),
  skipOn .eq (reg searching) (imm 0) (blocks [divide prevR currR, copyWord currR prevR,
    copyWord residue currR, multiply quotient currT product, combine false prevT product nextT,
    copyWord currT prevT, copyWord nextT currT])])

private def seedBound : Bound (blocks seedList) :=
  consB (copyB _ _ (by unfold legalBank; decide) (by unfold legalBank; decide)) <|
  consB (copyB _ _ (by unfold legalBank; decide) (by unfold legalBank; decide)) <|
  consB (clearB _ (by unfold legalBank; decide)) <|
  consB (copyB _ _ (by unfold legalBank; decide) (by unfold legalBank; decide)) <|
  consB (arB .add _ _ _ (by decide) (by unfold scalar index; decide) trivial trivial) nilB

private def rowBound : Bound rowBody :=
  branchB .eq _ _ (
    consB (multiplyB _ _ _ (by unfold legalBank; decide) (by unfold legalBank; decide) (by unfold legalBank; decide)) <|
    consB (compareB _ _ (by unfold legalBank; decide) (by unfold legalBank; decide)) <|
    consB (branchB .gt _ _ (arB .add _ _ _ (by decide) (by unfold scalar index; decide)
      trivial trivial) trivial trivial) <|
    consB (branchB .eq _ _ (
      consB (divideB _ _ (by unfold legalBank; decide) (by unfold legalBank; decide)) <|
      consB (copyB _ _ (by unfold legalBank; decide) (by unfold legalBank; decide)) <|
      consB (copyB _ _ (by unfold legalBank; decide) (by unfold legalBank; decide)) <|
      consB (multiplyB _ _ _ (by unfold legalBank; decide) (by unfold legalBank; decide) (by unfold legalBank; decide)) <|
      consB (combineB false _ _ _ (by unfold legalBank; decide) (by unfold legalBank; decide) (by unfold legalBank; decide)) <|
      consB (copyB _ _ (by unfold legalBank; decide) (by unfold legalBank; decide)) <|
      consB (copyB _ _ (by unfold legalBank; decide) (by unfold legalBank; decide)) nilB) trivial trivial) nilB) trivial trivial

private theorem blocks_append (xs ys : List Block) (pc : ℕ) :
    code (blocks (xs++ys)) pc =
      code (blocks xs) pc ++ code (blocks ys) (pc+(blocks xs).length) := by
  induction xs generalizing pc with
  | nil => simp [blocks,code,empty,RandomIntRAM.deterministicCode]
  | cons a xs ih =>
    change code (seq a (blocks (xs++ys))) pc =
      code (seq a (blocks xs)) pc ++ code (blocks ys) (pc+(seq a (blocks xs)).length)
    rw [code_seq,code_seq,ih,List.append_assoc]
    simp only [seq, Nat.add_assoc]

/-- All padded threshold-EEA rounds, including their conditional multiplications,
divisions and coefficient updates, return within a cubic number of actual instructions. -/
theorem reconstruct_run_bound (P : Program) (pc s : ℕ) (m : Memory) (safe : Layout s m)
    (hlimit : m roundLimit = ((s+1 : ℕ) : ℤ)) (loc : Timing.Occurs P pc reconstruct) :
    ∃ t out, t ≤ 500*(s+1)^3 ∧ run P ⟨pc,m⟩ t = some ⟨pc+reconstruct.length,out⟩ ∧
      Layout s out := by
  let seed := blocks seedList
  let loop := up iteration (reg roundLimit) rowBody
  have split : code reconstruct pc = code seed pc ++ code loop (pc+seed.length) := by
    change code (blocks (seedList ++ [loop])) pc = _
    rw [blocks_append]
    simp only [blocks,List.foldr_cons,List.foldr_nil,code_seq]
    exact congrArg _ (List.append_nil _)
  have loop_size : loop.length = rowBody.length+4 := by rfl
  have ll : ∀ c, (code loop c).length = loop.length := by
    intro c
    rw [show code loop c = _ from outer_code iteration roundLimit 0 rowBody c]
    simp [rowBound.valid.1,loop_size,List.length_append]
  have sz : reconstruct.length = seed.length+loop.length := by decide
  have hloc : At P pc (code seed pc ++ code loop (pc+seed.length)) := by
    intro j hj
    rw [← split] at hj ⊢
    have eq : (code reconstruct pc).length = reconstruct.length := by
      rw [split,List.length_append,seedBound.valid.1,ll,sz]
    exact loc ⟨j,eq ▸ hj⟩
  obtain ⟨t,u,pt,pu,su,fu⟩ := seedBound.valid.2 P pc s m (at_left hloc) safe
  have lu : u roundLimit = ((s+1 : ℕ) : ℤ) :=
    (fu _ (by decide) (by decide)).trans hlimit
  have hl := at_right hloc
  rw [seedBound.valid.1] at hl
  obtain ⟨d,z,rt,rz,sz'⟩ := outer_run (i:=iteration) (lim:=roundLimit) (first:=0)
    (b:=rowBody) P (pc+seed.length) s (s+1) (rowBound.ticks s) u
    (by unfold scalar index; decide) (by decide) su (by simpa using lu) rowBound.valid.1 hl
    (by
      intro j hj v sv vi bodyLoc
      obtain ⟨e,x,bt,rx,lx,fx⟩ := rowBound.valid.2 P _ s v bodyLoc sv
      exact ⟨e,x,bt,rx,lx,fx _ (by decide) (by decide),fx _ (by decide) (by decide)⟩)
  refine ⟨t+d,z,?_,?_,sz'⟩
  · have bound : seedBound.ticks s + (2+(s+1)*(rowBound.ticks s+3)) ≤ 500*(s+1)^3 := by
      dsimp [seedBound,rowBound,clearB,copyB,multiplyB,divideB,compareB,combineB,shiftB,
        consB,nilB,arB,getB,setB,loopB,branchB]
      ring_nf
      omega
    exact (Nat.add_le_add pt rt).trans bound
  · rw [sz,←Nat.add_assoc,loop_size]
    exact run_add pu rz

end TwoSquaresMachine.BlockTime

namespace TwoSquaresMachine.BlockTime
open ANTLocal.IntRAM Assembly

private def powerStart := [copyWord generator base,copyWord unitWord power]
private def afterBit := [skipOn .eq (reg outerBit) (imm 0) (mulReduce power base power),
  mulReduce base base base]
private def powerBody := blocks (get outerBit modulus exponentIndex :: afterBit)
private def powerEnd := [mulReduce power power product,compareWords product pMinusOne,
  put accepted (imm 0),skipOn .ne (reg ord) (imm 0) (put accepted (imm 1))]

private def startB : Bound (blocks powerStart) :=
  consB (copyB _ _ (by unfold legalBank; decide) (by unfold legalBank; decide)) <|
    consB (copyB _ _ (by unfold legalBank; decide) (by unfold legalBank; decide)) nilB
private def modB (a b d : ℕ) (ha : legalBank a) (hb : legalBank b) (hd : legalBank d) :=
  mulReduceB a b d ha hb hd
private def tailB : Bound (blocks afterBit) :=
  consB (branchB .eq _ _ (modB _ _ _ (by unfold legalBank; decide)
    (by unfold legalBank; decide) (by unfold legalBank; decide)) trivial trivial) <|
  consB (modB _ _ _ (by unfold legalBank; decide) (by unfold legalBank; decide)
    (by unfold legalBank; decide)) nilB
private def endB : Bound (blocks powerEnd) :=
  consB (modB _ _ _ (by unfold legalBank; decide) (by unfold legalBank; decide)
    (by unfold legalBank; decide)) <|
  consB (compareB _ _ (by unfold legalBank; decide) (by unfold legalBank; decide)) <|
  consB (arB .add _ _ _ (by decide) (by unfold scalar index; decide) trivial trivial) <|
  consB (branchB .ne _ _ (arB .add _ _ _ (by decide) (by unfold scalar index; decide)
    trivial trivial) trivial trivial) nilB

/-- Full binary exponentiation and its final modular-square comparison take cubic
time on the concrete RAM, on every content of the arrays satisfying the layout.
The bound includes conditional multiplication for set exponent bits. -/
theorem candidate_run_bound (P : Program) (pc s w : ℕ) (m : Memory) (safe : Layout s m)
    (wlo : 2 ≤ w) (whi : w ≤ s) (hw : m width = (w : ℤ))
    (loc : Timing.Occurs P pc candidate) :
    ∃ t out, t ≤ 500*(s+1)^3 ∧ run P ⟨pc,m⟩ t = some ⟨pc+candidate.length,out⟩ ∧
      Layout s out := by
  let seed := blocks powerStart
  let loop := up exponentIndex (reg width) powerBody 2
  let fin := blocks powerEnd
  have body_len (c : ℕ) : (code powerBody c).length = powerBody.length := by
    change (code (seq (get outerBit modulus exponentIndex) (blocks afterBit)) c).length = _
    rw [code_seq,List.length_append,tailB.valid.1]
    rfl
  have lsz : loop.length = powerBody.length+4 := by rfl
  have ll (c : ℕ) : (code loop c).length = loop.length := by
    rw [show code loop c = _ from outer_code exponentIndex width 2 powerBody c]
    simp [body_len,lsz,List.length_append]
  have fields : code candidate pc = code seed pc ++
      (code loop (pc+seed.length) ++ code fin (pc+seed.length+loop.length)) := by
    change code (blocks (powerStart ++ ([loop] ++ powerEnd))) pc = _
    rw [blocks_append,blocks_append]
    simp only [blocks,List.foldr_cons,List.foldr_nil,code_seq]
    simp [code,empty,RandomIntRAM.deterministicCode,seq,seed,fin,blocks]
  have csz : candidate.length = seed.length + loop.length + fin.length := by decide
  have atAll : At P pc (code seed pc ++
      (code loop (pc+seed.length) ++ code fin (pc+seed.length+loop.length))) := by
    intro k hk
    rw [← fields] at hk ⊢
    have eq : (code candidate pc).length = candidate.length := by
      rw [fields,List.length_append,List.length_append,startB.valid.1,ll,endB.valid.1,csz]
      exact (Nat.add_assoc _ _ _).symm
    exact loc ⟨k,eq ▸ hk⟩
  obtain ⟨t,v,ht,rv,sv,fv⟩ := startB.valid.2 P pc s m (at_left atAll) safe
  have ax := at_right atAll
  rw [startB.valid.1] at ax
  have hl : v width = ((2+(w-2) : ℕ):ℤ) := by
    rw [fv _ (by decide) (by decide),hw]; omega
  have runBody (j : ℕ) (_ : j < w-2) (z : Memory) (sz : Layout s z)
      (hz : z exponentIndex = ((2+j : ℕ):ℤ))
      (bl : At P (pc+seed.length+2) (code powerBody (pc+seed.length+2))) :
      ∃ d u, d ≤ 2+tailB.ticks s ∧
        run P ⟨pc+seed.length+2,z⟩ d = some ⟨pc+seed.length+2+powerBody.length,u⟩ ∧
        Layout s u ∧ u exponentIndex=z exponentIndex ∧ u width=z width := by
    change At _ _ (code (seq _ (blocks afterBit)) _) at bl
    rw [code_seq] at bl
    obtain ⟨t₁,z₁,h₁,r₁,s₁,f₁⟩ := get_run outerBit modulus exponentIndex
      (by unfold scalar index; decide) (by decide) (by decide) P _ s z
      (at_left bl) sz (by rw [hz]; positivity)
    have tail := at_right bl
    have elen : (code (get outerBit modulus exponentIndex) (pc+seed.length+2)).length =
        (get outerBit modulus exponentIndex).length := rfl
    rw [elen] at tail
    obtain ⟨t₂,z₂,h₂,r₂,s₂,f₂⟩ := tailB.valid.2 P _ s z₁ tail s₁
    refine ⟨t₁+t₂,z₂,Nat.add_le_add h₁ h₂,?_,s₂,?_,?_⟩
    · simpa only [powerBody,blocks,List.foldr_cons,seq,Nat.add_assoc] using run_add r₁ r₂
    · exact (f₂ _ (by decide) (by decide)).trans (f₁ _ (by decide) (by decide))
    · exact (f₂ _ (by decide) (by decide)).trans (f₁ _ (by decide) (by decide))
  obtain ⟨d,z,rt,rz,sz⟩ := outer_run (i:=exponentIndex) (lim:=width) (first:=2) (b:=powerBody)
    P (pc+seed.length) s (w-2) (2+tailB.ticks s) v (by unfold scalar index; decide) (by decide)
    sv hl body_len (at_left ax) runBody
  have aft := at_right ax
  rw [ll] at aft
  obtain ⟨e,u,ft,rf,sf,_⟩ := endB.valid.2 P _ s z aft sz
  rw [←lsz] at rz
  refine ⟨t+d+e,u,?_,?_,sf⟩
  · have cnt : w-2 ≤ s := by omega
    have cost : startB.ticks s + (2+s*(2+tailB.ticks s+3)) + endB.ticks s ≤ 500*(s+1)^3 := by
      dsimp [startB,tailB,endB,modB,mulReduceB,clearB,copyB,multiplyB,divideB,compareB,
        combineB,shiftB,consB,nilB,arB,getB,setB,loopB,branchB]
      ring_nf
      omega
    exact (Nat.add_le_add (Nat.add_le_add ht (rt.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ cnt) 2))) ft).trans cost
  · rw [csz,←Nat.add_assoc,←Nat.add_assoc]
    exact run_add (run_add rv rz) rf

end TwoSquaresMachine.BlockTime

namespace TwoSquaresMachine.BlockTime
open ANTLocal.IntRAM Assembly

private theorem occurs_in_blocks (left right : List Block) (b : Block)
    (hlen : (code (blocks left) 0).length = (blocks left).length)
    (bsize : (code b (blocks left).length).length = b.length) :
    Timing.Occurs (code (blocks (left ++ b::right)) 0) (blocks left).length b := by
  intro i
  have split := blocks_append left (b::right) 0
  simp only [Nat.zero_add] at split
  change (code (blocks (left++b::right)) 0).getD ((blocks left).length+i.val) .halt =
    (code b (blocks left).length).getD i.val .halt
  rw [split]
  change (_ ++ code (seq b (blocks right)) _).getD _ _ = _
  rw [code_seq]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right (show
    (code (blocks left) 0).length ≤ (blocks left).length+i.val by rw [hlen]; omega),hlen,
    Nat.add_sub_cancel_left,List.getElem?_append_left (show i.val < (code b (blocks left).length).length
      by rw [bsize]; exact i.isLt)]

def failBlock := skipOn .ne (reg accepted) (imm 0) (seq rejectOutput (op .halt))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- Cubic instruction bounds for both entire subroutines at their actual addresses
in the same deterministic trial. Each bound quantifies over all memory contents
with the stated widths and base-register layout. -/
theorem attempt_phase_clocks (s w : ℕ) (m : Memory) (safe : Layout s m)
    (wlo : 2 ≤ w) (whi : w ≤ s) (hw : m width = (w : ℤ))
    (hl : m roundLimit = ((s+1 : ℕ) : ℤ)) :
    (∃ t u, t ≤ 500*(s+1)^3 ∧
      run attemptProgram ⟨(setup false).length,m⟩ t =
        some ⟨(setup false).length+candidate.length,u⟩ ∧ Layout s u) ∧
    (let pc := (blocks [setup false,candidate,failBlock]).length
     ∃ t u, t ≤ 500*(s+1)^3 ∧ run attemptProgram ⟨pc,m⟩ t =
       some ⟨pc+reconstruct.length,u⟩ ∧ Layout s u) := by
  have first := occurs_in_blocks [setup false]
    [failBlock,reconstruct,encodeSuccess false,op .halt] candidate (by decide) (by decide)
  have second := occurs_in_blocks [setup false,candidate,failBlock]
    [encodeSuccess false,op .halt] reconstruct (by decide) (by decide)
  exact ⟨candidate_run_bound _ _ _ _ _ safe wlo whi hw first,
    reconstruct_run_bound _ _ _ _ safe hl second⟩

end TwoSquaresMachine.BlockTime


namespace TwoSquaresMachine.Division

open ANTLocal.IntRAM Assembly Timing Multiplication

/-- Full left shift with an explicit incoming digit with its frame, retained digits and discarded top bit. -/
private theorem shift_fill_run (P : Program) (pc bank d w : ℕ) (m : Memory) (fill : Operand) (bit : ℤ)
    (incoming : IntRAM.read m fill=some bit)
    (loc : Occurs P pc (shiftOne bank fill)) (hb : 32≤bank) (small : bank<d)
    (large : 64≤d) (rb : m bank=(d:ℤ)) (rw : m span=(w:ℤ)) :
    ∃ out, Path P ⟨pc,m⟩ ⟨pc+10,out⟩ (3+8*w) ∧ moveFrame m out d w ∧
      ∀ k<w, out (d+k) = if k=0 then bit else m (d+(k-1)) := by
  let first := Function.update m carry bit
  let low := fun j : ℕ => if j=0 then bit else m (d+(j-1))
  let I := fun (j : ℕ) (u : Memory) => moveFrame m u d j ∧ u lane=(j:ℤ) ∧
    u carry=low j ∧ ∀ k<j, u (d+k)=low k
  have init1 : Path P ⟨pc,m⟩ ⟨pc+1,first⟩ 1 := by
    apply path1; unfold step
    rw [show P.getD pc .halt = .arithmetic .add fill (imm 0) (.direct carry)
      from loc ⟨0,of_decide_eq_true rfl⟩]
    simp only [incoming]
    simp [IntRAM.read,arithmetic,address,first]
  have init : I 0 (Function.update first lane 0) := by
    refine ⟨?_,by simp,by simp [first,low,lane,carry],by omega⟩
    intro k p xx ll cc _
    simp [first,Function.update_apply,ll,cc]
  have controls (j v) (h : I j v) : v lane=(j:ℤ) ∧ v span=(w:ℤ) :=
    ⟨h.2.1,(h.1 span (by decide) (by decide) (by decide) (by decide)
      (.inl (by change 5<d; omega))).trans rw⟩
  have body (j : ℕ) (hj : j<w) (u : Memory) (hu : I j u) :
      ∃ v, Path P ⟨pc+3,u⟩ ⟨pc+9,v⟩ 6 ∧ I (j+1) v := by
    have bankMem : u bank=(d:ℤ) := (hu.1 bank (by change bank≠19; omega)
      (by change bank≠15; omega) (by change bank≠13; omega) (by change bank≠18; omega)
      (.inl small)).trans rb
    have old : u (d+j)=m (d+j) := hu.1 _ (by change _≠19; omega) (by change _≠15; omega)
      (by change _≠13; omega) (by change _≠18; omega) (.inr le_rfl)
    let a := updateGet u xDigit d j
    let b := updateSet a d j (u carry)
    let c := Function.update b carry (u (d+j))
    let e := Function.update c lane (↑(j+1):ℤ)
    have q1 := get_pair (P:=P) (pc:=pc+3) (dst:=xDigit)
      (show P.getD (pc+3) .halt = _ from loc ⟨3,of_decide_eq_true rfl⟩)
      (show P.getD (pc+4) .halt = _ from loc ⟨4,of_decide_eq_true rfl⟩) bankMem hu.2.1 large
    have ba : a bank=(d:ℤ) := by
      simpa (disch := omega) [a,updateGet,xDigit,ptr,Function.update_apply] using bankMem
    have la : a lane=(j:ℤ) := by simpa [a,updateGet,xDigit,ptr,lane] using hu.2.1
    have va : IntRAM.read (Function.update a ptr (↑(d+j):ℤ)) (reg carry)=some (u carry) := by
      simp [IntRAM.read,a,updateGet,ptr,xDigit,carry]
    have q2 := set_pair (P:=P) (pc:=pc+5)
      (show P.getD (pc+5) .halt = _ from loc ⟨5,of_decide_eq_true rfl⟩)
      (show P.getD (pc+6) .halt = _ from loc ⟨6,of_decide_eq_true rfl⟩) ba la large va
    have q3 : Path P ⟨pc+7,b⟩ ⟨pc+8,c⟩ 1 := by
      apply path1; unfold step
      rw [show P.getD (pc+7) .halt = .arithmetic .add (reg xDigit) (imm 0) (.direct carry)
        from loc ⟨7,of_decide_eq_true rfl⟩]
      simp (disch := omega) [IntRAM.read,arithmetic,address,c,b,a,updateSet,updateGet,ptr,xDigit]
    have lc : c lane=(j:ℤ) := by
      simpa (disch := omega) [c,b,updateSet,ptr,lane,carry] using la
    have q4 := incr_step (P:=P) (pc:=pc+8)
      (show P.getD (pc+8) .halt = _ from loc ⟨8,of_decide_eq_true rfl⟩) lc
    have frame {k : ℕ} (p : k≠ptr) (xx : k≠xDigit) (ll : k≠lane) (cc : k≠carry)
        (ne : k≠d+j) : e k=u k := by
      simp [e,c,b,a,updateGet,updateSet,Function.update_apply,p,xx,ll,cc,ne]
    refine ⟨e,path_trans (path_trans (path_trans q1 q2) q3) q4,?_,by simp [e],?_,?_⟩
    · intro k p xx ll cc rr
      exact (frame p xx ll cc (by omega)).trans (hu.1 k p xx ll cc (by omega))
    · simp [e,c,lane,carry,low,old]
    · intro k hk
      rcases Nat.lt_or_eq_of_le (show k≤j by omega) with lt|rfl
      · exact (frame (by change _≠19; omega) (by change _≠15; omega) (by change _≠13; omega)
          (by change _≠18; omega) (by omega)).trans (hu.2.2.2 k lt)
      · simpa (disch := omega) [e,c,b,updateSet,lane,carry] using hu.2.2.1
  obtain ⟨out,r,inv⟩ := ascending I 6
    (show P.getD (pc+1) .halt = .arithmetic .add (imm 0) (imm 0) (.direct lane)
      from loc ⟨1,of_decide_eq_true rfl⟩)
    (show P.getD (pc+2) .halt = .branch .ge (reg lane) (reg span) (pc+10)
      from loc ⟨2,of_decide_eq_true rfl⟩)
    (show P.getD (pc+9) .halt = .branch .eq (imm 0) (imm 0) (pc+2)
      from loc ⟨9,of_decide_eq_true rfl⟩) init controls body
  exact ⟨out,bound_mono (path_trans init1 r) (by omega),inv.1,inv.2.2.2⟩

/-- Expansion of a shifted word including the bit removed at its high end. -/
private theorem fill_word {m n : Memory} {d w : ℕ} {bit : ℤ}
    (h : ∀ i<w, n (d+i)=if i=0 then bit else m (d+(i-1))) :
    wordValue n d w + 2^w*(if w=0 then bit else m (d+(w-1))) = 2*wordValue m d w+bit := by
  induction w with
  | zero => simp [wordValue]
  | succ w ih =>
    have prev := ih (fun i hi => h i (by omega))
    have cur := h w (by omega)
    simp only [Nat.add_one_sub_one,Nat.add_one_ne_zero,ite_false,wordValue,pow_succ]
    rw [cur]
    linear_combination prev

private def mask (P : Program) (lo hi : ℕ) : Program :=
  List.ofFn fun i : Fin P.length => if lo ≤ i.val ∧ i.val < hi then P[i] else .halt

private theorem mask_fetch (P : Program) (a b i : ℕ) :
    (mask P a b).getD i .halt = if a ≤ i ∧ i < b then P.getD i .halt else .halt := by
  simp only [mask,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  by_cases h : i<P.length <;> simp [h,List.getElem?_eq_getElem,List.getElem?_eq_none_iff]

private theorem lift_run {P : Program} {a b t : ℕ} {s u : State}
    (r : run (mask P a b) s t=some u) : run P s t=some u := by
  induction t generalizing u with
  | zero => exact r
  | succ t ih =>
    rw [run] at r ⊢
    cases pre : run (mask P a b) s t with
    | none => rw [pre] at r; cases r
    | some v =>
      rw [pre] at r
      rw [ih pre]
      change step (mask P a b) v=some u at r
      change step P v=some u
      unfold step at r ⊢
      rw [mask_fetch] at r
      by_cases inside : a ≤ v.pc ∧ v.pc < b
      · rw [if_pos inside] at r
        exact r
      · rw [if_neg inside] at r
        cases r

private def protects (k : ℕ) : Instruction → Bool
  | .arithmetic _ _ _ (.direct d) => k != d
  | .arithmetic _ _ _ (.indirect _) => false
  | _ => true

private theorem stable_run {P : Program} {k : ℕ} (ok : P.all (protects k) = true)
    {s u : State} {t : ℕ} (r : run P s t=some u) : u.memory k=s.memory k := by
  induction t generalizing u with
  | zero => cases r; rfl
  | succ t ih =>
    rw [run] at r
    cases pre : run P s t with
    | none => rw [pre] at r; cases r
    | some v =>
      rw [pre] at r
      change step P v=some u at r
      have guard : protects k (P.getD v.pc .halt) = true := by
        rw [List.getD_eq_getElem?_getD]
        cases fetch : P[v.pc]? with
        | none => rfl
        | some i => exact List.all_eq_true.mp ok i (List.mem_of_getElem? fetch)
      unfold step at r
      cases ins : P.getD v.pc .halt with
      | halt => rw [ins] at r; cases r
      | branch c x y dst =>
        rw [ins] at r
        cases hx : IntRAM.read v.memory x <;> cases hy : IntRAM.read v.memory y <;>
          simp [hx,hy] at r
        cases r
        exact (ih pre : v.memory k = s.memory k)
      | arithmetic op x y dst =>
        rw [ins] at r guard
        cases dst with
        | indirect _ => cases guard
        | direct d =>
          have ne : k≠d := by simpa [protects] using guard
          cases hx : IntRAM.read v.memory x <;> cases hy : IntRAM.read v.memory y <;>
            simp [hx,hy,address] at r
          rename_i x' y'
          cases hz : arithmetic op x' y' <;> simp [hz] at r
          cases r
          simpa [Function.update_of_ne ne] using ih pre

set_option maxRecDepth 24000
set_option maxHeartbeats 1000000


/-- The exponentiation divides the temporary product by the modulus.
The extended Euclidean round divides two adjacent remainders. -/
def numeratorBank (euclid : Bool) := if euclid then prevR else product
def divisorBank (euclid : Bool) := if euclid then currR else modulus

private def originCode (euclid : Bool) : Program :=
  if euclid then List.replicate 178 .halt ++
    RandomIntRAM.deterministicCode ((divide prevR currR).emit 178)
  else attemptProgram

private abbrev isolatedDivide (euclid : Bool) := mask (originCode euclid) 178 237

private abbrev comparisonProgram (mode : Bool) := mask (isolatedDivide mode) 205 216

-- The comparison contains register writes and reads. Its data-array access is read-only.
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1600000 in
private theorem comparator_frame (mode : Bool) :
    Occurs (comparisonProgram mode) 205 (compareWords residue (divisorBank mode)) ∧
    (comparisonProgram mode).all (protects span)=true ∧ (comparisonProgram mode).all (protects divisionIndex)=true := by
  constructor
  · unfold Occurs
    intro i
    change Fin 11 at i
    rw [mask_fetch,if_pos (by have := i.isLt; omega)]
    cases mode <;> fin_cases i <;> rfl
  · cases mode <;> decide

private theorem outside_controls {w d : ℕ} {m n : Memory} (f : Outside w d m n) {k : ℕ}
    (hk : k<11) : n k=m k := by
  have big := bank_large w d
  exact f k (by unfold combineWorkRegister; change ¬(k=13 ∨ k=19 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18); omega)
    (.inl (by omega))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem compare_controls (mode : Bool) (k : ℕ) (hk : k<11) :
    (comparisonProgram mode).all (protects k)=true := by cases mode <;> interval_cases k <;> decide

private theorem compare_actual (mode : Bool) (w : ℕ) (m : Memory) (safe : registers w m)
    (A : binary w m residue) (B : binary w m (divisorBank mode)) :
    ∃ out, Path (isolatedDivide mode) ⟨205,m⟩ ⟨216,out⟩ (3+9*w) ∧ registers w out ∧
      out divisionIndex=m divisionIndex ∧ (∀ b i, limb w out b i=limb w m b i) ∧
      (∀ k<11,out k=m k) ∧ (out ord<0 ↔ val w m residue<val w m (divisorBank mode)) := by
  obtain ⟨out,r,h,fr,cost⟩ := compareWords_run (comparisonProgram mode) 205 residue (divisorBank mode) _ _ w m
    (comparator_frame mode).1 (by first | decide | cases mode <;> decide) (by first | decide | cases mode <;> decide) (by have := bank_large w residue; omega)
    (by have := bank_large w (divisorBank mode); omega) (safe.2 _ (by first | decide | cases mode <;> decide) (by first | decide | cases mode <;> decide))
    (safe.2 _ (by first | decide | cases mode <;> decide) (by first | decide | cases mode <;> decide)) safe.1
  refine ⟨out,⟨_,cost,lift_run r⟩,⟨(stable_run (comparator_frame mode).2.1 r).trans safe.1,
    fun b lo hi => (fr b lo).trans (safe.2 b lo hi)⟩,stable_run (comparator_frame mode).2.2 r,
    fun b i => fr _ (by have := bank_large w b; omega),fun k hk => stable_run ((compare_controls mode) k hk) r,?_⟩
  rw [h]
  exact (highestDifference_spec m _ _ w A B).1

private def high (w j : ℕ) (m : Memory) (bank : ℕ) :=
  wordValue m (addressOf w bank+(w-j)) j

private theorem word_head (m : Memory) (a k : ℕ) :
    wordValue m a (k+1) = m a + 2*wordValue m (a+1) k := by
  induction k with
  | zero => simp [wordValue]
  | succ k ih =>
    rw [wordValue,ih]
    change m a+2*wordValue m (a+1) k + 2^(k+1)*m (a+(k+1)) =
      m a + 2*(wordValue m (a+1) k + 2^k*m (a+1+k))
    rw [pow_succ]
    rw [show a+(k+1)=a+1+k by omega]
    ring

private theorem high_next {w j : ℕ} (m : Memory) (bank : ℕ) (h : j<w) :
    high w (j+1) m bank = 2*high w j m bank + limb w m bank (w-(j+1)) := by
  unfold high limb
  rw [word_head,show addressOf w bank+(w-(j+1))+1=addressOf w bank+(w-j) by omega]
  ring

private theorem high_congr {w j b : ℕ} {m n : Memory} (hj : j≤w)
    (same : ∀ k<w, w-j≤k → limb w m b k=limb w n b k) : high w j m b=high w j n b := by
  apply valCongr
  intro i hi
  simpa only [Nat.add_assoc] using same ((w-j)+i) (by omega) (by omega)

private theorem high_bits_bounds {w j b : ℕ} {m : Memory} (hj : j≤w) (hb : binary w m b) :
    0≤high w j m b ∧ high w j m b<2^j := by
  apply wordsBound
  intro i hi
  simpa [Nat.add_assoc] using hb ((w-j)+i) (by omega)

private theorem frame_divIndex {w d : ℕ} {m n : Memory} (f : Outside w d m n) :
    n divisionIndex=m divisionIndex := f _ (by unfold combineWorkRegister; decide)
      (.inl (by have := bank_large w d; change 12<_; omega))

private structure DivInv (mode : Bool) (w : ℕ) (orig : Memory) (j : ℕ) (m : Memory) : Prop where
  regs : registers w m
  index : m divisionIndex=((w-j:ℕ):ℤ)
  N : ∀ k<w, limb w m (numeratorBank mode) k=limb w orig (numeratorBank mode) k
  D : ∀ k<w, limb w m (divisorBank mode) k=limb w orig (divisorBank mode) k
  rb : binary w m residue
  qb : binary w m quotient
  lowZero : ∀ k<w-j, limb w m quotient k=0
  remLt : val w m residue<val w orig (divisorBank mode)
  eqn : high w j orig (numeratorBank mode) = val w orig (divisorBank mode) * high w j m quotient + val w m residue
  banks : ∀ b, legal b → b≠residue → b≠quotient → ∀ i<w, limb w m b i=limb w orig b i
  ctrl : ∀ k<11, m k=orig k

private theorem write_quotient (mode : Bool) (w k : ℕ) (m : Memory) (safe : registers w m)
    (idx : m divisionIndex=(k:ℤ)) (hk : k<w) :
    ∃ out, Path (isolatedDivide mode) ⟨234,m⟩ ⟨236,out⟩ 2 ∧ registers w out ∧
      Outside w quotient m out ∧ out divisionIndex=m divisionIndex ∧
      ∀ i, limb w out quotient i=if i=k then 1 else limb w m quotient i := by
  let d := addressOf w quotient
  let out := updateSet m d k 1
  have rq := safe.2 quotient (by first | decide | cases mode <;> decide) (by first | decide | cases mode <;> decide)
  have r : Path (isolatedDivide mode) ⟨234,m⟩ ⟨236,out⟩ 2 :=
    set_pair (by first | rfl | cases mode <;> rfl) (by first | rfl | cases mode <;> rfl) rq idx (bank_large ..) rfl
  have f : Outside w quotient m out := by
    intro n keep rr
    have p : n≠ptr := fun h => keep (Or.inr (Or.inl h))
    have ne : n≠d+k := by dsimp [d]; omega
    simp [out,updateSet,Function.update_apply,p,ne]
  refine ⟨out,r,outside_reg f safe,f,frame_divIndex f,?_⟩
  intro i
  have big := bank_large w quotient
  by_cases e : i=k <;> simp (disch := omega) [out,limb,updateSet,d,e,ptr,Function.update_apply]


private def quotientBit (r d : ℤ) : ℤ := if r<d then 0 else 1

private structure AfterCorrection (mode : Bool) (w k : ℕ) (old out : Memory) : Prop where
  safe : registers w out
  index : out divisionIndex = old divisionIndex
  unchanged : ∀ b, legal b → b≠residue → b≠quotient → ∀ i<w, limb w out b i=limb w old b i
  residueBits : binary w out residue
  quotientBits : binary w out quotient
  qDigits : ∀ i<w, limb w out quotient i =
    if i=k then quotientBit (val w old residue) (val w old (divisorBank mode)) else limb w old quotient i
  rem : val w out residue =
    val w old residue - val w old (divisorBank mode) * quotientBit (val w old residue) (val w old (divisorBank mode))
  ctrl : ∀ j<11, out j=old j

private theorem correct (mode : Bool) (w k : ℕ) (m : Memory) (hk : k<w) (safe : registers w m)
    (index : m divisionIndex=(k:ℤ)) (rb : binary w m residue) (qb : binary w m quotient)
    (db : binary w m (divisorBank mode)) (q0 : limb w m quotient k=0) :
    ∃ out, Path (isolatedDivide mode) ⟨205,m⟩ ⟨236,out⟩ (9+24*w) ∧ (AfterCorrection mode) w k m out := by
  obtain ⟨u,r,su,iu,eq,low,bCmp⟩ := (compare_actual mode) w m safe rb db
  have branch : step (isolatedDivide mode) ⟨216,u⟩=some ⟨if u ord<0 then 236 else 217,u⟩ := by
    unfold step
    rw [show (isolatedDivide mode).getD 216 .halt = .branch .lt (reg ord) (imm 0) 236 from by cases mode <;> rfl]
    simp [IntRAM.read,comparison]
  have vu (b : ℕ) : val w u b=val w m b := valCongr (fun i _ => eq b i)
  by_cases small : val w m residue<val w m (divisorBank mode)
  · have jmp : Path (isolatedDivide mode) ⟨216,u⟩ ⟨236,u⟩ 1 := path1 (by simpa [bCmp.mpr small] using branch)
    refine ⟨u,bound_mono (path_trans r jmp) (by omega),su,iu,
      fun b _ _ _ i _ => eq b i,sameBits (fun i _ => eq residue i) rb,
      sameBits (fun i _ => eq quotient i) qb,?_,?_,low⟩
    · intro i hi
      by_cases e : i=k <;> simp [eq,e,quotientBit,small,q0]
    · simp [vu,quotientBit,small]
  · have jmp : Path (isolatedDivide mode) ⟨216,u⟩ ⟨217,u⟩ 1 := path1 (by simpa [bCmp.not.mpr small] using branch)
    have big := bank_large w residue
    obtain ⟨t,v,_,ht,subRun,oc,vb,f,h⟩ := combine_run true (isolatedDivide mode) 217 residue (divisorBank mode) residue _ _ _ w u
      (by intro i; change Fin 17 at i; cases mode <;> fin_cases i <;> rfl) (by first | decide | cases mode <;> decide) (by first | decide | cases mode <;> decide) (by first | decide | cases mode <;> decide)
      (by change 44<_; omega) (by
        have l : divisorBank mode ≤ 48 := by cases mode <;> decide
        have z := bank_large w (divisorBank mode)
        omega) (by change 44<_; omega)
      (by omega) (by have := bank_large w (divisorBank mode); omega)
      (su.2 _ (by first | decide | cases mode <;> decide) (by first | decide | cases mode <;> decide)) (su.2 _ (by first | decide | cases mode <;> decide) (by first | decide | cases mode <;> decide)) (su.2 _ (by first | decide | cases mode <;> decide) (by first | decide | cases mode <;> decide))
      su.1 (Or.inl rfl) (compatibles w (by first | decide | cases mode <;> decide : legal (divisorBank mode)) (by first | decide | cases mode <;> decide : legal residue))
      (sameBits (fun i _ => eq residue i) rb) (sameBits (fun i _ => eq (divisorBank mode) i) db)
    have f : Outside w residue u v := f
    have sub : Path (isolatedDivide mode) ⟨217,u⟩ ⟨234,v⟩ (3+15*w) := ⟨_,ht,subRun⟩
    have vr : val w v residue=val w m residue-val w m (divisorBank mode) := by
      change val w v residue-2^w*v carry=val w u residue-val w u (divisorBank mode) at h
      rw [vu,vu] at h
      obtain ⟨_,upper⟩ := wordsBound _ _ _ vb
      change val w v residue<2^w at upper
      rcases oc with z|z
      · simpa [z] using h
      · rw [z,mul_one] at h; omega
    have iv := (frame_divIndex f).trans iu
    obtain ⟨out,write,so,fw,io,dig⟩ := (write_quotient mode) w k v (outside_reg f su) (iv.trans index) hk
    have qv (i : ℕ) (hi : i<w) : limb w v quotient i=limb w m quotient i :=
      (outside_limb f (by first | decide | cases mode <;> decide) (by first | decide | cases mode <;> decide) (by first | decide | cases mode <;> decide : quotient≠residue) hi).trans (eq quotient i)
    have qOut (i : ℕ) (hi : i<w) : limb w out quotient i = if i=k then 1 else limb w m quotient i := by
      simpa [qv i hi] using dig i
    refine ⟨out,bound_mono (path_trans (path_trans (path_trans r jmp) sub) write) (by omega),
      so,io.trans iv,?_,outside_bits fw (by first | decide | cases mode <;> decide) (by first | decide | cases mode <;> decide) (by first | decide | cases mode <;> decide : residue≠quotient) vb,?_,?_,?_,
      fun j hj => (outside_controls fw hj).trans ((outside_controls f hj).trans (low j hj))⟩
    · intro b legalB nr nq i hi
      exact (outside_limb fw (by first | decide | cases mode <;> decide) legalB nq hi).trans
        ((outside_limb f (by first | decide | cases mode <;> decide) legalB nr hi).trans (eq b i))
    · intro i hi
      change limb w out quotient i=0 ∨ limb w out quotient i=1
      rw [qOut i hi]
      split
      · simp
      · exact qb i hi
    · intro i hi
      simpa [quotientBit,small] using qOut i hi
    · rw [outside_val fw (by first | decide | cases mode <;> decide) (by first | decide | cases mode <;> decide) (by first | decide | cases mode <;> decide : residue≠quotient),vr]
      simp [quotientBit,small]

private theorem divisionColumn (mode : Bool) (w j : ℕ) (orig m : Memory) (hj : j<w)
    (nb : binary w orig (numeratorBank mode)) (db : binary w orig (divisorBank mode)) (dp : 0<val w orig (divisorBank mode))
    (inv : (DivInv mode) w orig j m) :
    ∃ out, Path (isolatedDivide mode) ⟨192,m⟩ ⟨236,out⟩ (15+32*w) ∧ (DivInv mode) w orig (j+1) out := by
  let k := w-(j+1)
  have hk : k<w := by dsimp [k]; omega
  let D := val w orig (divisorBank mode)
  let T := val w m residue
  let digit := limb w orig (numeratorBank mode) k
  let Q := high w j m quotient
  let pre := high w j orig (numeratorBank mode)
  have Td : 0≤T := (wordsBound _ _ _ inv.rb).1
  have cap : T<D := inv.remLt
  have qpos : 0≤Q := (high_bits_bounds (by omega) inv.qb).1
  have eqn : pre=D*Q+T := inv.eqn
  have deq : digit=0 ∨ digit=1 := nb k hk
  have dio : 0≤digit ∧ digit≤1 := by rcases deq with h|h <;> simp [h]
  have pp := (high_bits_bounds (show j+1≤w by omega) nb).2
  have advance : high w (j+1) orig (numeratorBank mode)=2*pre+digit := high_next _ _ hj
  rw [advance] at pp
  have pwr : (2:ℤ)^(j+1)≤2^w := pow_le_pow_right₀ (by first | decide | cases mode <;> decide) (by omega)
  have dpos : 0<D := dp
  have rawFits : 2*T+digit<2^w := by nlinarith [mul_nonneg (le_of_lt dpos) qpos]
  have range : 0≤2*T+digit ∧ 2*T+digit<2*D := by omega
  let u := Function.update m divisionIndex (↑k:ℤ)
  let n := updateGet u outerBit (addressOf w (numeratorBank mode)) k
  have dec : Path (isolatedDivide mode) ⟨192,m⟩ ⟨193,u⟩ 1 := by
    apply path1; unfold step
    rw [show (isolatedDivide mode).getD 192 .halt = .arithmetic .add (reg divisionIndex) (imm (-1))
      (.direct divisionIndex) from by cases mode <;> rfl]
    have eq : m divisionIndex+(-1)=(k:ℤ) := by rw [inv.index]; dsimp [k]; omega
    simp [IntRAM.read,arithmetic,address,eq,u]
  have ru : registers w u := by
    refine ⟨by simpa [u,divisionIndex,span] using inv.regs.1,?_⟩
    intro b l h
    simpa (disch := omega) [u,divisionIndex,Function.update_apply] using inv.regs.2 b l h
  have iu : u divisionIndex=(k:ℤ) := by simp [u]
  have load : Path (isolatedDivide mode) ⟨193,u⟩ ⟨195,n⟩ 2 :=
    get_pair (by first | rfl | cases mode <;> rfl) (by first | rfl | cases mode <;> rfl) (ru.2 _ (by first | decide | cases mode <;> decide) (by first | decide | cases mode <;> decide)) iu (bank_large ..)
  have nlimb (b i : ℕ) : limb w n b i=limb w m b i := by
    have := bank_large w b
    simp (disch := omega) [n,u,updateGet,limb,ptr,outerBit,divisionIndex,Function.update_apply]
  have nval (b : ℕ) : val w n b=val w m b := valCongr (fun i _ => nlimb b i)
  have rn : registers w n := (unchangedSmall
    (fun r p o => by simp [n,updateGet,Function.update_apply,p,o]) ru).1
  have idxN : n divisionIndex=(k:ℤ) := by simp [n,updateGet,divisionIndex,ptr,outerBit,iu]
  have tag : n outerBit=digit := by
    have := bank_large w (numeratorBank mode)
    simpa (disch := omega) [n,u,updateGet,divisionIndex,ptr,outerBit,limb,digit,Function.update_apply]
      using inv.N k hk
  have rbN := sameBits (fun i _ => nlimb residue i) inv.rb
  have big := bank_large w residue
  obtain ⟨v,sh,frame,ds⟩ := shift_fill_run (isolatedDivide mode) 195 residue _ w n (reg outerBit) digit
    (by simp [IntRAM.read,tag]) (by intro i; change Fin 10 at i; cases mode <;> fin_cases i <;> rfl) (by first | decide | cases mode <;> decide) (by change 44<_; omega)
    big (rn.2 _ (by first | decide | cases mode <;> decide) (by first | decide | cases mode <;> decide)) rn.1
  have F : Outside w residue n v := outside_move frame
  have untouched (b : ℕ) (h : legal b) (ne : b≠residue) (i : ℕ) (hi : i<w) :
      limb w v b i=limb w m b i := (outside_limb F (by first | decide | cases mode <;> decide) h ne hi).trans (nlimb b i)
  have bv (i : ℕ) (hi : i<w) := untouched (divisorBank mode) (by first | decide | cases mode <;> decide) (by first | decide | cases mode <;> decide) i hi
  have qv (i : ℕ) (hi : i<w) := untouched quotient (by first | decide | cases mode <;> decide) (by first | decide | cases mode <;> decide) i hi
  have nv (i : ℕ) (hi : i<w) := untouched (numeratorBank mode) (by first | decide | cases mode <;> decide) (by first | decide | cases mode <;> decide) i hi
  have vv : val w v (divisorBank mode)=D := valCongr (fun i hi => (bv i hi).trans (inv.D i hi))
  have vbits : binary w v residue := by
    intro i hi
    rw [ds i hi]
    by_cases iz : i=0
    · simpa [iz] using deq
    · simpa [iz] using rbN (i-1) (by omega)
  have shr : val w v residue=2*T+digit := by
    have equation := fill_word ds
    change val w v residue + 2^w*(if w=0 then digit else limb w n residue (w-1)) =
      2*val w n residue+digit at equation
    rw [nval,if_neg (by omega : w≠0)] at equation
    have bound := (wordsBound _ _ _ vbits).1
    change 0≤val w v residue at bound
    rcases rbN (w-1) (by omega) with z|z <;> change limb w n residue (w-1)=_ at z <;>
      rw [z] at equation <;> simp at equation <;> change _ = 2*val w m residue+digit <;> omega
  obtain ⟨out,r,c⟩ := (correct mode) w k v hk (outside_reg F rn) ((frame_divIndex F).trans idxN)
    vbits (sameBits qv inv.qb) (sameBits (fun i hi => (bv i hi).trans (inv.D i hi)) db)
    ((qv _ hk).trans (inv.lowZero k (by dsimp [k]; omega)))
  let z := quotientBit (2*T+digit) D
  have dz (i : ℕ) (hi : i<w) : limb w out quotient i=if i=k then z else limb w m quotient i := by
    simpa [shr,vv,z,qv i hi] using c.qDigits i hi
  have rr : val w out residue = 2*T+digit-D*z := by simpa [shr,vv,z] using c.rem
  have qold : high w j out quotient=Q := by
    apply high_congr (by omega)
    intro i hi hlo
    have ne : i≠k := by dsimp [k]; omega
    simpa [ne] using dz i hi
  have qo : high w (j+1) out quotient=2*Q+z := by
    rw [high_next _ _ hj,qold]
    congr 1
    simpa [k] using dz k hk
  have rlt : val w out residue<D := by
    rw [rr]; dsimp [z,quotientBit]
    split <;> simp_all <;> omega
  refine ⟨out,bound_mono (path_trans (path_trans (path_trans dec load) sh) r) (by omega),
    c.safe,c.index.trans ((frame_divIndex F).trans idxN),?_,?_,c.residueBits,c.quotientBits,?_,rlt,?_,?_,?_⟩
  · intro i hi
    exact (c.unchanged (numeratorBank mode) (by first | decide | cases mode <;> decide) (by first | decide | cases mode <;> decide) (by first | decide | cases mode <;> decide) i hi).trans
      ((nv i hi).trans (inv.N i hi))
  · intro i hi
    exact (c.unchanged (divisorBank mode) (by first | decide | cases mode <;> decide) (by first | decide | cases mode <;> decide) (by first | decide | cases mode <;> decide) i hi).trans
      ((bv i hi).trans (inv.D i hi))
  · intro i hi
    have ne : i≠k := by dsimp [k]; omega
    rw [dz i (by omega),if_neg ne]
    exact inv.lowZero i (by omega)
  · change high w (j+1) orig (numeratorBank mode) = D*high w (j+1) out quotient+val w out residue
    rw [advance,qo,rr,eqn]
    ring
  · intro b legalB nr nq i hi
    exact (c.unchanged b legalB nr nq i hi).trans
      ((untouched b legalB nr i hi).trans (inv.banks b legalB nr nq i hi))
  · intro j hj
    have nc : n j=m j := by
      simp (disch := omega) [n,u,updateGet,Function.update_apply,ptr,outerBit,divisionIndex]
    exact (c.ctrl j hj).trans ((outside_controls F hj).trans (nc.trans (inv.ctrl j hj)))

set_option maxRecDepth 50000 in
private theorem clear_locations (mode : Bool) : Occurs (isolatedDivide mode) 178 (clearWord quotient) ∧
    Occurs (isolatedDivide mode) 184 (clearWord residue) := by
  cases mode <;> constructor <;> unfold Occurs <;> decide

/-- The complete restoring division immediately following the machine's first
multiplication returns the ordinary quotient and remainder on the same bounded run.
Its divisor may be any positive value representable in the shared word width. -/
private theorem isolated_divide_values (mode : Bool) (w : ℕ) (m : Memory) (safe : registers w m)
    (N : bits m (addressOf w (numeratorBank mode)) w) (D : bits m (addressOf w (divisorBank mode)) w)
    (positive : 0<wordValue m (addressOf w (divisorBank mode)) w) :
    ∃ t out, t≤6+27*w+32*w^2 ∧ run (isolatedDivide mode) ⟨178,m⟩ t=some ⟨237,out⟩ ∧
      registers w out ∧ (∀ i<w, out (addressOf w (divisorBank mode)+i)=m (addressOf w (divisorBank mode)+i)) ∧
      (∀ i<w, out (addressOf w (numeratorBank mode)+i)=m (addressOf w (numeratorBank mode)+i)) ∧
      bits out (addressOf w quotient) w ∧ bits out (addressOf w residue) w ∧
      wordValue out (addressOf w quotient) w = wordValue m (addressOf w (numeratorBank mode)) w /
        wordValue m (addressOf w (divisorBank mode)) w ∧
      wordValue out (addressOf w residue) w = wordValue m (addressOf w (numeratorBank mode)) w %
        wordValue m (addressOf w (divisorBank mode)) w ∧
      (∀ b, 32≤b → b≤48 → b≠residue → b≠quotient → ∀ i<w,
        out (addressOf w b+i)=m (addressOf w b+i)) ∧ (∀ k<11,out k=m k) := by
  obtain ⟨q,rq,sq,fq,zq⟩ := loadWord_run false (isolatedDivide mode) 178 w quotient quotient m
    (by first | decide | cases mode <;> decide) (by first | decide | cases mode <;> decide) safe (clear_locations mode).1
  obtain ⟨v,rv,sv,fv,zv⟩ := loadWord_run false (isolatedDivide mode) 184 w residue residue q
    (by first | decide | cases mode <;> decide) (by first | decide | cases mode <;> decide) sq (clear_locations mode).2
  let n := Function.update v divisionIndex (↑w:ℤ)
  have initPath : Path (isolatedDivide mode) ⟨190,v⟩ ⟨191,n⟩ 1 := by
    apply path1; unfold step
    rw [show (isolatedDivide mode).getD 190 .halt = .arithmetic .add (reg span) (imm 0) (.direct divisionIndex) from by cases mode <;> rfl]
    simp [IntRAM.read,arithmetic,address,n,sv.1]
  have nr : registers w n := by
    refine ⟨by simpa [n,divisionIndex,span] using sv.1,?_⟩
    intro k lo hi
    simpa (disch := omega) [n,divisionIndex,Function.update_apply] using sv.2 k lo hi
  have ne (b i : ℕ) : limb w n b i=limb w v b i := by
    have := bank_large w b
    simp (disch := omega) [limb,n,divisionIndex,Function.update_apply]
  have same (b : ℕ) (hb : legal b) (ns : b≠residue) (nq : b≠quotient) {k : ℕ} (hk : k<w) :
      limb w n b k=limb w m b k := (ne b k).trans ((outside_limb fv (by first | decide | cases mode <;> decide) hb ns hk).trans
        (outside_limb fq (by first | decide | cases mode <;> decide) hb nq hk))
  have qr0 (k : ℕ) (hk : k<w) : limb w n quotient k=0 :=
    (ne quotient k).trans ((outside_limb fv (by first | decide | cases mode <;> decide) (by first | decide | cases mode <;> decide) (by first | decide | cases mode <;> decide : quotient≠residue) hk).trans (zq k hk))
  have re0 (k : ℕ) (hk : k<w) : limb w n residue k=0 := (ne residue k).trans (zv k hk)
  have rVal0 : val w n residue=0 := zero_of_digits re0
  have ini : (DivInv mode) w m 0 n := by
    refine ⟨nr,by simp [n],fun _ hi => same (numeratorBank mode) (by first | decide | cases mode <;> decide) (by first | decide | cases mode <;> decide) (by first | decide | cases mode <;> decide) hi,
      fun _ hi => same (divisorBank mode) (by first | decide | cases mode <;> decide) (by first | decide | cases mode <;> decide) (by first | decide | cases mode <;> decide) hi,fun i hi => Or.inl (re0 i hi),
      fun i hi => Or.inl (qr0 i hi),qr0,by rw [rVal0]; exact positive,?_,
      fun b hb ns nq i hi => same b hb ns nq hi,?_⟩
    · simp [high,wordValue,rVal0]
    · intro j hj
      have c : n j=v j := by simp [n,divisionIndex,Function.update_of_ne (by omega : j≠12)]
      exact c.trans ((outside_controls fv hj).trans (outside_controls fq hj))
  have stages (j : ℕ) (hj : j≤w) : ∃ out,
      Path (isolatedDivide mode) ⟨190,v⟩ ⟨191,out⟩ (1+j*(17+32*w)) ∧ (DivInv mode) w m j out := by
    induction j with
    | zero => exact ⟨n,by simpa using initPath,ini⟩
    | succ j ih =>
      have lt : j<w := by omega
      obtain ⟨u,path,hold⟩ := ih (by omega)
      have next : Path (isolatedDivide mode) ⟨191,u⟩ ⟨192,u⟩ 1 := by
        apply path1; unfold step
        rw [show (isolatedDivide mode).getD 191 .halt = .branch .le (reg divisionIndex) (imm 0) 237 from by cases mode <;> rfl]
        simp [IntRAM.read,comparison,hold.index,show w-j≠0 by omega]
      obtain ⟨z,body,si⟩ := (divisionColumn mode) w j m u lt N D positive hold
      have back : Path (isolatedDivide mode) ⟨236,z⟩ ⟨191,z⟩ 1 := by
        apply path1; unfold step
        rw [show (isolatedDivide mode).getD 236 .halt = .branch .eq (imm 0) (imm 0) 191 from by cases mode <;> rfl]
        simp [IntRAM.read,comparison]
      refine ⟨z,bound_mono (path_trans (path_trans (path_trans path next) body) back) ?_,si⟩
      exact le_of_eq (by ring)
  obtain ⟨out,path,finish⟩ := stages w le_rfl
  have exit : Path (isolatedDivide mode) ⟨191,out⟩ ⟨237,out⟩ 1 := by
    apply path1; unfold step
    rw [show (isolatedDivide mode).getD 191 .halt = .branch .le (reg divisionIndex) (imm 0) 237 from by cases mode <;> rfl]
    simp [IntRAM.read,comparison,finish.index]
  obtain ⟨t,ht,full⟩ := path_trans (path_trans (path_trans rq rv) path) exit
  have eqn := finish.eqn
  simp only [high,Nat.sub_self,add_zero] at eqn
  have bounds := wordsBound _ _ _ finish.rb
  obtain ⟨quot,rem⟩ := (Int.ediv_emod_unique positive).mpr
    ⟨by simpa [add_comm] using eqn.symm,bounds.1,finish.remLt⟩
  refine ⟨t,out,?_,full,finish.regs,finish.D,finish.N,finish.qb,finish.rb,quot.symm,rem.symm,
    fun b lb ub nr nq i hi => finish.banks b ⟨lb,ub⟩ nr nq i hi,finish.ctrl⟩
  convert ht using 1 <;> dsimp <;> ring


private def jumpBy (d : ℕ) : Instruction → Instruction
  | .branch cmp x y target => .branch cmp x y (d+target)
  | op => op

private def shifted (d : ℕ) (s : State) : State := ⟨d+s.pc,s.memory⟩

/-- Reading the same instruction bytes with relocated jump targets transports
an arbitrary finite execution. Registers, heap cells and time are unchanged. -/
private theorem transport {P Q : Program} {d : ℕ}
    (code : ∀ pc, P.getD pc .halt ≠ .halt → Q.getD (d+pc) .halt=jumpBy d (P.getD pc .halt))
    {x y : State} {t : ℕ} (r : run P x t=some y) :
    run Q (shifted d x) t=some (shifted d y) := by
  have step_ok (s z : State) (ok : step P s=some z) : step Q (shifted d s)=some (shifted d z) := by
    have live : P.getD s.pc .halt≠.halt := by
      intro h
      unfold step at ok
      rw [h] at ok
      cases ok
    have e := code s.pc live
    unfold step at ok ⊢
    change (match Q.getD (d+s.pc) .halt with
      | .halt => none | .arithmetic op l r dst => _ | .branch op l r k => _) = _
    rw [e]
    cases ins : P.getD s.pc .halt with
    | halt => exact (live ins).elim
    | arithmetic op l r dest =>
      rw [ins] at ok
      cases hl : IntRAM.read s.memory l <;> cases hr : IntRAM.read s.memory r <;>
        simp [jumpBy,shifted,hl,hr] at ok ⊢
      next a b =>
        cases hv : arithmetic op a b <;> cases hd : address s.memory dest <;>
          simp [hv,hd,shifted,Nat.add_assoc] at ok ⊢
        subst z
        simp [Nat.add_assoc,shifted]
    | branch op l r k =>
      rw [ins] at ok
      cases hl : IntRAM.read s.memory l <;> cases hr : IntRAM.read s.memory r <;>
        simp [jumpBy,shifted,hl,hr] at ok ⊢
      subst z
      split <;> simp_all [shifted,Nat.add_assoc]
  induction t generalizing y with
  | zero => cases r; rfl
  | succ t ih =>
    obtain ⟨v,path,one⟩ := Option.bind_eq_some_iff.mp r
    rw [run,ih path]
    exact step_ok v y one

private abbrev physical (random : Bool) : Program :=
  if random then RandomIntRAM.deterministicCode randomizedProgram else attemptProgram

/-- The three modular products in the exponentiation program, in execution
order: accumulator times base, square base, final candidate square. -/
inductive ProductSite | accumulator | squareBase | squareResult | reconstruction

abbrev Site := ProductSite

def needsEEA : ProductSite → Bool
  | .reconstruction => true
  | _ => false

def divideOffset (random : Bool) (site : ProductSite) : ℕ :=
  match site with
  | .reconstruction => 439 + (if random then 15 else 0)
  | .accumulator => if random then 20 else 0
  | .squareBase => 123 + (if random then 20 else 0)
  | .squareResult => 248 + (if random then 20 else 0)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem located_divide (random : Bool) (site : ProductSite) :
    let d := divideOffset random site
    ((physical random).drop (d+178)).take 59 =
      (((originCode (needsEEA site)).drop 178).take 59).map (jumpBy d) := by
  cases random <;> cases site <;> rfl

private theorem divide_transport (random : Bool) (site : ProductSite) {x y : State} {t : ℕ}
    (r : run (isolatedDivide (needsEEA site)) x t=some y) :
    run (physical random) (shifted (divideOffset random site) x) t =
      some (shifted (divideOffset random site) y) := by
  apply transport _ r
  intro pc live
  have keep : 178 ≤ pc ∧ pc < 237 := by
    by_contra miss
    apply live
    rw [isolatedDivide,mask_fetch,if_neg miss]
  rw [show (isolatedDivide (needsEEA site)).getD pc .halt = (originCode (needsEEA site)).getD pc .halt by
        rw [isolatedDivide,mask_fetch,if_pos keep]]
  let d := divideOffset random site
  have pair := congrArg (fun l : List Instruction => l.getD (pc-178) .halt) (located_divide random site)
  change (((physical random).drop (d+178)).take 59).getD _ .halt =
    ((((originCode (needsEEA site)).drop 178).take 59).map (jumpBy d)).getD _ .halt at pair
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt (show pc-178<59 by omega),
    List.getElem?_drop,List.getElem?_map,List.getElem?_take_of_lt (show pc-178<59 by omega)] at pair
  rw [show 178+(pc-178)=pc by omega,show d+178+(pc-178)=d+pc by omega] at pair
  change ((physical random)[d+pc]?).getD .halt = jumpBy d (((originCode (needsEEA site))[pc]?).getD .halt)
  rw [pair]
  cases (originCode (needsEEA site))[pc]? <;> rfl

/-- The actual restoring division for every modular product, including both square calls,
in the deterministic and randomized programs. -/
theorem divide_values_at (random : Bool) (site : ProductSite) (w : ℕ) (m : Memory) (safe : registers w m)
    (N : bits m (addressOf w (numeratorBank (needsEEA site))) w) (D : bits m (addressOf w (divisorBank (needsEEA site))) w)
    (positive : 0<wordValue m (addressOf w (divisorBank (needsEEA site))) w) :
    let d := divideOffset random site
    ∃ t out, t≤6+27*w+32*w^2 ∧ run (if random then RandomIntRAM.deterministicCode randomizedProgram else attemptProgram)
        ⟨d+178,m⟩ t=some ⟨d+237,out⟩ ∧
      registers w out ∧ (∀ i<w, out (addressOf w (divisorBank (needsEEA site))+i)=m (addressOf w (divisorBank (needsEEA site))+i)) ∧
      (∀ i<w, out (addressOf w (numeratorBank (needsEEA site))+i)=m (addressOf w (numeratorBank (needsEEA site))+i)) ∧
      bits out (addressOf w quotient) w ∧ bits out (addressOf w residue) w ∧
      wordValue out (addressOf w quotient) w = wordValue m (addressOf w (numeratorBank (needsEEA site))) w /
        wordValue m (addressOf w (divisorBank (needsEEA site))) w ∧
      wordValue out (addressOf w residue) w = wordValue m (addressOf w (numeratorBank (needsEEA site))) w %
        wordValue m (addressOf w (divisorBank (needsEEA site))) w ∧
      (∀ b, 32≤b → b≤48 → b≠residue → b≠quotient → ∀ i<w,
        out (addressOf w b+i)=m (addressOf w b+i)) ∧ (∀ k<11,out k=m k) := by
  obtain ⟨t,u,c,path,post⟩ := isolated_divide_values (needsEEA site) w m safe N D positive
  exact ⟨t,u,c,divide_transport random site path,post⟩

theorem attempt_divide_values (w : ℕ) (m : Memory) (safe : registers w m)
    (N : bits m (addressOf w product) w) (D : bits m (addressOf w modulus) w)
    (positive : 0<wordValue m (addressOf w modulus) w) :
    ∃ t out, t≤6+27*w+32*w^2 ∧ run attemptProgram ⟨178,m⟩ t=some ⟨237,out⟩ ∧
      registers w out ∧ (∀ i<w, out (addressOf w modulus+i)=m (addressOf w modulus+i)) ∧
      (∀ i<w, out (addressOf w product+i)=m (addressOf w product+i)) ∧
      bits out (addressOf w quotient) w ∧ bits out (addressOf w residue) w ∧
      wordValue out (addressOf w quotient) w = wordValue m (addressOf w product) w /
        wordValue m (addressOf w modulus) w ∧
      wordValue out (addressOf w residue) w = wordValue m (addressOf w product) w %
        wordValue m (addressOf w modulus) w := by
  obtain ⟨t,u,clock,path,regs,modulusWord,productWord,quotBits,remBits,quot,rem,_,_⟩ :=
    divide_values_at false .accumulator w m safe N D positive
  exact ⟨t,u,clock,path,regs,modulusWord,productWord,quotBits,remBits,quot,rem⟩

end TwoSquaresMachine.Division

namespace TwoSquaresMachine.BlockTime
open ANTLocal.IntRAM Assembly
open ANTLocal.RandomIntRAM (deterministicCode)

/-- A slice certificate verifies every program fetch, including jumps assembled
at the address where the block actually runs. -/
private theorem slice_occurs (P : Program) (pc : ℕ) (b : Block)
    (h : (P.drop pc).take b.length = deterministicCode (b.emit pc)) :
    Timing.Occurs P pc b := by
  intro i
  rw [← h]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt i.isLt, List.getElem?_drop]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
/-- The full powering and EEA phases of the randomized program each return with
probability one within a cubic number of instructions once their entry layout
holds. The elapsed time is charged to the original random RAM clock. -/
theorem randomized_phase_clocks (s w time : ℕ) (m : Memory) (safe : Layout s m)
    (wlo : 2 ≤ w) (whi : w ≤ s) (hw : m width = (w : ℤ))
    (hl : m roundLimit = ((s+1 : ℕ) : ℤ)) :
    (∃ t u, t ≤ 500*(s+1)^3 ∧
      RandomIntRAM.runSegment randomizedProgram ⟨⟨121,m⟩,.running,time⟩ t =
        PMF.pure ⟨⟨121+candidate.length,u⟩,.running,time+t⟩ ∧ Layout s u) ∧
    (∃ t u, t ≤ 500*(s+1)^3 ∧
      RandomIntRAM.runSegment randomizedProgram ⟨⟨528,m⟩,.running,time⟩ t =
        PMF.pure ⟨⟨528+reconstruct.length,u⟩,.running,time+t⟩ ∧ Layout s u) := by
  have c := slice_occurs (deterministicCode randomizedProgram) 121 candidate (by rfl)
  have r := slice_occurs (deterministicCode randomizedProgram) 528 reconstruct (by rfl)
  obtain ⟨t,u,h,run,su⟩ := candidate_run_bound _ _ _ _ _ safe wlo whi hw c
  obtain ⟨d,v,k,rv,sv⟩ := reconstruct_run_bound _ _ _ _ safe hl r
  exact ⟨⟨t,u,h,Timing.runSegment_of_projection _ _ _ _ _ run,su⟩,
         ⟨d,v,k,Timing.runSegment_of_projection _ _ _ _ _ rv,sv⟩⟩
end TwoSquaresMachine.BlockTime

namespace TwoSquaresMachine.OutputEncoding
open IntRAM Assembly
private structure Layout (P : Program) (pc bank : ℕ) : Prop where
  f0 : P.getD (pc+0) .halt = .arithmetic .add (imm 1) (imm 0) (.direct significant)
  f1 : P.getD (pc+1) .halt = .arithmetic .add (imm 0) (imm 0) (.direct lane)
  f2 : P.getD (pc+2) .halt = .branch .ge (reg lane) (reg span) (pc+9)
  f3 : P.getD (pc+3) .halt = .arithmetic .add (reg bank) (reg lane) (.direct ptr)
  f4 : P.getD (pc+4) .halt = .arithmetic .add (ind ptr) (imm 0) (.direct xDigit)
  f5 : P.getD (pc+5) .halt = .branch .eq (reg xDigit) (imm 0) (pc+7)
  f6 : P.getD (pc+6) .halt = .arithmetic .add (reg lane) (imm 1) (.direct significant)
  f7 : P.getD (pc+7) .halt = .arithmetic .add (reg lane) (imm 1) (.direct lane)
  f8 : P.getD (pc+8) .halt = .branch .eq (imm 0) (imm 0) (pc+2)
  f9 : P.getD (pc+9) .halt = .arithmetic .add (imm 0) (imm 0) (.indirect outputPtr)
  f10 : P.getD (pc+10) .halt = .arithmetic .add (reg outputPtr) (imm 1) (.direct outputPtr)
  f11 : P.getD (pc+11) .halt = .arithmetic .add (reg significant) (imm 0) (.indirect outputPtr)
  f12 : P.getD (pc+12) .halt = .arithmetic .add (reg outputPtr) (imm 1) (.direct outputPtr)
  f13 : P.getD (pc+13) .halt = .arithmetic .add (imm 0) (imm 0) (.direct lane)
  f14 : P.getD (pc+14) .halt = .branch .ge (reg lane) (reg significant) (pc+21)
  f15 : P.getD (pc+15) .halt = .arithmetic .add (reg bank) (reg lane) (.direct ptr)
  f16 : P.getD (pc+16) .halt = .arithmetic .add (ind ptr) (imm 0) (.direct xDigit)
  f17 : P.getD (pc+17) .halt = .arithmetic .add (reg xDigit) (imm 0) (.indirect outputPtr)
  f18 : P.getD (pc+18) .halt = .arithmetic .add (reg outputPtr) (imm 1) (.direct outputPtr)
  f19 : P.getD (pc+19) .halt = .arithmetic .add (reg lane) (imm 1) (.direct lane)
  f20 : P.getD (pc+20) .halt = .branch .eq (imm 0) (imm 0) (pc+14)
private theorem joined {P : Program} {s t u : State} {n k : ℕ}
    (a : run P s n=some t) (b : run P t k=some u) : run P s (n+k)=some u := by
  have eq (j : ℕ) : run P s (n+j)=run P t j := by
    induction j with
    | zero => exact a
    | succ j ih => simp [run,ih]
  rw [eq,b]
private def preserved (j : ℕ) : Prop :=
  j ≠ significant ∧ j ≠ lane ∧ j ≠ ptr ∧ j ≠ xDigit ∧ j ≠ outputPtr
private theorem high_preserved (j : ℕ) (h : 32 ≤ j) : preserved j := by
  unfold preserved; dsimp [significant,lane,ptr,xDigit,outputPtr]; omega

private def Frame (orig m : Memory) (out count : ℕ) : Prop :=
  ∀ j, preserved j → (j<out ∨ out+count≤j) → m j=orig j

private structure Copying (orig m : Memory) (bank base out n i : ℕ) (raw : ℕ → ℤ) : Prop where
  b : m bank=(base : ℤ)
  len : m significant=(n : ℤ)
  ix : m lane=(i : ℤ)
  outp : m outputPtr=((out+2+i : ℕ) : ℤ)
  source : ∀ j < n, m (base+j)=raw j
  sign : m out=0
  head : m (out+1)=(n : ℤ)
  emitted : ∀ j < i, m (out+2+j)=raw j
  frame : Frame orig m out (2+i)

private theorem output_body (P : Program) (pc bank base out n i : ℕ) (raw : ℕ → ℤ)
    (orig m : Memory) (h : Layout P pc bank) (hs : 32 ≤ bank) (hs' : bank < 64) (hb : 64≤base)
    (apart : base+n≤out) (lt : i<n) (v : Copying orig m bank base out n i raw) :
    ∃ m', run P ⟨pc+14,m⟩ 7=some ⟨pc+14,m'⟩ ∧ Copying orig m' bank base out n (i+1) raw := by
  obtain ⟨vb,vl,vi,vo,src,sign,head,emitted,frame⟩ := v
  let s := base+i
  let d := out+2+i
  let m1 := Function.update m ptr (s : ℤ)
  let m2 := Function.update m1 xDigit (raw i)
  let m3 := Function.update m2 d (raw i)
  let m4 := Function.update m3 outputPtr ((d+1 : ℕ) : ℤ)
  let m5 := Function.update m4 lane ((i+1 : ℕ) : ℤ)
  have v14 : step P ⟨pc+14,m⟩=some ⟨pc+15,m⟩ := by
    simp only [step,h.f14];simp [IntRAM.read,comparison,vi,vl,not_le_of_gt lt,Nat.add_assoc]
  have v15 : step P ⟨pc+15,m⟩=some ⟨pc+16,m1⟩ := by
    simp only [step,h.f15];simp [IntRAM.read,address,arithmetic,m1,s,vb,vi,Nat.add_assoc]
  have p : m1 ptr=(s : ℤ) := Function.update_self ..
  have sr : m1 s=raw i := by
    simp [m1,Function.update_of_ne (show s≠ptr by dsimp [s,ptr];omega),s,src i lt]
  have v16 : step P ⟨pc+16,m1⟩=some ⟨pc+17,m2⟩ := by
    simp only [step,h.f16];simp [IntRAM.read,address,arithmetic,m2,p,sr,Nat.add_assoc]
  have wr : m2 outputPtr=(d : ℤ) := by simpa [m2,m1,outputPtr,xDigit,ptr,d] using vo
  have vv : m2 xDigit=raw i := Function.update_self ..
  have v17 : step P ⟨pc+17,m2⟩=some ⟨pc+18,m3⟩ := by
    simp only [step,h.f17];simp [IntRAM.read,address,arithmetic,m3,wr,vv,Nat.add_assoc]
  have wr' : m3 outputPtr=(d : ℤ) := by
    simpa [m3,Function.update_of_ne (show outputPtr≠d by dsimp [outputPtr,d];omega)] using wr
  have v18 : step P ⟨pc+18,m3⟩=some ⟨pc+19,m4⟩ := by
    simp only [step,h.f18];simp [IntRAM.read,address,arithmetic,m4,wr',Nat.add_assoc]
  have ix : m4 lane=(i : ℤ) := by
    simpa [m4,m3,m2,m1,lane,outputPtr,xDigit,ptr,Function.update_of_ne (show 13≠d by dsimp [d];omega)] using vi
  have v19 : step P ⟨pc+19,m4⟩=some ⟨pc+20,m5⟩ := by
    simp only [step,h.f19];simp [IntRAM.read,address,arithmetic,m5,ix,Nat.add_assoc]
  have v20 : step P ⟨pc+20,m5⟩=some ⟨pc+14,m5⟩ := by
    simp only [step,h.f20];simp [IntRAM.read,comparison]
  refine ⟨m5,by simp [run,v14,v15,v16,v17,v18,v19,v20],?_⟩
  have keep (j : ℕ) (ok : preserved j) (ne : j≠d) : m5 j=m j := by
    obtain ⟨_,l,pp,x,o⟩ := ok
    simp [m5,m4,m3,m2,m1,Function.update_of_ne l,Function.update_of_ne pp,
      Function.update_of_ne x,Function.update_of_ne o,Function.update_of_ne ne]
  have ks : m5 significant=m significant := by
    simp [m5,m4,m3,m2,m1,significant,lane,outputPtr,xDigit,ptr,
      Function.update_of_ne (show 22≠d by dsimp [d];omega)]
  constructor
  · rw [keep bank (high_preserved _ hs) (by dsimp [d];omega)]; exact vb
  · exact ks.trans vl
  · simp [m5]
  · simp [m5,m4,lane,outputPtr,d,Nat.add_assoc]
  · intro j hj; rw [keep _ (high_preserved _ (by omega)) (by dsimp [d];omega)];exact src j hj
  · rw [keep _ (high_preserved _ (by omega)) (by dsimp [d];omega)];exact sign
  · rw [keep _ (high_preserved _ (by omega)) (by dsimp [d];omega)];exact head
  · intro j hj
    by_cases eq : j=i
    · subst j
      change m5 d=raw i
      simp [m5,m4,m3,Function.update_of_ne (show d≠lane by dsimp [d,lane];omega),
        Function.update_of_ne (show d≠outputPtr by dsimp [d,outputPtr];omega)]
    · rw [keep _ (high_preserved _ (by omega)) (by dsimp [d];omega)];exact emitted j (by omega)
  · intro j pr range'
    rw [keep _ pr (by dsimp [d];omega)]
    exact frame j pr (by omega)


private theorem output_many (P : Program) (pc bank base out n : ℕ) (raw : ℕ → ℤ)
    (orig : Memory) (h : Layout P pc bank) (hs : 32 ≤ bank) (hs' : bank < 64) (hb : 64 ≤ base)
    (apart : base+n≤out) (k i : ℕ) (m : Memory) (last : i+k=n)
    (v : Copying orig m bank base out n i raw) :
    ∃ m', run P ⟨pc+14,m⟩ (7*k+1)=some ⟨pc+21,m'⟩ ∧ Copying orig m' bank base out n n raw := by
  induction k generalizing i m with
  | zero =>
    have eq : i=n := by omega
    subst i
    refine ⟨m,?_,v⟩
    change step P ⟨pc+14,m⟩ = _
    simp only [step,h.f14];simp [IntRAM.read,comparison,v.ix,v.len]
  | succ k ih =>
    obtain ⟨a,r1,s⟩ := output_body P pc bank base out n i raw orig m h hs hs' hb apart (by omega) v
    obtain ⟨b,r2,t⟩ := ih (i+1) a (by omega) s
    exact ⟨b,by rw [show 7*(k+1)+1=7+(7*k+1) by omega];exact joined r1 r2,t⟩

private theorem emit_digits (P : Program) (pc bank base out n : ℕ) (raw : ℕ → ℤ)
    (m : Memory) (h : Layout P pc bank) (hs : 32 ≤ bank) (hs' : bank < 64) (hb : 64 ≤ base)
    (apart : base+n≤out) (bs : m bank=(base : ℤ)) (len : m significant=(n : ℤ))
    (op : m outputPtr=(out : ℤ)) (word : ∀ j < n, m (base+j)=raw j) :
    ∃ m', run P ⟨pc+9,m⟩ (7*n+6)=some ⟨pc+21,m'⟩ ∧ Copying m m' bank base out n n raw := by
  let a := Function.update m out 0
  let b := Function.update a outputPtr ((out+1 : ℕ) : ℤ)
  let c := Function.update b (out+1) (n : ℤ)
  let d := Function.update c outputPtr ((out+2 : ℕ) : ℤ)
  let e := Function.update d lane 0
  have aop : a outputPtr=(out : ℤ) := by
    simpa [a,Function.update_of_ne (show outputPtr≠out by dsimp [outputPtr];omega)] using op
  have sl : b significant=(n : ℤ) := by
    simpa [a,b,significant,outputPtr,Function.update_of_ne (show 22≠out by omega)] using len
  have cop : c outputPtr=((out+1 : ℕ) : ℤ) := by
    simp [c,b,Function.update_of_ne (show outputPtr≠out+1 by dsimp [outputPtr];omega)]
  have h9 : step P ⟨pc+9,m⟩=some ⟨pc+10,a⟩ := by
    simp only [step,h.f9];simp [IntRAM.read,arithmetic,address,op,a,Nat.add_assoc]
  have h10 : step P ⟨pc+10,a⟩=some ⟨pc+11,b⟩ := by
    simp only [step,h.f10];simp [IntRAM.read,arithmetic,address,aop,b,Nat.add_assoc]
  have h11 : step P ⟨pc+11,b⟩=some ⟨pc+12,c⟩ := by
    have bp : b outputPtr=((out+1 : ℕ) : ℤ) := Function.update_self ..
    have pos : 0≤(out : ℤ)+1 := by omega
    simp only [step,h.f11];simp [IntRAM.read,arithmetic,address,sl,bp,pos,c,Nat.add_assoc]
  have h12 : step P ⟨pc+12,c⟩=some ⟨pc+13,d⟩ := by
    simp only [step,h.f12];simp [IntRAM.read,arithmetic,address,cop,d,Nat.add_assoc]; ring
  have h13 : step P ⟨pc+13,d⟩=some ⟨pc+14,e⟩ := by
    simp only [step,h.f13];simp [IntRAM.read,arithmetic,address,e,Nat.add_assoc]
  have pre : run P ⟨pc+9,m⟩ 5=some ⟨pc+14,e⟩ := by simp [run,h9,h10,h11,h12,h13]
  have keep (j : ℕ) (l : j≠lane) (o : j≠outputPtr) (ne : j≠out) (ne' : j≠out+1) : e j=m j := by
    simp [e,d,c,b,a,Function.update_of_ne l,Function.update_of_ne o,Function.update_of_ne ne,Function.update_of_ne ne']
  have v : Copying m e bank base out n 0 raw := by
    constructor
    · rw [keep bank (by dsimp [lane];omega) (by dsimp [outputPtr];omega) (by omega) (by omega),bs]
    · rw [keep significant (by decide) (by decide) (by dsimp [significant];omega) (by dsimp [significant];omega),len]
    · simp [e]
    · simp [e,d,lane,outputPtr]
    · intro j hj
      rw [keep _ (by dsimp [lane];omega) (by dsimp [outputPtr];omega) (by omega) (by omega)];exact word j hj
    · simp [e,d,c,b,a,Function.update_of_ne (show out≠lane by dsimp [lane];omega),
        Function.update_of_ne (show out≠outputPtr by dsimp [outputPtr];omega)]
    · simp [e,d,c,Function.update_of_ne (show out+1≠lane by dsimp [lane];omega),
        Function.update_of_ne (show out+1≠outputPtr by dsimp [outputPtr];omega)]
    · simp
    · intro j pr ran
      exact keep j pr.2.1 pr.2.2.2.2 (by omega) (by omega)
  obtain ⟨m',mid,done⟩ := output_many P pc bank base out n raw m h hs hs' hb apart n 0 e (by simp) v
  exact ⟨m',by rw [show 7*n+6=5+(7*n+1) by omega];exact joined pre mid,done⟩

private def spanLength (raw : ℕ → ℤ) : ℕ → ℕ
  | 0 => 1
  | k+1 => if raw k=0 then spanLength raw k else k+1
private def Scanned (orig m : Memory) (raw : ℕ → ℤ) (i : ℕ) : Prop :=
  m significant=(spanLength raw i : ℤ) ∧ m lane=(i : ℤ) ∧
  ∀ j, j≠significant → j≠lane → j≠ptr → j≠xDigit → m j=orig j

private theorem scan_body (P : Program) (pc bank base w i : ℕ) (raw : ℕ → ℤ)
    (orig m : Memory) (h : Layout P pc bank) (hs : 32 ≤ bank) (hb : 64≤base)
    (bs : orig bank=(base : ℤ)) (width : orig span=(w : ℤ))
    (word : ∀ j < w, orig (base+j)=raw j) (lt : i < w) (v : Scanned orig m raw i) :
    ∃ t ≤ 7, ∃ m', run P ⟨pc+2,m⟩ t=some ⟨pc+2,m'⟩ ∧ Scanned orig m' raw (i+1) := by
  obtain ⟨sz,ix,same⟩ := v
  have bank' : m bank=(base : ℤ) := (same _ (by dsimp [significant];omega) (by dsimp [lane];omega)
    (by dsimp [ptr];omega) (by dsimp [xDigit];omega)).trans bs
  have len : m span=(w : ℤ) := (same _ (by decide) (by decide) (by decide) (by decide)).trans width
  let s := base+i
  let a := Function.update m ptr (s : ℤ)
  let b := Function.update a xDigit (raw i)
  let c := if raw i=0 then b else Function.update b significant ((i+1 : ℕ) : ℤ)
  let d := Function.update c lane ((i+1 : ℕ) : ℤ)
  have p : a ptr=(s : ℤ) := Function.update_self ..
  have atS : a s=raw i := by
    have hh : m s=orig s := same s (by dsimp [s,significant];omega) (by dsimp [s,lane];omega)
      (by dsimp [s,ptr];omega) (by dsimp [s,xDigit];omega)
    simp [a,Function.update_of_ne (show s≠ptr by dsimp [s,ptr];omega),hh,s,word i lt]
  have t2 : step P ⟨pc+2,m⟩=some ⟨pc+3,m⟩ := by
    simp only [step,h.f2];simp [IntRAM.read,comparison,ix,len,not_le_of_gt lt,Nat.add_assoc]
  have t3 : step P ⟨pc+3,m⟩=some ⟨pc+4,a⟩ := by
    simp only [step,h.f3];simp [IntRAM.read,arithmetic,address,a,s,ix,bank',Nat.add_assoc]
  have t4 : step P ⟨pc+4,a⟩=some ⟨pc+5,b⟩ := by
    simp only [step,h.f4];simp [IntRAM.read,arithmetic,address,b,p,atS,Nat.add_assoc]
  have digit : b xDigit=raw i := Function.update_self ..
  have ix' : b lane=(i : ℤ) := by simpa [b,a,lane,xDigit,ptr] using ix
  have ix'' : c lane=(i : ℤ) := by
    dsimp [c]; split <;> simp_all [lane,significant]
  have t7 : step P ⟨pc+7,c⟩=some ⟨pc+8,d⟩ := by
    simp only [step,h.f7];simp [IntRAM.read,arithmetic,address,d,ix'',Nat.add_assoc]
  have t8 : step P ⟨pc+8,d⟩=some ⟨pc+2,d⟩ := by
    simp only [step,h.f8];simp [IntRAM.read,comparison]
  have done : Scanned orig d raw (i+1) := by
    refine ⟨?_,Function.update_self ..,?_⟩
    · by_cases z : raw i=0 <;> simp [d,c,b,a,z,spanLength,significant,lane,ptr,xDigit,sz]
    · intro j js jl jp jx
      by_cases z : raw i=0 <;> simp [d,c,b,a,z,Function.update_of_ne js,Function.update_of_ne jl,
        Function.update_of_ne jp,Function.update_of_ne jx,same j js jl jp jx]
  by_cases z : raw i=0
  · have t5 : step P ⟨pc+5,b⟩=some ⟨pc+7,c⟩ := by
      simp only [step,h.f5];simp [IntRAM.read,comparison,c,digit,z]
    exact ⟨6,by decide,d,by simp [run,t2,t3,t4,t5,t7,t8],done⟩
  · have t5 : step P ⟨pc+5,b⟩=some ⟨pc+6,b⟩ := by
      simp only [step,h.f5];simp [IntRAM.read,comparison,digit,z,Nat.add_assoc]
    have t6 : step P ⟨pc+6,b⟩=some ⟨pc+7,c⟩ := by
      simp only [step,h.f6];simp [IntRAM.read,arithmetic,address,c,z,ix',Nat.add_assoc]
    exact ⟨7,by decide,d,by simp [run,t2,t3,t4,t5,t6,t7,t8],done⟩

private theorem scan_many (P : Program) (pc bank base w : ℕ) (raw : ℕ → ℤ)
    (orig : Memory) (h : Layout P pc bank) (hs : 32 ≤ bank) (hb : 64≤base)
    (bs : orig bank=(base : ℤ)) (width : orig span=(w : ℤ))
    (word : ∀ j < w, orig (base+j)=raw j) (k i : ℕ) (m : Memory) (last : i+k=w)
    (v : Scanned orig m raw i) :
    ∃ t ≤ 7*k+1, ∃ m', run P ⟨pc+2,m⟩ t=some ⟨pc+9,m'⟩ ∧ Scanned orig m' raw w := by
  induction k generalizing i m with
  | zero =>
    have eq : i=w := by omega
    subst i
    have len : m span=(w : ℤ) := (v.2.2 _ (by decide) (by decide) (by decide) (by decide)).trans width
    refine ⟨1,by decide,m,?_,v⟩
    change step P ⟨pc+2,m⟩ = _
    simp only [step,h.f2];simp [IntRAM.read,comparison,v.2.1,len]
  | succ k ih =>
    obtain ⟨t,ht,a,r,ready⟩ := scan_body P pc bank base w i raw orig m h hs hb bs width word (by omega) v
    obtain ⟨u,hu,b,rr,done⟩ := ih (i+1) a (by omega) ready
    exact ⟨t+u,by omega,b,joined r rr,done⟩

private theorem scan (P : Program) (pc bank base w : ℕ) (raw : ℕ → ℤ) (m : Memory)
    (h : Layout P pc bank) (hs : 32 ≤ bank) (hb : 64≤base)
    (bs : m bank=(base : ℤ)) (width : m span=(w : ℤ))
    (word : ∀ j < w, m (base+j)=raw j) :
    ∃ t ≤ 7*w+3, ∃ m', run P ⟨pc,m⟩ t=some ⟨pc+9,m'⟩ ∧ Scanned m m' raw w := by
  let a := Function.update m significant 1
  let b := Function.update a lane 0
  have f0 := h.f0
  simp only [Nat.add_zero] at f0
  have t0 : step P ⟨pc,m⟩=some ⟨pc+1,a⟩ := by
    simp only [step,f0];simp [IntRAM.read,arithmetic,address,a]
  have t1 : step P ⟨pc+1,a⟩=some ⟨pc+2,b⟩ := by
    simp only [step,h.f1];simp [IntRAM.read,arithmetic,address,b,Nat.add_assoc]
  have ready : Scanned m b raw 0 := by
    refine ⟨by simp [b,a,lane,significant,spanLength],by simp [b],?_⟩
    intro j sj lj _ _;simp [b,a,Function.update_of_ne sj,Function.update_of_ne lj]
  obtain ⟨t,ht,c,rr,done⟩ := scan_many P pc bank base w raw m h hs hb bs width word w 0 b (by simp) ready
  have pre : run P ⟨pc,m⟩ 2=some ⟨pc+2,b⟩ := by simp [run,t0,t1]
  exact ⟨2+t,by omega,c,joined pre rr,done⟩

private def digit (x j : ℕ) : ℤ := ((binaryDigits x).getD j 0 : ℕ)

private theorem canonical_length (x w : ℕ) (fits : (binaryDigits x).length ≤ w) :
    spanLength (digit x) w=(binaryDigits x).length := by
  let n := (binaryDigits x).length
  have size : 0<n := by
    dsimp [n,binaryDigits]
    split
    · decide
    · exact List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr (by assumption))
  have atEnd : spanLength (digit x) n=n := by
    by_cases z : x=0
    · subst x;decide
    have non : binaryDigits x≠[] := List.ne_nil_of_length_pos size
    have neLast : (binaryDigits x).getLast non ≠ 0 := by
      simpa [binaryDigits,z] using Nat.getLast_digit_ne_zero 2 z
    have last : digit x (n-1) ≠ 0 := by
      have he : (binaryDigits x).getD (n-1) 0 = (binaryDigits x).getLast non := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by dsimp [n];omega), List.getLast_eq_getElem]
        rfl
      unfold digit
      rw [he]
      exact_mod_cast neLast
    have en : n-1+1=n := by omega
    conv_lhs => rw [←en,spanLength,if_neg last]
    exact en
  have ext (e : ℕ) : spanLength (digit x) (n+e)=n := by
    induction e with
    | zero => exact atEnd
    | succ e ih =>
      have bnd : (binaryDigits x).length≤n+e := Nat.le_add_right n e
      have z : digit x (n+e)=0 := by simp only [digit,List.getD_eq_getElem?_getD,List.getElem?_eq_none bnd,Option.getD_none,Nat.cast_zero]
      rw [Nat.add_succ,spanLength,if_pos z,ih]
  exact (show n+(w-n)=w by omega) ▸ ext (w-n)

private def digitCells (x : ℕ) := ((binaryDigits x).map Int.ofNat)
private theorem serialized_nat (x : ℕ) : serializeInteger (x : ℤ) =
    0 :: (((binaryDigits x).length : ℕ) : ℤ) :: digitCells x := by
  simp [serializeInteger,digitCells]

private theorem emit_word (P : Program) (pc bank base out w x : ℕ) (m : Memory)
    (h : Layout P pc bank) (hs : 32 ≤ bank) (hs' : bank < 64) (hb : 64 ≤ base)
    (apart : base+w≤out) (bs : m bank=(base : ℤ)) (width : m span=(w : ℤ))
    (op : m outputPtr=(out : ℤ)) (fits : (binaryDigits x).length ≤ w)
    (word : ∀ j < w, m (base+j)=digit x j) :
    ∃ t ≤ 7*w+7*(binaryDigits x).length+9, ∃ m',
      run P ⟨pc,m⟩ t=some ⟨pc+21,m'⟩ ∧
      m' outputPtr=((out+(serializeInteger (x : ℤ)).length : ℕ) : ℤ) ∧
      (∀ j < (serializeInteger (x : ℤ)).length, m' (out+j)=(serializeInteger (x : ℤ)).getD j 0) ∧
      Frame m m' out (serializeInteger (x : ℤ)).length := by
  let n := (binaryDigits x).length
  obtain ⟨k,hk,a,ra,sz,ix,same⟩ := scan P pc bank base w (digit x) m h hs hb bs width word
  have len : a significant=(n : ℤ) := by rw [sz,canonical_length x w fits]
  have stable (j : ℕ) (pr : preserved j) : a j=m j := same j pr.1 pr.2.1 pr.2.2.1 pr.2.2.2.1
  have op' : a outputPtr=(out : ℤ) := (same _ (by decide) (by decide) (by decide) (by decide)).trans op
  have word' (j : ℕ) (hj : j<n) : a (base+j)=digit x j :=
    (stable _ (high_preserved _ (by omega))).trans (word j (by dsimp [n] at hj;omega))
  obtain ⟨b,rb,copy⟩ := emit_digits P pc bank base out n (digit x) a h hs hs' hb (by dsimp [n];omega)
    ((stable _ (high_preserved _ hs)).trans bs) len op' word'
  have length' : (serializeInteger (x : ℤ)).length=2+n := by simp [serialized_nat,digitCells,n];omega
  refine ⟨k+(7*n+6),by dsimp [n];omega,b,joined ra rb,?_,?_,?_⟩
  · rw [length',← Nat.add_assoc];exact copy.outp
  · intro j hj
    cases j with
    | zero => simpa [serialized_nat] using copy.sign
    | succ j =>
      cases j with
      | zero => simpa [serialized_nat,n] using copy.head
      | succ j =>
        have hj' : j<n := by rw [length'] at hj;omega
        have h := copy.emitted j hj'
        change b (out+(j+2)) = _
        rw [show out+(j+2)=out+2+j by omega,h,serialized_nat]
        simp [digit,digitCells,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by dsimp [n] at hj';exact hj')]
  · rw [length']
    intro j pr ran;exact (copy.frame j pr ran).trans (stable j pr)

private structure Written (orig m : Memory) (out : ℕ) (xs : List ℤ) : Prop where
  next : m outputPtr=((out+xs.length : ℕ) : ℤ)
  bytes : ∀ j < xs.length, m (out+j)=xs.getD j 0
  frame : Frame orig m out xs.length

private theorem Written.join {a b c : Memory} {out : ℕ} {x y : List ℤ}
    (high : 64≤out) (hx : Written a b out x) (hy : Written b c (out+x.length) y) :
    Written a c out (x++y) := by
  constructor
  · simpa only [List.length_append,Nat.add_assoc] using hy.next
  · intro j hj
    by_cases left : j<x.length
    · have e := hy.frame (out+j) (high_preserved _ (by omega)) (Or.inl (by omega))
      rw [e,hx.bytes j left,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
        List.getElem?_append_left left]
    · have bound : j-x.length < y.length := by simp only [List.length_append] at hj;omega
      have e := hy.bytes (j-x.length) bound
      rw [show (out+x.length)+(j-x.length)=out+j by omega] at e
      rw [e,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega)]
  · intro j pr ran
    simp only [List.length_append] at ran
    exact (hy.frame j pr (by omega)).trans (hx.frame j pr (by omega))

private theorem start_output (P : Program) (pc base : ℕ) (m : Memory) (hb : m outputBase=(base : ℤ))
    (fetch : P.getD pc .halt = .arithmetic .add (reg outputBase) (imm 0) (.direct outputPtr)) :
    ∃ m', run P ⟨pc,m⟩ 1=some ⟨pc+1,m'⟩ ∧ Written m m' base [] := by
  let m' := Function.update m outputPtr (base : ℤ)
  refine ⟨m',?_,by simp [m'],by simp,?_⟩
  · change step P ⟨pc,m⟩=_
    simp only [step,fetch];simp [IntRAM.read,arithmetic,address,m',hb]
  · intro j pr _
    exact Function.update_of_ne pr.2.2.2.2 ..

private theorem push_cell (P : Program) (pc out : ℕ) (x : ℤ) (m : Memory)
    (fetch : P.getD pc .halt = .arithmetic .add (imm x) (imm 0) (.indirect outputPtr))
    (inc : P.getD (pc+1) .halt = .arithmetic .add (reg outputPtr) (imm 1) (.direct outputPtr))
    (high : 64≤out) (op : m outputPtr=(out : ℤ)) :
    ∃ m', run P ⟨pc,m⟩ 2=some ⟨pc+2,m'⟩ ∧ Written m m' out [x] := by
  let a := Function.update m out x
  let b := Function.update a outputPtr ((out+1 : ℕ) : ℤ)
  have ao : a outputPtr=(out : ℤ) :=
    (Function.update_of_ne (show outputPtr≠out by dsimp [outputPtr];omega) ..).trans op
  have h0 : step P ⟨pc,m⟩=some ⟨pc+1,a⟩ := by
    simp only [step,fetch];simp [IntRAM.read,arithmetic,address,op,a]
  have h1 : step P ⟨pc+1,a⟩=some ⟨pc+2,b⟩ := by
    simp only [step,inc];simp [IntRAM.read,arithmetic,address,ao,b,Nat.add_assoc]
  refine ⟨b,by simp [run,h0,h1],by simp [b],?_,?_⟩
  · intro j hj
    have e : j=0 := by simp at hj;omega
    simp [e,a,b,Function.update_of_ne (show out≠outputPtr by dsimp [outputPtr];omega)]
  · intro j pr ran
    have ne : j≠out := by simp at ran;omega
    simp [b,a,Function.update_of_ne pr.2.2.2.2,Function.update_of_ne ne]

private def codeFor (r : Bool) := if r then RandomIntRAM.deterministicCode randomizedProgram else attemptProgram
private def entry (r : Bool) : ℕ := if r then 798 else 783
private def header (r : Bool) : List ℤ := if r then [2] else [3,0,1,1]
private def firstNumber (r : Bool) : ℕ := if r then 801 else 792
private def startClock (r : Bool) : ℕ := if r then 3 else 9

set_option maxRecDepth 50000 in
private theorem attempt_header (out : ℕ) (m : Memory) (high : 64≤out) (hb : m outputBase=(out : ℤ)) :
    ∃ m', run (codeFor false) ⟨783,m⟩ 9=some ⟨792,m'⟩ ∧ Written m m' out [3,0,1,1] := by
  obtain ⟨a0,r0,z0⟩ := start_output (codeFor false) 783 out m hb (by rfl)
  have b0 : run (codeFor false) ⟨783,m⟩ 1=some ⟨784,a0⟩ := r0
  have op0 : a0 outputPtr=((out+0 : ℕ) : ℤ) := by simpa using z0.next
  obtain ⟨a1,v1,c1⟩ := push_cell (codeFor false) 784 (out+0) 3 a0 (by rfl) (by rfl) (by omega) op0
  have b1 : run (codeFor false) ⟨783,m⟩ 3=some ⟨786,a1⟩ := joined b0 v1
  have z1 : Written m a1 out [3] := Written.join high z0 c1
  have op1 : a1 outputPtr=((out+1 : ℕ) : ℤ) := by simpa using z1.next
  obtain ⟨a2,v2,c2⟩ := push_cell (codeFor false) 786 (out+1) 0 a1 (by rfl) (by rfl) (by omega) op1
  have b2 : run (codeFor false) ⟨783,m⟩ 5=some ⟨788,a2⟩ := joined b1 v2
  have z2 : Written m a2 out [3,0] := Written.join high z1 c2
  have op2 : a2 outputPtr=((out+2 : ℕ) : ℤ) := by simpa using z2.next
  obtain ⟨a3,v3,c3⟩ := push_cell (codeFor false) 788 (out+2) 1 a2 (by rfl) (by rfl) (by omega) op2
  have b3 : run (codeFor false) ⟨783,m⟩ 7=some ⟨790,a3⟩ := joined b2 v3
  have z3 : Written m a3 out [3,0,1] := Written.join high z2 c3
  have op3 : a3 outputPtr=((out+3 : ℕ) : ℤ) := by simpa using z3.next
  obtain ⟨a4,v4,c4⟩ := push_cell (codeFor false) 790 (out+3) 1 a3 (by rfl) (by rfl) (by omega) op3
  have b4 : run (codeFor false) ⟨783,m⟩ 9=some ⟨792,a4⟩ := joined b3 v4
  have z4 : Written m a4 out [3,0,1,1] := Written.join high z3 c4
  exact ⟨a4,b4,z4⟩

set_option maxRecDepth 50000 in
private theorem random_header (out : ℕ) (m : Memory) (high : 64≤out) (hb : m outputBase=(out : ℤ)) :
    ∃ m', run (codeFor true) ⟨798,m⟩ 3=some ⟨801,m'⟩ ∧ Written m m' out [2] := by
  obtain ⟨a0,r0,z0⟩ := start_output (codeFor true) 798 out m hb (by rfl)
  have b0 : run (codeFor true) ⟨798,m⟩ 1=some ⟨799,a0⟩ := r0
  have op0 : a0 outputPtr=((out+0 : ℕ) : ℤ) := by simpa using z0.next
  obtain ⟨a1,v1,c1⟩ := push_cell (codeFor true) 799 (out+0) 2 a0 (by rfl) (by rfl) (by omega) op0
  have b1 : run (codeFor true) ⟨798,m⟩ 3=some ⟨801,a1⟩ := joined b0 v1
  have z1 : Written m a1 out [2] := Written.join high z0 c1
  exact ⟨a1,b1,z1⟩

private theorem emit_header (r : Bool) (out : ℕ) (m : Memory) (high : 64≤out)
    (hb : m outputBase=(out : ℤ)) :
    ∃ m', run (codeFor r) ⟨entry r,m⟩ (startClock r)=some ⟨firstNumber r,m'⟩ ∧ Written m m' out (header r) := by
  cases r with
  | false => exact attempt_header out m high hb
  | true => exact random_header out m high hb

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1200000 in
private theorem coordsFirst (r : Bool) : Layout (codeFor r) (firstNumber r) currR := by
  cases r <;> constructor <;> rfl

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1200000 in
private theorem coordsSecond (r : Bool) : Layout (codeFor r) (firstNumber r+21) currT := by
  cases r <;> constructor <;> rfl

private theorem after_prefix (P : Program) (pc bank src out w x : ℕ) (pre : List ℤ) (orig a : Memory)
    (h : Layout P pc bank) (hs : 32 ≤ bank) (hs' : bank < 64) (hb : 64 ≤ src)
    (apart : src+w≤out) (bs : orig bank=(src : ℤ)) (width : orig span=(w : ℤ))
    (fits : (binaryDigits x).length ≤ w) (word : ∀ j < w, orig (src+j)=digit x j)
    (previous : Written orig a out pre) :
    ∃ k ≤ 7*w+7*(binaryDigits x).length+9, ∃ b,
      run P ⟨pc,a⟩ k=some ⟨pc+21,b⟩ ∧ Written orig b out (pre++serializeInteger (x : ℤ)) := by
  have bank' : a bank=(src : ℤ) := (previous.frame bank (high_preserved _ hs) (Or.inl (by omega))).trans bs
  have width' : a span=(w : ℤ) :=
    (previous.frame _ (by unfold preserved;decide) (Or.inl (by dsimp [span];omega))).trans width
  have source (j : ℕ) (hj : j<w) : a (src+j)=digit x j :=
    (previous.frame _ (high_preserved _ (by omega)) (Or.inl (by omega))).trans (word j hj)
  obtain ⟨k,hk,b,action,pointer,bytes,frame⟩ := emit_word P pc bank src (out+pre.length) w x a h
    hs hs' hb (by omega) bank' width' previous.next fits source
  exact ⟨k,hk,b,action,Written.join (by omega) previous ⟨pointer,bytes,frame⟩⟩

private def args (random : Bool) (r t : ℕ) : List ℤ :=
  if random then [r,t] else [1,r,t]

private theorem bytes_for (random : Bool) (r t : ℕ) :
    header random++serializeInteger (r : ℤ)++serializeInteger (t : ℤ) = serialize (args random r t) := by
  have oneEncoding : serializeInteger 1=[0,1,1] := by decide
  cases random <;> simp [header,args,serialize,oneEncoding,List.append_assoc]

/-- Both actual success encoders scan padded little-endian coordinate arrays, discard
high zero padding while retaining one digit for zero, emit the canonical integer headers
and bits, and relocate the result to output address zero. The bound counts actual
instructions through the state at HALT and applies to arbitrary word widths. -/
theorem encode_success_verified (random : Bool) (w r t rb tb out : ℕ) (m : Memory)
    (hr : m currR=(rb : ℤ)) (ht : m currT=(tb : ℤ)) (hw : m span=(w : ℤ))
    (ho : m outputBase=(out : ℤ)) (rlow : 64≤rb) (tlow : 64≤tb)
    (rapart : rb+w≤out) (tapart : tb+w≤out) (room : 2*w+8≤out)
    (rfit : (binaryDigits r).length ≤ w) (tfit : (binaryDigits t).length ≤ w)
    (rword : ∀ j < w, m (rb+j)=((binaryDigits r).getD j 0 : ℕ))
    (tword : ∀ j < w, m (tb+j)=((binaryDigits t).getD j 0 : ℕ)) :
    let xs : List ℤ := if random then [r,t] else [1,r,t]
    let code := if random then RandomIntRAM.deterministicCode randomizedProgram else attemptProgram
    ∃ k ≤ 38*w+62, ∃ final : State,
      run code ⟨if random then 798 else 783,m⟩ k=some final ∧
      final.pc=(if random then 857 else 848) ∧ code.getD final.pc .halt=.halt ∧
      outputMatches final.memory xs := by
  let xs := args random r t
  obtain ⟨a,pre,head⟩ := emit_header random out m (by omega) ho
  obtain ⟨kr,cr,b,rr,first⟩ := after_prefix (codeFor random) (firstNumber random) currR rb out w r
    (header random) m a (coordsFirst random) (by decide) (by decide) rlow rapart hr hw rfit rword head
  obtain ⟨kt,ct,c,rt,second⟩ := after_prefix (codeFor random) (firstNumber random+21) currT tb out w t
    _ m b (coordsSecond random) (by decide) (by decide) tlow tapart ht hw tfit tword first
  rw [bytes_for] at second
  have cond : c outputBase=(out : ℤ) :=
    (second.frame _ (high_preserved _ (by decide)) (Or.inl (by dsimp [outputBase];omega))).trans ho
  have lower_upper : 3 ≤ (serialize xs).length ∧ (serialize xs).length ≤ 2*w+8 := by
    change 3 ≤ (serialize (args random r t)).length ∧ _
    change _ ∧ (serialize (args random r t)).length ≤ _
    rw [←bytes_for]
    cases random <;> simp [header,serialized_nat,digitCells] <;> omega
  obtain ⟨final,rel,pc,halt,ok⟩ := Output.success_relocation random out xs c cond second.next
    lower_upper.1 (by omega) second.bytes
  have address : firstNumber random+21+21=(if random then 843 else 834) := by cases random <;> rfl
  rw [←address] at rel
  have clock : startClock random≤9 := by cases random <;> decide
  refine ⟨startClock random+kr+kt+(5*((serialize xs).length-3)+10),by omega,final,?_,?_,halt,ok⟩
  · exact joined (joined (joined pre rr) rt) rel
  · simpa only [show ((if random then 843 else 834)+14)=(if random then 857 else 848) by cases random <;> rfl] using pc

set_option maxRecDepth 50000 in
/-- Starting at the actual randomized success encoder and counting the final HALT,
the full output segment has a point-mass law, the required canonical [r,t] output
and at most 38*w+63 physical instruction ticks. -/
theorem randomized_encoder_halts (time w r t rb tb out : ℕ) (m : Memory)
    (hr : m currR=(rb : ℤ)) (ht : m currT=(tb : ℤ)) (hw : m span=(w : ℤ))
    (ho : m outputBase=(out : ℤ)) (rlow : 64≤rb) (tlow : 64≤tb)
    (rapart : rb+w≤out) (tapart : tb+w≤out) (room : 2*w+8≤out)
    (rfit : (binaryDigits r).length ≤ w) (tfit : (binaryDigits t).length ≤ w)
    (rword : ∀ j < w, m (rb+j)=((binaryDigits r).getD j 0 : ℕ))
    (tword : ∀ j < w, m (tb+j)=((binaryDigits t).getD j 0 : ℕ)) :
    ∃ k ≤ 38*w+63, ∃ final : State, outputMatches final.memory [r,t] ∧
      RandomIntRAM.runSegment randomizedProgram ⟨⟨798,m⟩,.running,time⟩ k =
        PMF.pure ⟨final,.done,time+k⟩ := by
  obtain ⟨k,bound,final,run',e,_,valid⟩ :=
    encode_success_verified true w r t rb tb out m hr ht hw ho rlow tlow rapart tapart room rfit tfit rword tword
  change final.pc=857 at e
  have fetch : randomizedProgram.getD final.pc (.deterministic .halt)=.deterministic .halt := by rw [e];rfl
  have seg := Timing.runSegment_of_projection randomizedProgram ⟨798,m⟩ final time k run'
  refine ⟨k+1,by omega,final,valid,?_⟩
  rw [RandomIntRAM.runSegment,seg,PMF.pure_bind]
  unfold RandomIntRAM.step
  simp only [ne_eq,not_true_eq_false,if_false,fetch,Nat.add_assoc]

end TwoSquaresMachine.OutputEncoding

namespace TwoSquaresMachine.ModularProduct

open ANTLocal.IntRAM Assembly Timing Multiplication


/-- The five multiplication blocks of the executable two-squares algorithm. -/
inductive MultiplySite | accumulator | squareBase | squareResult | squareR | coefficient

def leftBank : MultiplySite → ℕ
  | .accumulator | .squareResult => power
  | .squareBase => base
  | .squareR => currR
  | .coefficient => quotient

def rightBank : MultiplySite → ℕ
  | .accumulator | .squareBase => base
  | .squareResult => power
  | .squareR => currR
  | .coefficient => currT

def multiplyOffset (random : Bool) : MultiplySite → ℕ
  | .accumulator => if random then 20 else 0
  | .squareBase => 123+(if random then 20 else 0)
  | .squareResult => 248+(if random then 20 else 0)
  | .squareR => 425+(if random then 15 else 0)
  | .coefficient => 570+(if random then 15 else 0)

private def originMul (site : MultiplySite) : Program := List.replicate 122 .halt ++
  RandomIntRAM.deterministicCode ((multiply (leftBank site) (rightBank site) product).emit 122)

private abbrev isolatedMul (site : MultiplySite) := Division.mask (originMul site) 122 178

/-- Everything except the three working arrays and the scalar scratch
registers is observationally available to the surrounding caller. -/
private def Kept (w k : ℕ) : Prop := k<11 ∨ ∃ b, legal b ∧ b≠accumulator ∧ b≠term ∧ b≠product ∧
  ∃ i<w, k=addressOf w b+i

private theorem kept_excludes {w k : ℕ} (pk : Kept w k) {i : ℕ} (lo : 11 ≤ i) (hi : i < 64) : k ≠ i := by
  rcases pk with low | ⟨b,_,_,_,_,j,_,rfl⟩
  · omega
  · have := bank_large w b
    omega

private theorem outside_keeps {w d : ℕ} {m n : Memory} (f : Outside w d m n)
    (temp : d=accumulator ∨ d=term ∨ d=product) {k : ℕ} (pk : Kept w k) : n k=m k := by
  rcases pk with low | ⟨b,hb,ba,bt,bp,i,hi,rfl⟩
  · exact Division.outside_controls f low
  · rcases temp with rfl|rfl|rfl
    · exact outside_limb f (by decide) hb ba hi
    · exact outside_limb f (by decide) hb bt hi
    · exact outside_limb f (by decide) hb bp hi

private structure SiteInv (site : MultiplySite) (w : ℕ) (orig : Memory) (j : ℕ) (m : Memory) : Prop where
  regs : registers w m
  index : m productIndex=(j:ℤ)
  multiplier : ∀ k<w, limb w m (rightBank site) k=limb w orig (rightBank site) k
  termBits : binary w m term
  accBits : binary w m accumulator
  termEq : val w m term ≡ val w orig (leftBank site) * 2^j [ZMOD 2^w]
  accEq : val w m accumulator ≡ val w orig (leftBank site) * wordValue orig (addressOf w (rightBank site)) j [ZMOD 2^w]


set_option maxRecDepth 40000 in
private theorem moveSites (site : MultiplySite) :
    Occurs (isolatedMul site) 122 (clearWord accumulator) ∧
    Occurs (isolatedMul site) 128 (copyWord (leftBank site) term) ∧
    Occurs (isolatedMul site) 170 (copyWord accumulator product) := by
  cases site <;> refine ⟨?_,?_,?_⟩ <;> unfold Occurs <;> decide

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

private theorem guardedColumn (site : MultiplySite) (w j : ℕ) (orig m : Memory) (hj : j<w) (H : SiteInv site w orig j m)
    (multiplierBits : binary w orig (rightBank site)) (stable : ∀ k, Kept w k → m k=orig k) :
    ∃ out, Path (isolatedMul site) ⟨138,m⟩ ⟨169,out⟩ (10+23*w) ∧ SiteInv site w orig (j+1) out ∧
      ∀ k, Kept w k → out k=orig k := by
  let a := addressOf w (rightBank site)
  let n := updateGet m outerBit a j
  have mr := H.regs.2 (rightBank site) (by first | decide | cases site <;> decide) (by first | decide | cases site <;> decide)
  have load : Path (isolatedMul site) ⟨138,m⟩ ⟨140,n⟩ 2 :=
    get_pair (P:=isolatedMul site) (pc:=138) (bank:=rightBank site) (i:=productIndex) (dst:=outerBit) (base:=a) (j:=j) (by cases site <;> rfl) (by cases site <;> rfl) mr H.index (bank_large ..)
  have unchanged (k : ℕ) (p : k≠ptr) (o : k≠outerBit) : n k=m k := by
    simp [n,updateGet,Function.update_apply,p,o]
  obtain ⟨rn,eqIndex,eqWords⟩ := unchangedSmall unchanged H.regs
  have wordEq (b : ℕ) : val w n b=val w m b := valCongr (fun i _ => eqWords b i)
  have hn : SiteInv site w orig j n :=
    ⟨rn,eqIndex.trans H.index,fun k hk => (eqWords (rightBank site) k).trans (H.multiplier k hk),
      sameBits (fun i _ => eqWords term i) H.termBits,
      sameBits (fun i _ => eqWords accumulator i) H.accBits,
      by rw [wordEq]; exact H.termEq,by rw [wordEq]; exact H.accEq⟩
  have digit : n outerBit=limb w orig (rightBank site) j := by simpa [n,updateGet,a] using H.multiplier j hj
  have dispatch : step (isolatedMul site) ⟨140,n⟩ =
      some ⟨if n outerBit=0 then 158 else 141,n⟩ := by
    unfold step
    rw [show (isolatedMul site).getD 140 .halt = .branch .eq (reg outerBit) (imm 0) 158 from by cases site <;> rfl]
    simp [IntRAM.read,comparison]
  have keepN (k : ℕ) (hk : Kept w k) := (unchanged k (kept_excludes hk (by decide) (by decide))
    (kept_excludes hk (by decide) (by decide))).trans (stable k hk)
  let post := fun v : Memory => registers w v ∧ v productIndex=(j:ℤ) ∧
    (∀ k<w, limb w v (rightBank site) k=limb w orig (rightBank site) k) ∧ binary w v term ∧ binary w v accumulator ∧
    val w v term ≡ val w orig (leftBank site)*2^j [ZMOD 2^w] ∧
    val w v accumulator ≡ val w orig (leftBank site) * wordValue orig (addressOf w (rightBank site)) (j+1) [ZMOD 2^w]
  have addOrSkip : ∃ v, Path (isolatedMul site) ⟨140,n⟩ ⟨158,v⟩ (4+15*w) ∧
      (∀ k, Kept w k → v k=orig k) ∧ post v := by
    rcases multiplierBits j hj with z|z
    · have tag : n outerBit=0 := digit.trans z
      have jump : Path (isolatedMul site) ⟨140,n⟩ ⟨158,n⟩ 1 := path1 (by simpa [tag] using dispatch)
      refine ⟨n,bound_mono jump (by omega),keepN,hn.regs,hn.index,hn.multiplier,hn.termBits,hn.accBits,hn.termEq,?_⟩
      simpa [wordValue,z] using hn.accEq
    · have tag : n outerBit=1 := digit.trans z
      have enter : Path (isolatedMul site) ⟨140,n⟩ ⟨141,n⟩ 1 := path1 (by simpa [tag] using dispatch)
      obtain ⟨v,run,sv,frame,bin,eq⟩ := add_fullIn (isolatedMul site) _ _ hn.regs hn.accBits hn.termBits (by intro i; change Fin 17 at i; cases site <;> fin_cases i <;> rfl)
      refine ⟨v,bound_mono (path_trans enter run) (by omega),
        fun k hk => (outside_keeps frame (Or.inl rfl) hk).trans (keepN k hk),sv,(outside_index frame).trans hn.index,
        fun k hk => (outside_limb frame (by first | decide | cases site <;> decide) (by first | decide | cases site <;> decide) (by first | decide | cases site <;> decide : (rightBank site)≠accumulator) hk).trans
          (hn.multiplier k hk),outside_bits frame (by first | decide | cases site <;> decide) (by first | decide | cases site <;> decide) (by first | decide | cases site <;> decide : term≠accumulator)
          hn.termBits,bin,?_,?_⟩
      · rw [outside_val frame (by first | decide | cases site <;> decide) (by first | decide | cases site <;> decide) (by first | decide | cases site <;> decide : term≠accumulator)]
        exact hn.termEq
      · have hsum := eq.trans (hn.accEq.add hn.termEq)
        rw [wordValue,z,mul_one,mul_add]
        exact hsum
  obtain ⟨v,addRun,keepV,sv,iv,bv,tv,av,et,ea⟩ := addOrSkip
  obtain ⟨q,shift,sq,frame,bin,twice⟩ := shift_fullIn (isolatedMul site) w v sv tv (by intro i; change Fin 10 at i; cases site <;> fin_cases i <;> rfl)
  have incReg := (outside_index frame).trans iv
  have inc := incr_step (P:=(isolatedMul site)) (pc:=168) (by cases site <;> rfl) incReg
  let out := Function.update q productIndex (↑(j+1):ℤ)
  obtain ⟨sr,unchangedWords⟩ := indexWrite (j+1) sq
  have vals (b : ℕ) : val w out b=val w q b := valCongr (fun i _ => unchangedWords b i)
  refine ⟨out,bound_mono (path_trans (path_trans (path_trans load addRun) shift) inc) (by omega),
    ⟨sr,by simp [out],?_,sameBits (fun i _ => unchangedWords term i) bin,?_,?_,?_⟩,?_⟩
  · intro k hk
    exact (unchangedWords (rightBank site) k).trans ((outside_limb frame (by first | decide | cases site <;> decide) (by first | decide | cases site <;> decide)
      (by first | decide | cases site <;> decide : (rightBank site)≠term) hk).trans (bv k hk))
  · exact sameBits (fun i _ => unchangedWords accumulator i) (outside_bits frame (by first | decide | cases site <;> decide)
      (by first | decide | cases site <;> decide) (by first | decide | cases site <;> decide : accumulator≠term) av)
  · rw [vals]
    convert twice.trans ((Int.ModEq.refl (n:=2^w) (2:ℤ)).mul et) using 1 <;> ring
  · rw [vals,outside_val frame (by first | decide | cases site <;> decide) (by first | decide | cases site <;> decide) (by first | decide | cases site <;> decide : accumulator≠term)]
    exact ea

  · intro k hk
    have ne : k≠productIndex := kept_excludes hk (by decide) (by decide)
    exact (Function.update_of_ne ne ..).trans
      ((outside_keeps frame (Or.inr (Or.inl rfl)) hk).trans (keepV k hk))

private theorem isolated_product (site : MultiplySite) (w : ℕ) (m : Memory) (safe : registers w m)
    (A : bits m (addressOf w (leftBank site)) w) (B : bits m (addressOf w (rightBank site)) w) :
    ∃ t out, t≤8+31*w+23*w^2 ∧ run (isolatedMul site) ⟨122,m⟩ t=some ⟨178,out⟩ ∧
      registers w out ∧ (∀ k, Kept w k → out k=m k) ∧
      bits out (addressOf w product) w ∧
      wordValue out (addressOf w product) w =
        (wordValue m (addressOf w (leftBank site)) w * wordValue m (addressOf w (rightBank site)) w) % (2^w) := by
  obtain ⟨cl,cr,cs,cf,hc⟩ := loadWord_run false (isolatedMul site) 122 w accumulator accumulator m
    (by first | decide | cases site <;> decide) (by first | decide | cases site <;> decide) safe (moveSites site).1
  obtain ⟨cp,pr,ps,pf,hp⟩ := loadWord_run true (isolatedMul site) 128 w (leftBank site) term cl
    (by first | decide | cases site <;> decide) (by first | decide | cases site <;> decide) cs (moveSites site).2.1
  let n := Function.update cp productIndex (0:ℤ)
  obtain ⟨sn,targetEq⟩ := indexWrite 0 ps
  have cZero (i : ℕ) (hi : i<w) : limb w n accumulator i=0 := by
    exact (targetEq accumulator i).trans ((outside_limb pf (by first | decide | cases site <;> decide) (by first | decide | cases site <;> decide)
      (by first | decide | cases site <;> decide : accumulator≠term) hi).trans (hc i hi))
  have tCopy (i : ℕ) (hi : i<w) : limb w n term i=limb w m (leftBank site) i := by
    exact (targetEq term i).trans ((hp i hi).trans (outside_limb cf (by first | decide | cases site <;> decide) (by first | decide | cases site <;> decide)
      (by first | decide | cases site <;> decide : (leftBank site)≠accumulator) hi))
  have init : SiteInv site w m 0 n := by
    refine ⟨sn,by simp [n],?_,sameBits tCopy A,?_,?_,?_⟩
    · intro k hk
      exact (targetEq (rightBank site) k).trans ((outside_limb pf (by first | decide | cases site <;> decide) (by first | decide | cases site <;> decide) (by first | decide | cases site <;> decide : (rightBank site)≠term)
        hk).trans (outside_limb cf (by first | decide | cases site <;> decide) (by first | decide | cases site <;> decide) (by first | decide | cases site <;> decide : (rightBank site)≠accumulator) hk))
    · intro i hi
      exact Or.inl (cZero i hi)
    · have eq : val w n term=val w m (leftBank site) := valCongr tCopy
      rw [pow_zero,mul_one,eq]
    · rw [show val w n accumulator=0 from zero_of_digits cZero]
      simp [wordValue]
  let framed := fun j u => SiteInv site w m j u ∧ ∀ k, Kept w k → u k=m k
  have start : framed 0 n := by
    refine ⟨init,?_⟩
    intro k hk
    have ne : k≠productIndex := kept_excludes hk (by decide) (by decide)
    exact (Function.update_of_ne ne ..).trans ((outside_keeps pf (Or.inr (Or.inl rfl)) hk).trans
      (outside_keeps cf (Or.inl rfl) hk))
  obtain ⟨q,body,finish,keepQ⟩ := ascending (P:=isolatedMul site) (stop:=w) (exit:=170) (jump:=169) (m:=cp) (i:=productIndex) (lim:=span) (pc:=136)
    framed (10+23*w) (by cases site <;> rfl) (by cases site <;> rfl) (by cases site <;> rfl) start
    (fun _ _ inv => ⟨inv.1.index,inv.1.regs.1⟩) (fun j hj v hv => guardedColumn site w j m v hj hv.1 B hv.2)
  obtain ⟨out,store,so,fo,digits⟩ := loadWord_run true (isolatedMul site) 170 w accumulator product q
    (by first | decide | cases site <;> decide) (by first | decide | cases site <;> decide) finish.regs (moveSites site).2.2
  have outBits := sameBits digits finish.accBits
  have outValue := valCongr digits
  have route := path_trans (path_trans (path_trans cr pr) body) store
  obtain ⟨t,ht,r⟩ := route
  refine ⟨t,out,?_,r,so,fun k hk => (outside_keeps fo (Or.inr (Or.inr rfl)) hk).trans (keepQ k hk),outBits,?_⟩
  · convert ht using 1 <;> dsimp <;> ring
  · have range' := wordsBound _ _ _ outBits
    rw [← Int.emod_eq_of_lt range'.1 range'.2,outValue]
    exact finish.accEq


set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem product_location (random : Bool) (site : MultiplySite) :
    let d := multiplyOffset random site
    ((Division.physical random).drop (d+122)).take 56 =
      ((originMul site).drop 122 |>.take 56).map (Division.jumpBy d) := by
  cases random <;> cases site <;> rfl

private theorem product_transport (random : Bool) (site : MultiplySite) {x y : State} {t : ℕ}
    (r : run (isolatedMul site) x t=some y) :
    run (Division.physical random) (Division.shifted (multiplyOffset random site) x) t =
      some (Division.shifted (multiplyOffset random site) y) := by
  apply Division.transport _ r
  intro pc live
  have keep : 122 ≤ pc ∧ pc < 178 := by
    by_contra miss
    apply live
    rw [isolatedMul,Division.mask_fetch,if_neg miss]
  rw [show (isolatedMul site).getD pc .halt = (originMul site).getD pc .halt by
        rw [isolatedMul,Division.mask_fetch,if_pos keep]]
  let d := multiplyOffset random site
  have pair := congrArg (fun l : List Instruction => l.getD (pc-122) .halt) (product_location random site)
  change (((Division.physical random).drop (d+122)).take 56).getD _ .halt =
    ((((originMul site).drop 122).take 56).map (Division.jumpBy d)).getD _ .halt at pair
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt (show pc-122<56 by omega),
    List.getElem?_drop,List.getElem?_map,List.getElem?_take_of_lt (show pc-122<56 by omega)] at pair
  rw [show 122+(pc-122)=pc by omega,show d+122+(pc-122)=d+pc by omega] at pair
  change ((Division.physical random)[d+pc]?).getD .halt = Division.jumpBy d (((originMul site)[pc]?).getD .halt)
  rw [pair]
  cases (originMul site)[pc]? <;> rfl

/-- The same fixed-width multiplier implements each of the five operand choices
in both machines, preserving untouched banks and loop control registers. -/
theorem multiply_at (random : Bool) (site : MultiplySite) (w : ℕ) (m : Memory) (safe : registers w m)
    (A : bits m (addressOf w (leftBank site)) w) (B : bits m (addressOf w (rightBank site)) w) :
    let d := multiplyOffset random site
    ∃ t out, t≤8+31*w+23*w^2 ∧
      run (if random then RandomIntRAM.deterministicCode randomizedProgram else attemptProgram)
        ⟨d+122,m⟩ t=some ⟨d+178,out⟩ ∧
      registers w out ∧ (∀ k<11,out k=m k) ∧
      (∀ b,32≤b → b≤48 → b≠accumulator → b≠term → b≠product → ∀ i<w,
        out (addressOf w b+i)=m (addressOf w b+i)) ∧ bits out (addressOf w product) w ∧
      wordValue out (addressOf w product) w =
        (wordValue m (addressOf w (leftBank site)) w * wordValue m (addressOf w (rightBank site)) w) % (2^w) := by
  obtain ⟨t,out,clock,run,regs,frame,bitsOut,value⟩ := isolated_product site w m safe A B
  exact ⟨t,out,clock,product_transport random site run,regs,fun k hk => frame k (Or.inl hk),
    fun b lo hi a s p i lt => frame _ (.inr ⟨b,⟨lo,hi⟩,a,s,p,i,lt,rfl⟩),bitsOut,value⟩

private theorem framedMultiply (w : ℕ) (m : Memory) (safe : registers w m)
    (A : bits m (addressOf w power) w) (B : bits m (addressOf w base) w) :
    ∃ t out, t≤8+31*w+23*w^2 ∧ run attemptProgram ⟨122,m⟩ t=some ⟨178,out⟩ ∧
      registers w out ∧ (∀ i<w, limb w out modulus i=limb w m modulus i) ∧
      bits out (addressOf w product) w ∧
      wordValue out (addressOf w product) w =
        (wordValue m (addressOf w power) w * wordValue m (addressOf w base) w) % (2^w) := by
  obtain ⟨t,u,c,r,s,_,fr,b,v⟩ := multiply_at false .accumulator w m safe A B
  exact ⟨t,u,c,r,s,fr modulus (by decide) (by decide) (by decide) (by decide) (by decide),b,v⟩


-- Compare every emitted instruction of the trailing residue copy once, at its actual address.
set_option maxRecDepth 50000 in
private theorem copy_location : Occurs attemptProgram 237 (copyWord residue power) := by
  unfold Occurs
  decide

/-- Entry-to-return result of the first serial modular product in Algorithm 4.5.1.
The initially encoded modulus is also preserved in the final state. -/
theorem attempt_mulReduce_value (w : ℕ) (m : Memory) (safe : registers w m)
    (A : bits m (addressOf w power) w) (B : bits m (addressOf w base) w)
    (M : bits m (addressOf w modulus) w) (positive : 0<wordValue m (addressOf w modulus) w)
    (fit : wordValue m (addressOf w power) w * wordValue m (addressOf w base) w < 2^w) :
    ∃ t out, t≤16+65*w+55*w^2 ∧ run attemptProgram ⟨122,m⟩ t=some ⟨245,out⟩ ∧
      registers w out ∧ (∀ i<w, out (addressOf w modulus+i)=m (addressOf w modulus+i)) ∧
      bits out (addressOf w power) w ∧
      wordValue out (addressOf w power) w =
        (wordValue m (addressOf w power) w * wordValue m (addressOf w base) w) %
          wordValue m (addressOf w modulus) w := by
  obtain ⟨t,x,tb,rx,sx,modX,bx,productX⟩ := framedMultiply w m safe A B
  have nonneg := mul_nonneg (wordsBound _ _ _ A).1 (wordsBound _ _ _ B).1
  rw [Int.emod_eq_of_lt nonneg fit] at productX
  have mx : val w x modulus=val w m modulus := valCongr modX
  have modBits : bits x (addressOf w modulus) w := sameBits modX M
  have px : 0<val w x modulus := mx.symm ▸ positive
  obtain ⟨t',y,db,ry,sy,modY,_,_,byRem,_,rem⟩ :=
    Division.attempt_divide_values w x sx bx modBits px
  obtain ⟨out,copy,so,frame,values⟩ := loadWord_run true attemptProgram 237 w residue power y
    (by decide) (by decide) sy copy_location
  have final := path_trans (path_trans (show Path attemptProgram ⟨122,m⟩ ⟨178,x⟩ _ from ⟨t,tb,rx⟩)
    (show Path attemptProgram ⟨178,x⟩ ⟨237,y⟩ _ from ⟨t',db,ry⟩)) copy
  obtain ⟨time,ht,htEnd⟩ := final
  refine ⟨time,out,?_,htEnd,so,?_,sameBits values byRem,?_⟩
  · convert ht using 1 <;> dsimp <;> ring
  · intro i hi
    exact (outside_limb frame (by decide) (by decide) (by decide : modulus≠power) hi).trans
      ((modY i hi).trans (modX i hi))
  · have valCopy : val w out power=val w y residue := valCongr values
    change val w out power=val w m power*val w m base%val w m modulus
    change val w y residue=val w x product%val w x modulus at rem
    change val w x product=val w m power*val w m base at productX
    rw [valCopy,rem,productX,mx]

end TwoSquaresMachine.ModularProduct

namespace TwoSquaresMachine.ModularProduct
open ANTLocal.IntRAM Assembly Timing Multiplication

/-- The allocated product width suffices for every pair of residues. The same
actual modular multiply returns a residue ready for the next exponent bit. -/
theorem multiply_reduced_residues (p : ℕ) (hp : 0 < p) (m : Memory)
    (safe : registers (2*bitLength (p : ℤ)+2) m)
    (A B : ℕ) (aSmall : A < p) (bSmall : B < p) :
    let s := 2*bitLength (p : ℤ)+2
    (bits m (addressOf s power) s ∧ bits m (addressOf s base) s ∧ bits m (addressOf s modulus) s) →
    wordValue m (addressOf s power) s = (A : ℤ) →
    wordValue m (addressOf s base) s = (B : ℤ) →
    wordValue m (addressOf s modulus) s = (p : ℤ) →
    ∃ t out, t ≤ 16+65*s+55*s^2 ∧ run attemptProgram ⟨122,m⟩ t=some ⟨245,out⟩ ∧
      registers s out ∧ (∀ i<s, out (addressOf s modulus+i)=m (addressOf s modulus+i)) ∧
      bits out (addressOf s power) s ∧ wordValue out (addressOf s power) s = ((A*B%p:ℕ):ℤ) ∧
      (A*B%p < p) := by
  let w := bitLength (p : ℤ)
  let s := 2*w+2
  change (_ ∧ _ ∧ _) → _ → _ → _ → _
  rintro ⟨hA,hB,hM⟩ av bv mv
  have cap : p < 2^w := (Nat.lt_size_self p).trans_le (Nat.pow_le_pow_right (by decide)
    (show p.size ≤ w from le_max_right _ _))
  have fitNat : A*B < 2^s := by
    have bound : A*B < 2^w*2^w := Nat.mul_lt_mul_of_lt_of_le
      (aSmall.trans cap) (bSmall.trans cap).le (by positivity)
    have pw : 2^s = (2^w * 2^w) * 4 := by
      change 2^(2*w+2) = _
      rw [two_mul,pow_add,pow_add]
      norm_num
    rw [pw]
    omega
  have fit : wordValue m (addressOf s power) s * wordValue m (addressOf s base) s < 2^s := by
    rw [av,bv]
    exact_mod_cast fitNat
  obtain ⟨n,u,clock,path,regs,frame,bitsOut,value⟩ :=
    attempt_mulReduce_value s m safe hA hB hM (by rw [mv]; exact_mod_cast hp) fit
  rw [av,bv,mv] at value
  exact ⟨n,u,clock,path,regs,frame,bitsOut,by exact_mod_cast value,Nat.mod_lt _ hp⟩

end TwoSquaresMachine.ModularProduct

namespace TwoSquaresMachine.BankLayout

open ANTLocal.IntRAM Assembly
open ANTLocal.RandomIntRAM (deterministicCode)

private def loadAdvanceCode (pc bank n : ℕ) : Program :=
  [.arithmetic .add (reg inputPtr) (imm 1) (.direct inputPtr),
    .arithmetic .add (imm 0) (imm 0) (.direct lane),
    .branch .ge (reg lane) (reg n) (pc+8),
    .arithmetic .add (reg bank) (reg lane) (.direct ptr),
    .arithmetic .add (ind inputPtr) (imm 0) (.indirect ptr),
    .arithmetic .add (reg inputPtr) (imm 1) (.direct inputPtr),
    .arithmetic .add (reg lane) (imm 1) (.direct lane),
    .branch .eq (imm 0) (imm 0) (pc+2)]

private theorem loadAdvanceCode_eq (pc bank n : ℕ) :
    deterministicCode ((blocks [bump inputPtr,
      up lane (reg n) (blocks [set bank lane (ind inputPtr), bump inputPtr])]).emit pc) =
      loadAdvanceCode pc bank n := rfl

private theorem loadAdvanceCycle {P : Program} {pc w dst bank header src j : ℕ} {orig m : Memory}
    (loc : ∀ i : Fin 8, P.getD (pc+i.val) .halt = (loadAdvanceCode pc bank header).getD i.val .halt)
    (hb : 32 ≤ bank ∧ bank ≤ 48) (hs : 64 ≤ src) (hd : src+w ≤ dst)
    (hh : header = width ∨ header = argumentWidth) (hj : j < w)
    (h : LoadInv orig w dst bank header src j m) :
    ∃ m', run P ⟨pc+2,m⟩ 6 = some ⟨pc+2,m'⟩ ∧
      LoadInv orig w dst bank header src (j+1) m' := by
  let a := dst+j
  let b := src+j
  let m1 := Function.update m ptr (a : ℤ)
  let m2 := Function.update m1 a (orig b)
  let m3 := Function.update m2 inputPtr ((src+(j+1) : ℕ) : ℤ)
  let m4 := Function.update m3 lane ((j+1 : ℕ) : ℤ)
  have hn : header = 3 ∨ header = 4 := hh
  have t0 : run P ⟨pc+2,m⟩ 0 = some ⟨pc+2,m⟩ := rfl
  have t1 : run P ⟨pc+2,m⟩ 1 = some ⟨pc+3,m⟩ := by
    apply execNext t0
    unfold step
    rw [show P.getD (pc+2) .halt = .branch .ge (reg lane) (reg header) (pc+8) from loc 2]
    simp [IntRAM.read,comparison,h.hlane,h.hwidth,hj.not_ge]
  have t2 : run P ⟨pc+2,m⟩ 2 = some ⟨pc+4,m1⟩ := by
    apply execNext t1
    unfold step
    rw [show P.getD (pc+3) .halt = .arithmetic .add (reg bank) (reg lane) (.direct ptr) from loc 3]
    simp [IntRAM.read,arithmetic,address,h.hbank,h.hlane,m1,a,Nat.cast_add]
  have t3 : run P ⟨pc+2,m⟩ 3 = some ⟨pc+5,m2⟩ := by
    apply execNext t2
    unfold step
    rw [show P.getD (pc+4) .halt = .arithmetic .add (ind inputPtr) (imm 0) (.indirect ptr) from loc 4]
    have he : m1 inputPtr = (b : ℤ) := by simpa [m1,inputPtr,ptr,b] using h.hin
    have hbEq : m1 b = orig b := by
      simp (disch := omega) [m1,b,ptr,Function.update_apply]
      exact h.keep b (by change src+j ≠ 13; omega) (by change src+j ≠ 19; omega)
        (by change src+j ≠ 20; omega) (.inl (by dsimp [b]; omega))
    simp [IntRAM.read,arithmetic,address,m2,he,hbEq,
      show m1 ptr = (a : ℤ) by simp [m1]]
  have t4 : run P ⟨pc+2,m⟩ 4 = some ⟨pc+6,m3⟩ := by
    apply execNext t3
    have he : m2 inputPtr = (b : ℤ) := by
      simpa (disch := omega) [m2,m1,a,b,inputPtr,ptr,Function.update_apply] using h.hin
    simpa [m3,he,b,Nat.cast_add,add_assoc] using
      (addStep (m := m2) (show P.getD (pc+5) .halt =
        .arithmetic .add (reg inputPtr) (imm 1) (.direct inputPtr) from loc 5))
  have t5 : run P ⟨pc+2,m⟩ 5 = some ⟨pc+7,m4⟩ := by
    apply execNext t4
    have he : m3 lane = (j : ℤ) := by
      simpa (disch := omega) [m3,m2,m1,a,inputPtr,lane,ptr,Function.update_apply] using h.hlane
    simpa [m4,he,Nat.cast_add] using
      (addStep (m := m3) (show P.getD (pc+6) .halt =
        .arithmetic .add (reg lane) (imm 1) (.direct lane) from loc 6))
  have t6 : run P ⟨pc+2,m⟩ 6 = some ⟨pc+2,m4⟩ := by
    apply execNext t5
    unfold step
    rw [show P.getD (pc+7) .halt = .branch .eq (imm 0) (imm 0) (pc+2) from loc 7]
    simp [IntRAM.read,comparison]
  refine ⟨m4,t6,?_,?_,by simp [m4],by simp [m4,m3,lane,inputPtr],?_,?_⟩
  · simpa (disch := omega) [m4,m3,m2,m1,a,lane,ptr,inputPtr,Function.update_apply] using h.hbank
  · simpa (disch := omega) [m4,m3,m2,m1,a,lane,ptr,inputPtr,Function.update_apply] using h.hwidth
  · intro i hi
    by_cases he : i = j
    · subst i
      simp (disch := omega) [m4,m3,m2,a,b,lane,inputPtr,Function.update_apply]
    · simpa (disch := omega) [m4,m3,m2,m1,a,lane,ptr,inputPtr,Function.update_apply,
        show dst+i ≠ dst+j by omega] using h.copied i (by omega)
  · intro k hk hl hp hk'
    have hneq : k ≠ a := by dsimp [a]; omega
    simpa [m4,m3,m2,m1,Function.update_apply,hneq,hk,hl,hp] using h.keep k hk hl hp (by omega)

/-- The packed-bit load loop after advancing the input pointer past its header
takes exactly six instructions per digit and three entry and exit instructions. -/
theorem load_advance_word_run (P : Program) (pc w dst bank header src : ℕ) (orig : Memory)
    (hb : 32 ≤ bank ∧ bank ≤ 48) (hs : 64 ≤ src) (hd : src+w ≤ dst)
    (hh : header = width ∨ header = argumentWidth)
    (hbank : orig bank = (dst : ℤ)) (hwidth : orig header = (w : ℤ))
    (hsrc : orig inputPtr + 1 = (src : ℤ))
    (loc : ∀ i : Fin 8, P.getD (pc+i.val) .halt =
      (deterministicCode ((blocks [bump inputPtr,
        up lane (reg header) (blocks [set bank lane (ind inputPtr), bump inputPtr])]).emit pc)).getD i.val .halt) :
    ∃ out, run P ⟨pc,orig⟩ (6*w+3) = some ⟨pc+8,out⟩ ∧
      out bank = (dst : ℤ) ∧ out header = (w : ℤ) ∧
      out lane = (w : ℤ) ∧ out inputPtr = (src+w : ℕ) ∧
      (∀ i < w, out (dst+i) = orig (src+i)) ∧
      ∀ k, k ≠ lane → k ≠ ptr → k ≠ inputPtr →
        (k < dst ∨ dst+w ≤ k) → out k = orig k := by
  have fetch (i : Fin 8) := loc i
  simp only [loadAdvanceCode_eq] at fetch
  let m1 := Function.update orig inputPtr (src : ℤ)
  let m2 := Function.update m1 lane 0
  have hn : header = 3 ∨ header = 4 := hh
  have one : run P ⟨pc,orig⟩ 1 = some ⟨pc+1,m1⟩ := by
    apply execNext (n := 0) (t := ⟨pc,orig⟩) rfl
    unfold step
    rw [show P.getD pc .halt = .arithmetic .add (reg inputPtr) (imm 1) (.direct inputPtr) from fetch 0]
    simp [IntRAM.read,arithmetic,address,m1,hsrc]
  have two : run P ⟨pc,orig⟩ 2 = some ⟨pc+2,m2⟩ := by
    apply execNext one
    unfold step
    rw [show P.getD (pc+1) .halt = .arithmetic .add (imm 0) (imm 0) (.direct lane) from fetch 1]
    rfl
  have progress (j : ℕ) (hj : j ≤ w) :
      ∃ out, run P ⟨pc,orig⟩ (2+6*j) = some ⟨pc+2,out⟩ ∧
        LoadInv orig w dst bank header src j out := by
    induction j with
    | zero =>
      refine ⟨m2, by simpa using two, ?_, ?_, by simp [m2],
        by simp [m2,m1,lane,inputPtr], by omega, ?_⟩
      · simpa (disch := omega) [m2,m1,lane,inputPtr,Function.update_apply] using hbank
      · simpa (disch := omega) [m2,m1,lane,inputPtr,Function.update_apply] using hwidth
      · intro k hk _ hki
        simp [m2,m1,Function.update_apply,hk,hki]
    | succ j ih =>
      obtain ⟨m,hr,hm⟩ := ih (by omega)
      obtain ⟨m',hr',hm'⟩ := loadAdvanceCycle fetch hb hs hd hh (by omega) hm
      exact ⟨m',by simpa [Nat.mul_succ,Nat.add_assoc] using InputRelocation.append_run hr hr',hm'⟩
  obtain ⟨out,hr,hout⟩ := progress w le_rfl
  have exit : step P ⟨pc+2,out⟩ = some ⟨pc+8,out⟩ := by
    unfold step
    rw [show P.getD (pc+2) .halt = .branch .ge (reg lane) (reg header) (pc+8) from fetch 2]
    simp [IntRAM.read,comparison,hout.hlane,hout.hwidth]
  refine ⟨out,?_,hout.hbank,hout.hwidth,hout.hlane,hout.hin,hout.copied,hout.keep⟩
  rw [show 6*w+3 = (2+6*w)+1 by omega]
  exact execNext hr exit

end TwoSquaresMachine.BankLayout

namespace TwoSquaresMachine.BankLayout

open ANTLocal.IntRAM Assembly
open ANTLocal.RandomIntRAM (deterministicCode)

private theorem gamma_header_run (w u : ℕ) (m : Memory)
    (hw : m width = (w : ℤ)) (hu : m (260+w) = (u : ℤ)) :
    let z := Function.update (Function.update m inputPtr ((260+w : ℕ) : ℤ)) argumentWidth (u : ℤ)
    run attemptProgram ⟨91,m⟩ 2 = some ⟨93,z⟩ := by
  let m1 := Function.update m inputPtr ((260+w : ℕ) : ℤ)
  let m2 := Function.update m1 argumentWidth (u : ℤ)
  have r1 : run attemptProgram ⟨91,m⟩ 1 = some ⟨92,m1⟩ := by
    apply execNext (n := 0) (t := ⟨91,m⟩) rfl
    have hs : attemptProgram.getD 91 .halt =
        .arithmetic .add (reg width) (imm 260) (.direct inputPtr) := rfl
    simpa [hw,m1,Nat.cast_add,add_comm] using addStep (m := m) hs
  apply execNext r1
  unfold step
  rw [show attemptProgram.getD 92 .halt =
    .arithmetic .add (ind inputPtr) (imm 0) (.direct argumentWidth) from rfl]
  have he : m1 inputPtr = (260+w : ℕ) := by simp [m1]
  have hm : m1 (260+w) = m (260+w) := by
    simp (disch := omega) [m1,inputPtr,Function.update_apply]
  have hpos : 0 ≤ 260 + (w : ℤ) := by omega
  have haddr : (260 + (w : ℤ)).toNat = 260+w := by omega
  simp [IntRAM.read,arithmetic,address,he,hpos,haddr,hm,hu,m2]
  simp [m1,Nat.cast_add]

/-- The actual generator-loading suffix of the deterministic setup, including
its indirect read of the generator header, preserves the other memory banks.
A legal generator representative with at most the bit width of the modulus
has the exact canonical digit values in the zero-padded generator bank. -/
theorem attempt_loads_generator (g : ℤ) (w : ℕ) (m : Memory)
    (hwidth : m width = (w : ℤ))
    (hshort : (binaryDigits g.natAbs).length ≤ w)
    (hheader : m (260+w) = ((binaryDigits g.natAbs).length : ℤ))
    (hbits : ∀ i < (binaryDigits g.natAbs).length,
      m (261+w+i) = ((binaryDigits g.natAbs).getD i 0 : ℤ))
    (hbank : m generator = (baseAddress (2*w+2) 1 : ℕ))
    (hzero : ∀ i < 2*w+2, m (baseAddress (2*w+2) 1+i) = 0) :
    let u := (binaryDigits g.natAbs).length
    let s := 2*w+2
    let addr := baseAddress s 1
    ∃ out,
      run attemptProgram ⟨91,m⟩ (6*u+5) = some ⟨(setup false).length,out⟩ ∧
      out lane = (u : ℤ) ∧ out argumentWidth = (u : ℤ) ∧
      (∀ i < u, out (addr+i) = ((binaryDigits g.natAbs).getD i 0 : ℤ)) ∧
      (∀ i, u ≤ i → i < s → out (addr+i) = 0) ∧ wordNat out addr s = g.natAbs ∧
      ∀ k, k ≠ lane → k ≠ ptr → k ≠ inputPtr → k ≠ argumentWidth →
        (k < addr ∨ addr+u ≤ k) → out k = m k := by
  let u := (binaryDigits g.natAbs).length
  let s := 2*w+2
  let addr := baseAddress s 1
  let z := Function.update (Function.update m inputPtr ((260+w : ℕ) : ℤ)) argumentWidth (u : ℤ)
  have hz : run attemptProgram ⟨91,m⟩ 2 = some ⟨93,z⟩ := gamma_header_run w u m hwidth hheader
  have hkeep (k : ℕ) (ha : k ≠ argumentWidth) (hi : k ≠ inputPtr) :
      z k = m k := by simp [z,Function.update_apply,ha,hi]
  have hsrc : z inputPtr + 1 = ((261+w : ℕ) : ℤ) := by
    simp [z,argumentWidth,inputPtr,Nat.cast_add]
    omega
  have hL : z argumentWidth = (u : ℤ) := by simp [z]
  have hB : z generator = (addr : ℤ) :=
    (hkeep generator (by decide) (by decide)).trans hbank
  have loc (i : Fin 8) : attemptProgram.getD (93+i.val) .halt =
      (deterministicCode ((blocks [bump inputPtr,
        up lane (reg argumentWidth) (blocks [set generator lane (ind inputPtr), bump inputPtr])]).emit 93)).getD
        i.val .halt := by
    fin_cases i <;> rfl
  have hadr : addr = 300+2*s := by rfl
  have hGap : 261+w+u ≤ addr := by
    change u ≤ w at hshort
    dsimp [s] at hadr
    omega
  obtain ⟨out,hread,_,hN,hLane,_,hCop,hFrame⟩ :=
    load_advance_word_run attemptProgram 93 u addr generator argumentWidth (261+w) z
      (by decide) (by omega) hGap (Or.inr rfl) hB hL hsrc loc
  have hC (i : ℕ) (hi : i < u) :
      out (addr+i) = ((binaryDigits g.natAbs).getD i 0 : ℤ) := by
    rw [hCop i hi]
    exact (hkeep (261+w+i) (by change 261+w+i≠4; omega) (by change 261+w+i≠20; omega)).trans
      (hbits i hi)
  have hZ (i : ℕ) (hi : u ≤ i) (hi' : i < s) : out (addr+i) = 0 := by
    have ha : addr+i ≠ argumentWidth := by change addr+i≠4; omega
    have hp : addr+i ≠ inputPtr := by change addr+i≠20; omega
    have hl : addr+i ≠ lane := by change addr+i≠13; omega
    have ht : addr+i ≠ ptr := by change addr+i≠19; omega
    exact (hFrame _ hl ht hp (.inr (by omega))).trans ((hkeep _ ha hp).trans (hzero i hi'))
  have hr := InputRelocation.append_run hz hread
  have hb : (binaryDigits g.natAbs).length ≤ s := by
    change u ≤ s
    change u ≤ w at hshort
    dsimp [s]
    omega
  have hactual : run attemptProgram ⟨91,m⟩ (6*u+5) = some ⟨(setup false).length,out⟩ := by
    change run attemptProgram ⟨91,m⟩ (6*u+5) = some ⟨101,out⟩
    rw [show 6*u+5 = 2+(6*u+3) by omega]
    exact hr
  refine ⟨out,hactual,
    hLane,hN,hC,hZ,word_value g.natAbs hb hC hZ,?_⟩
  intro k hk hp hi ha hb
  exact (hFrame k hk hp hi hb).trans (hkeep k ha hi)

end TwoSquaresMachine.BankLayout

namespace TwoSquaresMachine.BankLayout

open ANTLocal.IntRAM Assembly

/-- The moved fields really occupy the addresses which the actual generator
tail reads, with the same payload as the canonical serialized input. -/
theorem relocated_generator (p g : ℤ) (m : Memory)
    (copy : ∀ j, 2 ≤ j → j < (serialize [p,g]).length →
      m (j+256) = inputMemory [p,g] j) :
    let w := (binaryDigits p.natAbs).length
    let u := (binaryDigits g.natAbs).length
    m (260+w) = (u : ℤ) ∧
      ∀ i < u, m (261+w+i) = ((binaryDigits g.natAbs).getD i 0 : ℤ) := by
  let w := (binaryDigits p.natAbs).length
  let u := (binaryDigits g.natAbs).length
  have n : (serialize [p,g]).length = w+u+5 := InputRelocation.inputCount false p g
  have head : m (260+w) = (u : ℤ) := by
    rw [show 260+w = (w+4)+256 by omega, copy _ (by omega) (by omega)]
    exact InputRelocation.readSecondLength p g
  refine ⟨head,?_⟩
  intro i hi
  let pre := ([2] : List ℤ) ++ serializeInteger p ++
    [if g<0 then 1 else 0, (u : ℤ)]
  let data := (binaryDigits g.natAbs).map Int.ofNat
  have eq : serialize [p,g] = pre ++ data := by
    simp [pre,data,serialize,serializeInteger,u]
  have len : pre.length = w+5 := by
    simp [pre,serializeInteger,w]
  change i < u at hi
  have copyi := copy (5+w+i) (by omega) (by omega)
  rw [show 5+w+i+256 = 261+w+i by omega,inputMemory,eq,List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [len]; omega),len,
    show 5+w+i-(w+5) = i by omega] at copyi
  rw [copyi]
  have h : i < (binaryDigits g.natAbs).length := hi
  simp [data,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]

/-- The length condition needed by the loader follows from the usual
inequality on the nonnegative representative of a unit. -/
theorem serialized_width_mono {a b : ℕ} (h : a ≤ b) :
    (binaryDigits a).length ≤ (binaryDigits b).length := by
  have width (n : ℕ) : (binaryDigits n).length = max 1 n.size := by
    by_cases hz : n = 0
    · simp [binaryDigits,hz]
    have hn : 0 < n := Nat.pos_of_ne_zero hz
    rw [binaryDigits,if_neg hz,max_eq_right (Nat.size_pos.mpr hn)]
    apply Nat.le_antisymm
    · by_contra! hg
      have hle : (2:ℕ)^(n.size+1) ≤ 2^(Nat.digits 2 n).length :=
        Nat.pow_le_pow_right (by decide) hg
      have := Nat.base_pow_length_digits_le 2 n (by decide) hz
      have := Nat.lt_size_self n
      rw [pow_succ] at hle
      omega
    · exact Nat.size_le.mpr (Nat.lt_base_pow_length_digits (by decide))
  rw [width,width]
  exact max_le_max le_rfl (Nat.size_le_size h)

end TwoSquaresMachine.BankLayout

namespace TwoSquaresMachine.BankLayout

open ANTLocal.IntRAM Assembly

/-- The actual setup tail establishes the layout needed to execute candidate
on the same finite program. Its modulus word is unchanged, and the generator
word contains the entire original integer magnitude. -/
theorem attempt_generator_then_candidate (g : ℤ) (w : ℕ) (m : Memory)
    (hlo : 2 ≤ w) (hwidth : m width = (w : ℤ))
    (hshort : (binaryDigits g.natAbs).length ≤ w)
    (hheader : m (260+w) = ((binaryDigits g.natAbs).length : ℤ))
    (hbits : ∀ i < (binaryDigits g.natAbs).length,
      m (261+w+i) = ((binaryDigits g.natAbs).getD i 0 : ℤ))
    (hspan : m span = ((2*w+2 : ℕ) : ℤ))
    (hround : m roundLimit = ((2*w+3 : ℕ) : ℤ))
    (hdescriptors : ∀ j < 17, m (modulus+j) = (baseAddress (2*w+2) j : ℕ))
    (hzero : ∀ i < 2*w+2, m (baseAddress (2*w+2) 1+i) = 0)
    (hprod : 0 ≤ m productIndex) (hdiv : 0 ≤ m divisionIndex) :
    let s := 2*w+2
    let u := (binaryDigits g.natAbs).length
    ∃ initialized out ticks,
      run attemptProgram ⟨91,m⟩ (6*u+5) = some ⟨(setup false).length, initialized⟩ ∧
      BlockTime.Layout s initialized ∧ initialized width = (w : ℤ) ∧
      initialized roundLimit = ((s+1 : ℕ) : ℤ) ∧
      wordNat initialized (baseAddress s 1) s = g.natAbs ∧
      (∀ i<s, initialized (baseAddress s 0+i) = m (baseAddress s 0+i)) ∧
      (∀ j < 17, initialized (modulus+j) = (baseAddress s j : ℕ)) ∧
      ticks ≤ 500*(s+1)^3 ∧
      run attemptProgram ⟨91,m⟩ (6*u+5+ticks) =
        some ⟨(setup false).length+candidate.length,out⟩ ∧ BlockTime.Layout s out := by
  let s := 2*w+2
  let u := (binaryDigits g.natAbs).length
  let addr := baseAddress s 1
  obtain ⟨z,runGen,hLane,_,_,_,hGen,frame⟩ :=
    attempt_loads_generator g w m hwidth hshort hheader hbits (hdescriptors 1 (by decide)) hzero
  have large : 64 ≤ baseAddress (2*w+2) 1 := by
    unfold baseAddress
    exact Nat.le_trans (by decide : 64 ≤ 300) (Nat.le_add_right _ _)
  have stable (j : ℕ) (hj : j < 64) (a : j ≠ lane) (b : j ≠ ptr)
      (c : j ≠ inputPtr) (d : j ≠ argumentWidth) :
      z j = m j := frame j a b c d (.inl (hj.trans_le large))
  have desc (j : ℕ) (hj : j < 17) :
      z (modulus+j) = (baseAddress s j : ℕ) := by
    rw [stable]
    · exact hdescriptors j hj
    · change 32+j<64
      omega
    · change 32+j≠13
      omega
    · change 32+j≠19
      omega
    · change 32+j≠20
      omega
    · change 32+j≠4
      omega
  have zSpan : z span = (s : ℤ) :=
    (stable _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hspan
  have zWidth : z width = (w : ℤ) :=
    (stable _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hwidth
  have zRound : z roundLimit = ((s+1 : ℕ) : ℤ) :=
    (stable _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hround
  have proper : BlockTime.Layout s z := by
    refine ⟨zSpan,?_,?_⟩
    · intro b lb ub
      have eq : b = modulus+(b-32) := by change b=32+(b-32); omega
      have h : b-32 < 17 := by omega
      rw [eq,desc _ h]
      exact_mod_cast (show 64 ≤ baseAddress s (b-32) by
        unfold baseAddress
        exact Nat.le_trans (by decide : 64 ≤ 300) (Nat.le_add_right _ _))
    · intro i hi
      rcases hi with rfl|rfl|rfl
      · rwa [stable _ (by decide) (by decide) (by decide) (by decide) (by decide)]
      · rwa [stable _ (by decide) (by decide) (by decide) (by decide) (by decide)]
      · rw [hLane]
        positivity
  have unchangedModulus (i : ℕ) (hi : i < s) : z (baseAddress s 0+i) = m (baseAddress s 0+i) := by
    have separated : baseAddress s 0+i < addr := by
      simpa [addr] using banks_disjoint s 0 1 i 0 (by decide) hi
    have big : 64 ≤ baseAddress s 0+i := by simp [baseAddress]; omega
    apply frame _ _ _ _ _ (.inl separated)
    · change baseAddress s 0+i≠13
      omega
    · change baseAddress s 0+i≠19
      omega
    · change baseAddress s 0+i≠20
      omega
    · change baseAddress s 0+i≠4
      omega
  obtain ⟨t,out,ht,hfinal,hlo'⟩ :=
    (BlockTime.attempt_phase_clocks s w z proper hlo (by dsimp [s]; omega) zWidth zRound).1
  exact ⟨z,out,t,runGen,proper,zWidth,zRound,hGen,unchangedModulus,desc,ht,
    InputRelocation.append_run runGen hfinal,hlo'⟩

end TwoSquaresMachine.BankLayout


namespace TwoSquaresMachine.SetupWords

open ANTLocal.IntRAM Assembly Timing Multiplication BankLayout
open ANTLocal.RandomIntRAM (deterministicCode)

private def setupMachine (random : Bool) : Program :=
  if random then deterministicCode randomizedProgram else attemptProgram
private def setupStart (random : Bool) := if random then 59 else 61

private theorem appendPath {P : Program} {a b c : State} {n k : ℕ}
    (ha : run P a n = some b) (hb : run P b k = some c) : run P a (n+k) = some c := by
  suffices h : ∀ j, run P a (n+j)=run P b j from (h k).trans hb
  intro j
  induction j with
  | zero => exact ha
  | succ j ih => simp [run,ih]

private theorem unit_value (w : ℕ) (m : Memory) (a : ℕ)
    (h : ∀ i < w+1, m (a+i) = if i=0 then 1 else 0) :
    wordValue m a (w+1) = 1 := by
  induction w with
  | zero => simpa [wordValue] using h 0 (by omega)
  | succ w ih =>
    rw [wordValue, h (w+1) (by omega), if_neg (by omega), mul_zero, add_zero]
    exact ih (fun i hi => h i (by omega))

private theorem unitSpec (random : Bool) (s unit : ℕ) (m : Memory) (hs : 0<s) (hi : 64≤unit)
    (hw : m span=(s:ℤ)) (hb : m unitWord=(unit:ℤ)) :
    ∃ u, run (setupMachine random) ⟨(setupStart random),m⟩ (5*s+3) = some ⟨(setupStart random+7),u⟩ ∧
      (∀ i<s, u (unit+i)=if i=0 then 1 else 0) ∧ wordValue u unit s=1 ∧
      (∀ k, k≠lane → k≠ptr → (k<unit ∨ unit+s≤k) → u k=m k) := by
  have loc (i : Fin 6) : (setupMachine random).getD ((setupStart random)+i.val) .halt =
      (deterministicCode ((clearWord unitWord).emit (setupStart random))).getD i.val .halt := by
    cases random <;> fin_cases i <;> rfl
  obtain ⟨v,rv,bv,_,_,zv,fv⟩ := clear_word_run (setupMachine random) (setupStart random) s unit unitWord m
    (by decide) hi hw hb loc
  let u := Function.update v unit 1
  have step1 : step (setupMachine random) ⟨(setupStart random+6),v⟩=some ⟨(setupStart random+7),u⟩ := by
    unfold step
    rw [show (setupMachine random).getD (setupStart random+6) .halt = .arithmetic .add (imm 1) (imm 0) (.indirect unitWord) by cases random <;> rfl]
    simp [IntRAM.read,arithmetic,address,bv,u]
  have ru : run (setupMachine random) ⟨(setupStart random+6),v⟩ 1=some ⟨(setupStart random+7),u⟩ := step1
  have bitsU (i : ℕ) (h : i<s) : u (unit+i)=if i=0 then 1 else 0 := by
    by_cases iz : i=0
    · subst i; simp [u]
    · rw [if_neg iz]
      exact (Function.update_of_ne (by omega : unit+i≠unit) ..).trans (zv i h)
  refine ⟨u,?_,bitsU,?_,?_⟩
  · exact appendPath (n:=5*s+2) (k:=1) rv ru
  · cases s with
    | zero => omega
    | succ n => exact unit_value n u unit bitsU
  · intro k kl kp gap
    have diff : k≠unit := by rcases gap with finer|larger <;> omega
    exact (Function.update_of_ne diff ..).trans (fv k kl kp gap)

/-- The setup stores the entire binary number one in its designated word. All
cells outside that word and the two loop registers keep their original values. -/
theorem attempt_unit_word (s unit : ℕ) (m : Memory) (hs : 0<s) (hi : 64≤unit)
    (hw : m span=(s:ℤ)) (hb : m unitWord=(unit:ℤ)) :
    ∃ u, run attemptProgram ⟨61,m⟩ (5*s+3) = some ⟨68,u⟩ ∧
      (∀ i<s, u (unit+i)=if i=0 then 1 else 0) ∧ wordValue u unit s=1 ∧
      (∀ k, k≠lane → k≠ptr → (k<unit ∨ unit+s≤k) → u k=m k) := by
  exact unitSpec false s unit m hs hi hw hb

end TwoSquaresMachine.SetupWords

namespace TwoSquaresMachine.SetupWords

open ANTLocal.IntRAM Assembly Timing Multiplication BankLayout
open ANTLocal.RandomIntRAM (deterministicCode)

private theorem bounds_of_binary (m : Memory) (a s : ℕ) (h : bits m a s) :
    0 ≤ wordValue m a s ∧ wordValue m a s < 2^s := by
  induction s with
  | zero => simp [wordValue]
  | succ s ih =>
    obtain ⟨lo,hi⟩ := ih (fun i h' => h i (by omega))
    rcases h s (by omega) with e|e <;> simp [wordValue,e,pow_succ] <;> omega

private theorem notwork_large {j : ℕ} (h : 32≤j) : ¬combineWorkRegister j := by
  unfold combineWorkRegister lane ptr xDigit yDigit value carry
  omega

private theorem addr_large (s b : ℕ) : 64 ≤ addressOf s b :=
  (by unfold addressOf; exact Nat.le_trans (by decide : 64≤300) (Nat.le_add_right _ _))

private theorem regs_by_frame {s : ℕ} {m v : Memory} (rm : registers s m)
    (f : ∀ k<64, ¬combineWorkRegister k → v k=m k) : registers s v := by
  refine ⟨(f _ (by decide) (by unfold combineWorkRegister; decide)).trans rm.1,?_⟩
  intro b lb ub
  exact (f b (by omega) (notwork_large lb)).trans (rm.2 b lb ub)

private theorem subtractSpec (random : Bool) (s : ℕ) (m : Memory) (regs : registers s m)
    (mp : bits m (addressOf s modulus) s) (up : bits m (addressOf s unitWord) s)
    (pPos : 0 < wordValue m (addressOf s modulus) s)
    (unit : wordValue m (addressOf s unitWord) s = 1) :
    ∃ t u, 3+13*s≤t ∧ t≤3+15*s ∧ run (setupMachine random) ⟨(setupStart random+7),m⟩ t=some ⟨(setupStart random+24),u⟩ ∧
      registers s u ∧ u carry=0 ∧ bits u (addressOf s pMinusOne) s ∧
      wordValue u (addressOf s pMinusOne) s = wordValue m (addressOf s modulus) s - 1 ∧
      (∀ k, ¬combineWorkRegister k → (k<addressOf s pMinusOne ∨ addressOf s pMinusOne+s≤k) →
        u k=m k) := by
  let a := addressOf s modulus
  let b := addressOf s unitWord
  let d := addressOf s pMinusOne
  have ad := addr_large s pMinusOne
  have loc : Occurs (setupMachine random) (setupStart random+7) (combine true modulus unitWord pMinusOne) := by
    intro i; change Fin 17 at i; cases random <;> fin_cases i <;> rfl
  obtain ⟨t,u,tl,tu,rv,c,bitsU,keep,eq⟩ :=
    combine_run true (setupMachine random) (setupStart random+7) modulus unitWord pMinusOne a b d s m loc
      (by decide) (by decide) (by decide)
      (by change 32<addressOf s pMinusOne; omega)
      (by change 37<addressOf s pMinusOne; omega)
      (by change 36<addressOf s pMinusOne; omega)
      (le_trans (by decide : 32≤64) (addr_large _ _))
      (le_trans (by decide : 32≤64) (addr_large _ _))
      (regs.2 _ (by decide) (by decide)) (regs.2 _ (by decide) (by decide))
      (regs.2 _ (by decide) (by decide)) regs.1
      (.inr (.inl (by dsimp [a,d,addressOf,modulus,pMinusOne]; omega)))
      (.inr (.inr (by dsimp [b,d,addressOf,unitWord,pMinusOne]; omega)))
      mp up
  change wordValue u d s - 2^s*u carry = wordValue m a s-wordValue m b s at eq
  rw [unit] at eq
  have clear : u carry=0 := by
    rcases c with zero|one
    · exact zero
    · have h := (bounds_of_binary u d s bitsU).2
      rw [one,mul_one] at eq
      change 0<wordValue m a s at pPos
      omega
  rw [clear,mul_zero,sub_zero] at eq
  exact ⟨t,u,tl,tu,rv,regs_by_frame regs (fun k hk h => keep k h (.inl (hk.trans_le ad))),
    clear,bitsU,eq,keep⟩

/-- Subtraction at PC 68 produces p-1 in the actual comparison word, with no
borrow, for every positive binary modulus. It preserves every other bank. -/
theorem attempt_subtract_unit (s : ℕ) (m : Memory) (regs : registers s m)
    (mp : bits m (addressOf s modulus) s) (up : bits m (addressOf s unitWord) s)
    (pPos : 0 < wordValue m (addressOf s modulus) s)
    (unit : wordValue m (addressOf s unitWord) s = 1) :
    ∃ t u, 3+13*s≤t ∧ t≤3+15*s ∧ run attemptProgram ⟨68,m⟩ t=some ⟨85,u⟩ ∧
      registers s u ∧ u carry=0 ∧ bits u (addressOf s pMinusOne) s ∧
      wordValue u (addressOf s pMinusOne) s = wordValue m (addressOf s modulus) s - 1 ∧
      (∀ k, ¬combineWorkRegister k → (k<addressOf s pMinusOne ∨ addressOf s pMinusOne+s≤k) →
        u k=m k) := by
  exact subtractSpec false s m regs mp up pPos unit

end TwoSquaresMachine.SetupWords

namespace TwoSquaresMachine.SetupWords

open ANTLocal.IntRAM Assembly Timing Multiplication BankLayout
open ANTLocal.RandomIntRAM (deterministicCode)

def away (s b k : ℕ) := k<addressOf s b ∨ addressOf s b+s≤k

private theorem other_bank {s dst src i : ℕ} (hd : 32≤dst) (hs : 32≤src) (ne : dst≠src)
    (hi : i<s) : away s dst (addressOf s src+i) := by
  unfold away addressOf
  rcases lt_or_gt_of_ne ne with lt|gt
  · right
    have e : (dst-31)*s+s≤(src-31)*s := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  · left
    have e : (src-31)*s+s≤(dst-31)*s := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    omega

private theorem digit_notwork (s b i : ℕ) : ¬combineWorkRegister (addressOf s b+i) :=
  notwork_large (by have := addr_large s b; omega)

private theorem sameValue {s a : ℕ} {u v : Memory} (h : ∀ i<s, u (a+i)=v (a+i)) :
    wordValue u a s=wordValue v a s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [wordValue,wordValue,h s (by omega),ih (fun i hi => h i (by omega))]

private theorem sameBits {s a : ℕ} {u v : Memory} (h : ∀ i<s, u (a+i)=v (a+i))
    (bitsV : bits v a s) : bits u a s := by
  intro i hi; rw [h i hi]; exact bitsV i hi

private theorem frame_side {k : ℕ} (h : ¬combineWorkRegister k) : k≠lane ∧ k≠ptr :=
  ⟨fun a => h (Or.inl a), fun a => h (.inr (.inl a))⟩

private theorem constantsAndLane (random : Bool) (s : ℕ) (m : Memory) (hs : 0<s) (reg : registers s m)
    (bm : bits m (addressOf s modulus) s) (positive : 0 < wordValue m (addressOf s modulus) s) :
    ∃ n out, n ≤ 25*s+8 ∧ run (setupMachine random) ⟨(setupStart random),m⟩ n=some ⟨(setupStart random+30),out⟩ ∧
      out lane=(s:ℤ) ∧ registers s out ∧
      (∀ i<s, out (addressOf s modulus+i)=m (addressOf s modulus+i)) ∧
      (∀ i<s, out (addressOf s unitWord+i)=if i=0 then 1 else 0) ∧
      bits out (addressOf s pMinusOne) s ∧
      wordValue out (addressOf s pMinusOne) s=wordValue m (addressOf s modulus) s-1 ∧
      (∀ i<s, out (addressOf s generator+i)=0) ∧
      (∀ k, ¬combineWorkRegister k → away s unitWord k → away s pMinusOne k → away s generator k →
        out k=m k) := by
  obtain ⟨a,ra,ones,oneval,fa⟩ := unitSpec random s (addressOf s unitWord) m hs (addr_large _ _)
    reg.1 (reg.2 _ (by decide) (by decide))
  have unitFrame (k : ℕ) (safe : ¬combineWorkRegister k) (gap : away s unitWord k) : a k=m k :=
    fa k (frame_side safe).1 (frame_side safe).2 gap
  have areg : registers s a := regs_by_frame reg
    (fun k hk safe => unitFrame k safe (.inl (hk.trans_le (addr_large _ _))))
  have modA (i : ℕ) (hi : i<s) : a (addressOf s modulus+i)=m (addressOf s modulus+i) :=
    unitFrame _ (digit_notwork _ _ _) (other_bank (by decide) (by decide) (by decide) hi)
  have aBits : bits a (addressOf s unitWord) s := by
    intro i hi; rw [ones i hi]; split <;> simp
  obtain ⟨t,b,_,th,rb,breg,_,smallB,minusB,fb⟩ :=
    subtractSpec random s a areg (sameBits modA bm) aBits (by rwa [sameValue modA]) oneval
  have cloc (i : Fin 6) : (setupMachine random).getD ((setupStart random+24)+i.val) .halt =
      (deterministicCode ((clearWord generator).emit (setupStart random+24))).getD i.val .halt := by
    cases random <;> fin_cases i <;> rfl
  obtain ⟨out,rc,_,_,ln,zeros,fc⟩ := clear_word_run (setupMachine random) (setupStart random+24) s (addressOf s generator)
    generator b (by decide) (addr_large _ _) breg.1 (breg.2 _ (by decide) (by decide)) cloc
  have finalFrame (k : ℕ) (safe : ¬combineWorkRegister k) (gap : away s generator k) : out k=b k :=
    fc k (frame_side safe).1 (frame_side safe).2 gap
  have preserve (bank i : ℕ) (lo : 32≤bank) (ne : generator≠bank) (hi : i<s) :
      out (addressOf s bank+i)=b (addressOf s bank+i) :=
    finalFrame _ (digit_notwork _ _ _) (other_bank (by decide) lo ne hi)
  have prev (bank i : ℕ) (lo : 32≤bank) (ne : pMinusOne≠bank) (hi : i<s) :
      b (addressOf s bank+i)=a (addressOf s bank+i) :=
    fb _ (digit_notwork _ _ _) (other_bank (by decide) lo ne hi)
  refine ⟨(5*s+3)+t+(5*s+2),out,by omega,appendPath (appendPath ra rb) rc,ln,
    regs_by_frame breg (fun k hk h => finalFrame k h (.inl (hk.trans_le (addr_large _ _)))),?_,?_,?_,?_,zeros,?_⟩
  · intro i hi
    exact (preserve _ _ (by decide) (by decide) hi).trans ((prev _ _ (by decide) (by decide) hi).trans (modA i hi))
  · intro i hi
    exact (preserve _ _ (by decide) (by decide) hi).trans ((prev _ _ (by decide) (by decide) hi).trans (ones i hi))
  · exact sameBits (fun i hi => preserve _ i (by decide) (by decide) hi) smallB
  · rw [sameValue (fun i hi => preserve pMinusOne i (by decide) (by decide) hi),minusB,sameValue modA]
  · intro k h g1 g2 g3
    exact (finalFrame k h g3).trans ((fb k h g2).trans (unitFrame k h g1))

private theorem constantsSpec (random : Bool) (s : ℕ) (m : Memory) (hs : 0<s) (reg : registers s m)
    (bm : bits m (addressOf s modulus) s) (positive : 0 < wordValue m (addressOf s modulus) s) :
    ∃ n out, n ≤ 25*s+8 ∧ run (setupMachine random) ⟨(setupStart random),m⟩ n=some ⟨(setupStart random+30),out⟩ ∧
      registers s out ∧
      (∀ i<s, out (addressOf s modulus+i)=m (addressOf s modulus+i)) ∧
      (∀ i<s, out (addressOf s unitWord+i)=if i=0 then 1 else 0) ∧
      bits out (addressOf s pMinusOne) s ∧
      wordValue out (addressOf s pMinusOne) s=wordValue m (addressOf s modulus) s-1 ∧
      (∀ i<s, out (addressOf s generator+i)=0) ∧
      (∀ k, ¬combineWorkRegister k → away s unitWord k → away s pMinusOne k → away s generator k →
        out k=m k) := by
  obtain ⟨t,u,b,r,_,after⟩ := constantsAndLane random s m hs reg bm positive
  exact ⟨t,u,b,r,after⟩

/-- The consecutive instructions between the modulus loader and the generator
loader establish the three constants of a trial: the integer one, p-1 and a
zeroed generator bank. A frame covers the serialized input and control registers. -/
theorem attempt_prepare_constants (s : ℕ) (m : Memory) (hs : 0<s) (reg : registers s m)
    (bm : bits m (addressOf s modulus) s) (positive : 0 < wordValue m (addressOf s modulus) s) :
    ∃ n out, n ≤ 25*s+8 ∧ run attemptProgram ⟨61,m⟩ n=some ⟨91,out⟩ ∧
      registers s out ∧
      (∀ i<s, out (addressOf s modulus+i)=m (addressOf s modulus+i)) ∧
      (∀ i<s, out (addressOf s unitWord+i)=if i=0 then 1 else 0) ∧
      bits out (addressOf s pMinusOne) s ∧
      wordValue out (addressOf s pMinusOne) s=wordValue m (addressOf s modulus) s-1 ∧
      (∀ i<s, out (addressOf s generator+i)=0) ∧
      (∀ k, ¬combineWorkRegister k → away s unitWord k → away s pMinusOne k → away s generator k →
        out k=m k) := by
  exact constantsSpec false s m hs reg bm positive

end TwoSquaresMachine.SetupWords

namespace TwoSquaresMachine.SetupWords
open ANTLocal.IntRAM Assembly Timing Multiplication BankLayout
open ANTLocal.RandomIntRAM (deterministicCode)

private theorem address_layout (s j : ℕ) : addressOf s (modulus+j)=baseAddress s j := by
  unfold addressOf baseAddress modulus
  congr 2
  omega

private theorem physical_regs {s : ℕ} {m : Memory} (hw : m span=(s:ℤ))
    (hb : ∀ j<17, m (modulus+j)=(baseAddress s j:ℕ)) : registers s m := by
  refine ⟨hw,?_⟩
  intro b lo hi
  let j := b-32
  have eq : b=modulus+j := by change b=32+(b-32); omega
  rw [eq,address_layout]
  exact hb _ (by dsimp [j]; omega)

private theorem canonical_bit (n i : ℕ) (h : i < (binaryDigits n).length) :
    ((binaryDigits n).getD i 0 : ℤ)=0 ∨ ((binaryDigits n).getD i 0 : ℤ)=1 := by
  have mem : (binaryDigits n).getD i 0 ∈ binaryDigits n := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
    exact List.getElem_mem ..
  by_cases hn : n=0
  · subst n
    have i0 : i=0 := by simpa [binaryDigits] using h
    subst i; norm_num [binaryDigits]
  · have bound := Nat.digits_lt_base (by decide : 1<2)
      (show (binaryDigits n).getD i 0 ∈ Nat.digits 2 n by simpa [binaryDigits,hn] using mem)
    omega

private theorem encode_value {s a : ℕ} (m : Memory) (bm : bits m a s) :
    wordValue m a s=(wordNat m a s:ℤ) := by
  induction s with
  | zero => simp [wordNat,wordValue,Nat.ofDigits]
  | succ s ih =>
    have low := ih (fun i hi => bm i (by omega))
    have pos : 0≤m (a+s) := by rcases bm s (by omega) with e|e <;> omega
    simp only [wordValue,wordNat,List.range_succ,List.map_append,List.map_singleton,
      Nat.ofDigits_append,List.length_map,List.length_range,Nat.ofDigits_cons,Nat.ofDigits_nil,
      mul_zero,add_zero,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Int.toNat_of_nonneg pos]
    rw [low]; rfl

/-- Strengthens the canonical prefix at PC61 by recovering the generator
encoding in the same memory as the loaded binary modulus. -/
theorem attempt_modulus_and_input (p g : ℕ) (hg : g≤p) :
    let w := (binaryDigits p).length
    let s := 2*w+2
    let u := (binaryDigits g).length
    let n := (serialize [(p:ℤ),(g:ℤ)]).length
    ∃ m, run attemptProgram ⟨0,inputMemory [(p:ℤ),(g:ℤ)]⟩
      (4+(5*(n-2)+1)+38+(5*s+2)+(6*w+3))=some ⟨61,m⟩ ∧
      registers s m ∧ m width=(w:ℤ) ∧ m roundLimit=((s+1:ℕ):ℤ) ∧
      bits m (addressOf s modulus) s ∧ wordValue m (addressOf s modulus) s=(p:ℤ) ∧
      m (260+w)=(u:ℤ) ∧ (∀ i<u, m (261+w+i)=((binaryDigits g).getD i 0:ℤ)) := by
  let s := 2*(binaryDigits p).length+2
  let w := (binaryDigits p).length
  let u := (binaryDigits g).length
  let n := (serialize [(p:ℤ),(g:ℤ)]).length
  let a := baseAddress s 0
  have addr : a=300+s := by simp [a,baseAddress]
  have big : 64≤a := by omega
  have short : u≤w := serialized_width_mono hg
  have reach47 := setup_layout attemptProgram 0 false (p:ℤ) (g:ℤ) (by
    have valid (i : Fin 47) : attemptProgram.getD i.val .halt =
        (deterministicCode ((setup false).emit 0)).getD i.val .halt := by fin_cases i <;> rfl
    exact fun j hj => by simpa only [Nat.zero_add] using valid ⟨j,hj⟩)
  change ∃ m, run attemptProgram ⟨0,inputMemory [(p:ℤ),(g:ℤ)]⟩ (4+(5*(n-2)+1)+38)=some ⟨47,m⟩ ∧
      m width=(w:ℤ) ∧ m span=(s:ℤ) ∧ m roundLimit=((s+1:ℕ):ℤ) ∧
      (∀ j<17, m (modulus+j)=(baseAddress s j:ℕ)) ∧
      (∀ j, 2≤j → j<n → m (j+256)=inputMemory [(p:ℤ),(g:ℤ)] j) at reach47
  obtain ⟨m,run47,hw,hs,_,descs,mem⟩ := reach47
  obtain ⟨hd,digits⟩ := relocated_generator (p:ℤ) (g:ℤ) m mem
  have hclear (i : Fin 6) : attemptProgram.getD (47+i.val) .halt =
      (deterministicCode ((clearWord modulus).emit 47)).getD i.val .halt := by fin_cases i <;> rfl
  obtain ⟨v,clear,bv,_,_,_,fv⟩ := clear_word_run attemptProgram 47 s a modulus m
    (by decide) big hs (descs 0 (by decide)) hclear
  have vw : v width=(w:ℤ) := (fv width (by decide) (by decide) (.inl (by change 3<a;omega))).trans hw
  have hload (i : Fin 8) : attemptProgram.getD (53+i.val) .halt =
      (deterministicCode ((blocks [put inputPtr (imm (259 : ℕ)),
        up lane (reg width) (blocks [set modulus lane (ind inputPtr), bump inputPtr])]).emit 53)).getD i.val .halt :=
    by fin_cases i <;> rfl
  have gap : 259+w≤a := by change a=300+(2*w+2) at addr; omega
  obtain ⟨out,load,_,_,_,_,_,fo⟩ := load_word_run attemptProgram 53 w a modulus width 259 v
    (by decide) (by decide) gap (.inl rfl) bv vw hload
  have actual := appendPath (appendPath run47 clear) load
  obtain ⟨cert,old,ww,ss,rr,banks,dat,tail,value⟩ := attempt_loads_modulus (p:ℤ) (g:ℤ)
  have eq : cert=out := by
    have h := Option.some.inj (old.symm.trans actual)
    exact congrArg State.memory h
  subst cert
  have low (k : ℕ) (lo : 64≤k) (hi : k<a) : out k=m k := by
    have nl : k≠lane := by change k≠13; omega
    have np : k≠ptr := by change k≠19; omega
    have ni : k≠inputPtr := by change k≠20; omega
    exact (fo k nl np ni (.inl hi)).trans (fv k nl np (.inl hi))
  have dd : addressOf s modulus=a := address_layout s 0
  change ∀ i < w, out (a+i) = ((binaryDigits p).getD i 0 : ℤ) at dat
  change wordNat out a s = p at value
  have bitsA : bits out a s := by
    intro i hi
    by_cases inWord : i<w
    · rw [dat i inWord]
      exact canonical_bit p i inWord
    · exact Or.inl (tail i (by omega) hi)
  have hdBound : 260+w<a := by change a=300+(2*w+2) at addr; omega
  refine ⟨out,actual,physical_regs ss banks,ww,rr,dd ▸ bitsA,?_,
    (low _ (by omega) hdBound).trans hd,?_⟩
  · rw [dd,encode_value out bitsA,value]
  · intro i hi
    have b : 261+w+i<a := by change a=300+(2*w+2) at addr; omega
    exact (low _ (by omega) b).trans (digits i hi)

end TwoSquaresMachine.SetupWords

namespace TwoSquaresMachine.SetupWords
open ANTLocal.IntRAM Assembly BankLayout InputRelocation
open ANTLocal.RandomIntRAM (deterministicCode)

/-- Outside these cells the backwards copy cannot write even when its source
and destination overlap. -/
private def protectedCell (last k : ℕ) := 2≤k ∧ (k<258 ∨ last+256<k)

private theorem copyCycle_frame {P : Program} {pc last i : ℕ} {m orig v : Memory}
    (fetch : ∀ j : Fin 5, P.getD (pc+j.val) .halt=(instructions pc).getD j.val .halt)
    (lo : 2 ≤ i) (hi : i≤last) (inv : InputRelocation.Invariant orig last i m)
    (r : run P ⟨pc,m⟩ 5=some ⟨pc,v⟩) :
    ∀ k, protectedCell last k → v k=m k := by
  let m1 := Function.update m (i+256) (orig i)
  let m2 := Function.update m1 0 (m1 0 + -1)
  let m3 := Function.update m2 1 (m2 1 + -1)
  have a : run P ⟨pc,m⟩ 1=some ⟨pc+1,m⟩ := by
    change step P ⟨pc,m⟩=_
    unfold step
    rw [show P.getD pc .halt=.branch .lt (reg 1) (imm 2) (pc+5) from fetch 0]
    simp [IntRAM.read,comparison,inv.source];omega
  have b : run P ⟨pc,m⟩ 2=some ⟨pc+2,m1⟩ := by
    apply InputRelocation.next_run a
    unfold step
    rw [show P.getD (pc+1) .halt=.arithmetic .add (ind 1) (imm 0) (.indirect 0) from fetch 1]
    have p : 0≤(i:ℤ)+256 := by omega
    have d : ((i:ℤ)+256).toNat=i+256 := by omega
    simp [m1,IntRAM.read,arithmetic,address,inv.source,inv.dest,p,d,inv.remaining i lo le_rfl,Nat.add_assoc]
  have c : run P ⟨pc,m⟩ 3=some ⟨pc+3,m2⟩ :=
    InputRelocation.next_run b (InputRelocation.addRead (m:=m1) (fetch 2))
  have e : run P ⟨pc,m⟩ 4=some ⟨pc+4,m3⟩ :=
    InputRelocation.next_run c (InputRelocation.addRead (m:=m2) (fetch 3))
  have path : run P ⟨pc,m⟩ 5=some ⟨pc,m3⟩ := by
    apply InputRelocation.next_run e
    unfold step
    rw [show P.getD (pc+4) .halt=.branch .eq (imm 0) (imm 0) pc from fetch 4]
    simp [IntRAM.read,comparison]
  have same : v=m3 := congrArg State.memory (Option.some.inj (r.symm.trans path))
  intro k hk
  obtain ⟨base,gap⟩ := hk
  have ne : k≠i+256 := by rcases gap with h|h <;> omega
  simp [same,m3,m2,m1,Function.update_of_ne (by omega : k≠1),Function.update_of_ne (by omega : k≠0),
    Function.update_of_ne ne]

private theorem copyLoop_frame {P : Program} {pc last : ℕ} {orig m : Memory}
    (fetch : ∀ j : Fin 5, P.getD (pc+j.val) .halt=(instructions pc).getD j.val .halt)
    (hlo : 1≤last) (hs : m 1=(last:ℤ)) (hd : m 0=(last+256:ℕ))
    (keep : ∀ k, 2≤k → m k=orig k) :
    ∃ v, run P ⟨pc,m⟩ (5*(last-1)+1)=some ⟨pc+5,v⟩ ∧
      ∀ k, protectedCell last k → v k=orig k := by
  have partials (j : ℕ) (hj : j≤last-1) : ∃ v, run P ⟨pc,m⟩ (5*j)=some ⟨pc,v⟩ ∧
      InputRelocation.Invariant orig last (last-j) v ∧ ∀ k, protectedCell last k → v k=orig k := by
    induction j with
    | zero =>
      exact ⟨m,rfl,⟨hs,hd,fun k a _ => keep k a,by omega⟩,fun k hk => keep k hk.1⟩
    | succ j ih =>
      obtain ⟨a,ra,inv,frame⟩ := ih (by omega)
      have lower : 2 ≤ last-j := by omega
      obtain ⟨b,rb,inv'⟩ := InputRelocation.cycle fetch lower inv
      have fr := copyCycle_frame fetch lower (Nat.sub_le ..) inv rb
      exact ⟨b,by simpa [Nat.mul_succ] using InputRelocation.append_run ra rb,
        by simpa [Nat.sub_sub] using inv',fun k hk => (fr k hk).trans (frame k hk)⟩
  obtain ⟨out,r,inv,rest⟩ := partials (last-1) le_rfl
  rw [show last-(last-1)=1 by omega] at inv
  have finish : run P ⟨pc,out⟩ 1=some ⟨pc+5,out⟩ := by
    change step P _=_
    unfold step
    rw [show P.getD pc .halt=.branch .lt (reg 1) (imm 2) (pc+5) from fetch 0]
    norm_num [IntRAM.read,comparison,inv.source]
  exact ⟨out,InputRelocation.append_run r finish,rest⟩

/-- Immediately after relocation, both programs preserve all original data
registers below the relocated area and leave every cell beyond it untouched. -/
theorem relocated_frame (P : Program) (pc : ℕ) (random : Bool) (p g : ℤ)
    (loc : ∀ j<displacement random+5, P.getD (pc+j) .halt=(deterministicCode ((setup random).emit pc)).getD j .halt) :
    let args := if random then [p] else [p,g]
    let n := (serialize args).length
    ∃ m, run P ⟨pc,inputMemory args⟩ (displacement random+(5*(n-2)+1))=some ⟨pc+displacement random+5,m⟩ ∧
      ∀ k, 2≤k → (k<258 ∨ n+256≤k) → m k=inputMemory args k := by
  let args := InputRelocation.setupInput random p g
  let n := (serialize args).length
  let last := n-1
  have setupF (i : Fin (displacement random)) : P.getD (pc+i.val) .halt=
      (InputRelocation.initialization random).getD i.val .halt :=
    (loc i.val (by omega)).trans (InputRelocation.init_fetch random pc i)
  obtain ⟨m,r,c,c',keep⟩ := InputRelocation.initializeInput random p g setupF
  have atLoop (i : Fin 5) : P.getD (pc+displacement random+i.val) .halt=
      (instructions (pc+displacement random)).getD i.val .halt := by
    rw [Nat.add_assoc,loc (displacement random+i.val) (by omega),setup_fetch]
  have size : 3≤n := by
    dsimp [n,args];rw [InputRelocation.inputCount];cases random <;> simp
  obtain ⟨v,rv,fr⟩ := copyLoop_frame (orig:=inputMemory args) (last:=last) atLoop (by dsimp [last];omega) c c' keep
  have sub : last-1=n-2 := by dsimp [last];omega
  rw [sub] at rv
  refine ⟨v,InputRelocation.append_run r rv,?_⟩
  intro k hk range
  exact fr k ⟨hk,range.imp_right (fun h => by change n+256≤k at h; dsimp [last];omega)⟩

end TwoSquaresMachine.SetupWords

namespace TwoSquaresMachine.SetupWords
open ANTLocal.IntRAM Assembly Timing Multiplication BankLayout InputRelocation
open ANTLocal.RandomIntRAM (deterministicCode)

/-- Both nested arithmetic counters are legal, and every cell from the first
binary word bank onward is a bit, including unused cells beyond the banks. -/
def safeData (s : ℕ) (m : Memory) : Prop :=
  0≤m productIndex ∧ 0≤m divisionIndex ∧ ∀ k, addressOf s modulus≤k → m k=0 ∨ m k=1

private theorem input_nonneg (args : List ℤ) (k : ℕ) : 0 ≤ inputMemory args k := by
  unfold inputMemory
  by_cases h : k<(serialize args).length
  · rw [←List.getElem_eq_getD (h:=h)]
    have mem := List.getElem_mem (l:=serialize args) h
    generalize (serialize args)[k]=v at mem ⊢
    simp only [serialize,List.mem_cons,List.mem_flatMap] at mem
    rcases mem with rfl|⟨x,_,e⟩
    · positivity
    · simp only [serializeInteger,List.mem_cons,List.mem_map] at e
      rcases e with rfl|rfl|⟨i,_,rfl⟩
      · split <;> norm_num
      · positivity
      · exact Int.ofNat_zero_le i
  · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt h)]

/-- The four outer arithmetic loop counters retain the magnitudes of the
canonical input cells before the first arithmetic loop starts. -/
def entryCounters (s : ℕ) (m : Memory) : Prop :=
  ∀ k, k=exponentIndex ∨ k=iteration ∨ k=productIndex ∨ k=divisionIndex →
    0≤m k ∧ m k ≤ (s+3 : ℕ)

private theorem counter_sizes {k : ℕ}
    (h : k=exponentIndex ∨ k=iteration ∨ k=productIndex ∨ k=divisionIndex) :
    2≤k ∧ k<32 ∧ k≠width ∧ k≠span ∧ k≠roundLimit ∧ ¬combineWorkRegister k ∧
    k≠inputPtr ∧ k≠argumentWidth := by
  rcases h with rfl|rfl|rfl|rfl <;> unfold combineWorkRegister <;> decide

private theorem input_pair_bound (random : Bool) (p g : ℕ) (hg : g≤p) (k : ℕ) :
    inputMemory (if random then [(p:ℤ)] else [p,g]) k ≤ (2*(binaryDigits p).length+5 : ℕ) := by
  let B := 2*(binaryDigits p).length+5
  have piece (z : ℕ) (w : (binaryDigits z).length≤(binaryDigits p).length) (v : ℤ)
      (mem : v∈serializeInteger (z:ℤ)) : v≤(B:ℤ) := by
    simp only [serializeInteger,Int.natAbs_natCast,List.mem_cons,List.mem_map] at mem
    rcases mem with rfl|rfl|⟨i,hi,rfl⟩
    · split <;> dsimp [B] <;> omega
    · dsimp [B];omega
    · have d : i<2 := by
        by_cases zz : z=0
        · simp [zz,binaryDigits] at hi;omega
        · exact Nat.digits_lt_base (by decide : 1<2) (by simpa [binaryDigits,zz] using hi)
      change (i:ℤ)≤(B:ℤ);dsimp [B];omega
  let args : List ℤ := if random then [p] else [p,g]
  change (serialize args).getD k 0≤(B:ℤ)
  by_cases hx : k<(serialize args).length
  · rw [←List.getElem_eq_getD (h:=hx)]
    have mem := List.getElem_mem (l:=serialize args) hx
    generalize (serialize args)[k]=v at mem ⊢
    cases random
    · simp only [args,Bool.false_eq_true,↓reduceIte,serialize,List.length_cons,List.length_nil,List.flatMap_cons,
        List.flatMap_nil,List.append_nil,List.mem_cons,List.mem_append] at mem
      rcases mem with rfl|a|b
      · dsimp [B];omega
      · exact piece p le_rfl _ a
      · exact piece g (serialized_width_mono hg) _ b
    · simp only [args,↓reduceIte,serialize,List.length_cons,List.length_nil,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,List.mem_cons] at mem
      rcases mem with rfl|a
      · dsimp [B];omega
      · exact piece p le_rfl _ a
  · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt hx)]

private theorem startup_data (P : Program) (random : Bool) (p g : ℕ) (hg : g≤p)
    (loc : ∀ j<displacement random+43, P.getD j .halt=(deterministicCode ((setup random).emit 0)).getD j .halt) :
    let args : List ℤ := if random then [p] else [p,g]
    let n := (serialize args).length
    let w := (binaryDigits p).length
    let s := 2*w+2
    ∃ out, run P ⟨0,inputMemory args⟩ (displacement random+(5*(n-2)+1)+38)=
      some ⟨displacement random+43,out⟩ ∧ safeData s out ∧ entryCounters s out := by
  let args : List ℤ := if random then [p] else [p,g]
  let w := (binaryDigits p).length
  let s := 2*w+2
  let n := (serialize args).length
  let pc := displacement random+5
  have first (j : ℕ) (hj : j<displacement random+5) : P.getD (0+j) .halt=
      (deterministicCode ((setup random).emit 0)).getD j .halt := by
    simpa only [Nat.zero_add] using loc j (by omega)
  obtain ⟨m,r,frame⟩ := relocated_frame P 0 random p g first
  obtain ⟨v,rv,_,_,hdr,_⟩ := setup_relocates P 0 random p g first
  have same : v=m := congrArg State.memory (Option.some.inj (rv.symm.trans r))
  subst v
  have loc' : Located P (0+pc) := located_setup random P 0 pc rfl (fun j hj => by
    simpa only [Nat.zero_add] using loc (pc+j) (by dsimp [pc];omega))
  obtain ⟨out,layout,_,_,_,_,pres⟩ := run_layout P (0+pc) w m loc' hdr
  have post (k : ℕ) (hk : 2≤k) (lo : k<258 ∨ n+256≤k)
      (outside : k<modulus ∨ outputBase<k) (hw : k≠width) (hs : k≠span)
      (hl : k≠roundLimit) : out k=inputMemory args k :=
    (pres k hw hs hl outside).trans (frame k hk lo)
  have l1 : out productIndex=inputMemory args productIndex :=
    post _ (by decide) (.inl (by decide)) (.inl (by decide)) (by decide) (by decide) (by decide)
  have l2 : out divisionIndex=inputMemory args divisionIndex :=
    post _ (by decide) (.inl (by decide)) (.inl (by decide)) (by decide) (by decide) (by decide)
  have le : n≤2*w+5 := by
    have len := InputRelocation.inputCount random p g
    change n=if random then w+3 else w+(binaryDigits g).length+5 at len
    have su := serialized_width_mono hg
    split at len <;> dsimp [w] at * <;> omega
  have reach := InputRelocation.append_run r layout
  have sizes : entryCounters s out := by
    intro k hk
    obtain ⟨l,h,ww,ss,rr,_,_,_⟩ := counter_sizes hk
    have eq := post k l (.inl (by omega)) (.inl h) ww ss rr
    rw [eq]
    exact ⟨input_nonneg _ _,input_pair_bound random p g hg k⟩
  refine ⟨out,by simpa only [Nat.zero_add,Nat.add_assoc] using reach,⟨
    by rw [l1];exact input_nonneg _ _,by rw [l2];exact input_nonneg _ _,?_⟩,sizes⟩
  intro k hk
  change 300+(32-31)*s≤k at hk
  have big : n+256≤k := by dsimp [s] at hk; omega
  have keep : out k=inputMemory args k := post _ (by omega) (.inr big) (.inr (by change 48<k;omega))
    (by change k≠3;omega) (by change k≠5;omega) (by change k≠10;omega)
  left
  rw [keep]
  simp [inputMemory,List.getD_eq_getElem?_getD,List.getElem?_eq_none (by change n≤k;omega : (serialize args).length≤k)]

end TwoSquaresMachine.SetupWords

namespace TwoSquaresMachine.SetupWords

open ANTLocal.IntRAM Assembly Timing Multiplication BankLayout

private abbrev initialCode := attemptProgram.take 9
private def cap (n t pc : ℕ) := (if pc≤1 then 1 else 2)*(n+256*t)
private def bounded (n : ℕ) (m : Memory) := ∀ j, (m j).natAbs≤n

private theorem cappedUpdate {m : Memory} {old new : ℕ} (h : bounded old m)
    (grow : old≤new) (dst : ℕ) (v : ℤ) (ok : v.natAbs≤new) :
    bounded new (Function.update m dst v) := by
  intro j
  by_cases eq : j=dst
  · subst j; simpa using ok
  · exact (Function.update_of_ne eq ..) ▸ (h j).trans grow

private theorem width_of_input (p g : ℤ) :
    bounded (serialize [p,g]).length (inputMemory [p,g]) := by
  let n := (serialize [p,g]).length
  have len : n=5+(binaryDigits p.natAbs).length+(binaryDigits g.natAbs).length := by
    simp [n,serialize,serializeInteger]; omega
  have each (z : ℤ) (v : ℤ) (h : v ∈ serializeInteger z) :
      v.natAbs ≤ max 1 (binaryDigits z.natAbs).length := by
    simp only [serializeInteger,List.mem_cons] at h
    rcases h with rfl|rfl|digit
    · split <;> simp
    · simp
    · obtain ⟨a,am,rfl⟩ := List.mem_map.mp digit
      by_cases zz : z.natAbs=0
      · simp [binaryDigits,zz] at am; simp [am]
      · have a2 := Nat.digits_lt_base (by decide : 1<2)
          (show a ∈ Nat.digits 2 z.natAbs by simpa [binaryDigits,zz] using am)
        change a≤max 1 (binaryDigits z.natAbs).length
        omega
  intro j
  by_cases inRange : j<n
  · have gj := List.getElem_mem (l:=serialize [p,g]) inRange
    change ((serialize [p,g]).getD j 0).natAbs≤n
    rw [← List.getElem_eq_getD (h:=inRange)]
    generalize (serialize [p,g])[j]=v at gj ⊢
    change v ∈ (2 : ℤ)::(serializeInteger p ++ (serializeInteger g ++ [])) at gj
    simp only [List.append_nil,List.mem_cons,List.mem_append] at gj
    rcases gj with rfl|p'|g'
    · change 2≤n;omega
    · have := each p v p';omega
    · have := each g v g';omega
  · simp [inputMemory,List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt inRange)]

private theorem step_cap {n t : ℕ} {x y : State} (hx : bounded (cap n t x.pc) x.memory)
    (r : step initialCode x=some y) : bounded (cap n (t+1) y.pc) y.memory := by
  obtain ⟨pc,m⟩ := x
  change bounded (cap n t pc) m at hx
  have small : pc<9 := by
    by_contra! outside
    have size : initialCode.length=9 := by decide
    have miss : initialCode.getD pc .halt=.halt := by
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : initialCode.length≤pc)]
    simp only [step,miss] at r
    cases r
  interval_cases pc
  · have f : initialCode.getD 0 .halt=.arithmetic .add (reg 2) (imm 4) (.direct 0) := rfl
    simp only [step,f] at r
    simp [IntRAM.read,arithmetic,address] at r
    subst y
    apply cappedUpdate hx (by simp [cap] <;> omega)
    exact (Int.natAbs_add_le ..).trans (by simp [cap] at hx ⊢; have := hx 2;omega)
  · have f : initialCode.getD 1 .halt=.arithmetic .add (reg 2) (ind 0) (.direct 1) := rfl
    by_cases pos : 0≤m 0
    · simp only [step,f] at r
      simp [IntRAM.read,arithmetic,address,pos] at r
      subst y
      apply cappedUpdate hx (by simp [cap] <;> omega)
      exact (Int.natAbs_add_le ..).trans (by simp [cap] at hx ⊢; have := hx 2;have := hx (m 0).toNat;omega)
    · simp only [step,f] at r
      simp [IntRAM.read,pos] at r
  · have f : initialCode.getD 2 .halt=.arithmetic .add (reg 1) (imm 4) (.direct 1) := rfl
    simp only [step,f] at r
    simp [IntRAM.read,arithmetic,address] at r
    subst y
    apply cappedUpdate hx (by simp [cap] <;> omega)
    exact (Int.natAbs_add_le ..).trans (by simp [cap] at hx ⊢;have := hx 1;omega)
  · have f : initialCode.getD 3 .halt=.arithmetic .add (reg 1) (imm 256) (.direct 0) := rfl
    simp only [step,f] at r
    simp [IntRAM.read,arithmetic,address] at r
    subst y
    apply cappedUpdate hx (by simp [cap] <;> omega)
    exact (Int.natAbs_add_le ..).trans (by simp [cap] at hx ⊢;have := hx 1;omega)
  · have f : initialCode.getD 4 .halt=.branch .lt (reg 1) (imm 2) 9 := rfl
    simp only [step,f] at r
    simp [IntRAM.read,comparison] at r
    subst y
    intro j;have := hx j;split <;> simp [cap] at * <;> omega
  · have f : initialCode.getD 5 .halt=.arithmetic .add (ind 1) (imm 0) (.indirect 0) := rfl
    by_cases p1 : 0≤m 1 <;> by_cases p0 : 0≤m 0 <;> simp only [step,f] at r <;> simp [IntRAM.read,arithmetic,address,p0,p1] at r
    subst y
    apply cappedUpdate hx (by simp [cap] <;> omega)
    have := hx (m 1).toNat;simp [cap] at *;omega
  · have f : initialCode.getD 6 .halt=.arithmetic .add (reg 0) (imm (-1)) (.direct 0) := rfl
    simp only [step,f] at r
    simp [IntRAM.read,arithmetic,address] at r
    subst y
    apply cappedUpdate hx (by simp [cap] <;> omega)
    have hh := Int.natAbs_add_le (m 0) (-1)
    have := hx 0;simp [cap] at *;omega
  · have f : initialCode.getD 7 .halt=.arithmetic .add (reg 1) (imm (-1)) (.direct 1) := rfl
    simp only [step,f] at r
    simp [IntRAM.read,arithmetic,address] at r
    subst y
    apply cappedUpdate hx (by simp [cap] <;> omega)
    have hh := Int.natAbs_add_le (m 1) (-1)
    have := hx 1;simp [cap] at *;omega
  · have f : initialCode.getD 8 .halt=.branch .eq (imm 0) (imm 0) 4 := rfl
    simp only [step,f] at r
    simp [IntRAM.read,comparison] at r
    subst y
    intro j;have := hx j;simp [cap] at *;omega

end TwoSquaresMachine.SetupWords

namespace TwoSquaresMachine.SetupWords
open ANTLocal.IntRAM Assembly Timing Multiplication BankLayout
open ANTLocal.RandomIntRAM (deterministicCode)

private theorem step_from_take {P : Program} {k : ℕ} {a b : State}
    (h : step (P.take k) a=some b) : step P a=some b := by
  have small : a.pc<k := by
    by_contra! miss
    have none : (P.take k).getD a.pc .halt=.halt := by
      simp [List.getD_eq_getElem?_getD,List.getElem?_take, Nat.not_lt_of_ge miss]
    simp only [step,none] at h
    cases h
  have fetch : (P.take k).getD a.pc .halt=P.getD a.pc .halt := by
    simp only [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt small]
  simpa only [step,fetch] using h

private theorem run_from_take {P : Program} {k : ℕ} {a b : State} {n : ℕ}
    (h : run (P.take k) a n=some b) : run P a n=some b := by
  induction n generalizing b with
  | zero => exact h
  | succ n ih =>
    simp only [run] at h ⊢
    cases mid : run (P.take k) a n with
    | none => simp [mid] at h
    | some v =>
      rw [mid] at h
      rw [ih mid]
      exact step_from_take h

private theorem earlier_state {P : Program} {a b : State} {n k : ℕ}
    (h : run P a (n+k)=some b) : ∃ v, run P a n=some v := by
  induction k generalizing b with
  | zero => exact ⟨b,h⟩
  | succ k ih =>
    rw [Nat.add_succ,run] at h
    cases mid : run P a (n+k) with
    | none => simp [mid] at h
    | some v => exact ih mid

/-- For the actual attempt and every intermediate instruction up to the end
of input relocation, every integer in memory obeys an explicit uniform linear
bound in the serialized input length and the elapsed instruction count. -/
theorem attempt_relocation_store_bound (p g : ℤ) (elapsed : ℕ) (u : State)
    (he : elapsed ≤ 4+(5*((serialize [p,g]).length-2)+1))
    (exec : run attemptProgram ⟨0,inputMemory [p,g]⟩ elapsed=some u) :
    ∀ cell, (u.memory cell).natAbs ≤ 512*((serialize [p,g]).length+elapsed+1) := by
  let n := (serialize [p,g]).length
  have prefixFetch : ∀ j<InputRelocation.displacement false+5,
      initialCode.getD (0+j) .halt=(deterministicCode ((setup false).emit 0)).getD j .halt := by
    have fetch (i : Fin 9) : initialCode.getD i.val .halt =
        (deterministicCode ((setup false).emit 0)).getD i.val .halt := by fin_cases i <;> rfl
    exact fun j hj => by simpa only [Nat.zero_add] using fetch ⟨j,hj⟩
  obtain ⟨final,rend,_⟩ := InputRelocation.setup_relocates initialCode 0 false p g prefixFetch
  change run initialCode ⟨0,inputMemory [p,g]⟩ (4+(5*(n-2)+1))=some ⟨9,final⟩ at rend
  have partialRun : ∃ v, run initialCode ⟨0,inputMemory [p,g]⟩ elapsed=some v := by
    apply earlier_state (k:=(4+(5*(n-2)+1))-elapsed)
    rwa [Nat.add_sub_of_le he]
  obtain ⟨v,rv⟩ := partialRun
  have same : v=u := Option.some.inj ((run_from_take rv).symm.trans exec)
  subst u
  suffices bound : ∀ j z, run initialCode ⟨0,inputMemory [p,g]⟩ j=some z →
      bounded (cap n j z.pc) z.memory by
    intro cell
    have h := bound elapsed v rv cell
    change _ ≤ 512*(n+elapsed+1)
    unfold cap at h
    split at h <;> omega
  intro j
  induction j with
  | zero =>
    intro z hz
    cases hz
    simpa [cap, n] using width_of_input p g
  | succ j ih =>
    intro z hz; rw [run] at hz
    cases mid : run initialCode ⟨0,inputMemory [p,g]⟩ j with
    | none => simp [mid] at hz
    | some v =>
      rw [mid] at hz
      exact step_cap (ih v mid) hz

end TwoSquaresMachine.SetupWords

namespace TwoSquaresMachine.SetupWords
open ANTLocal.IntRAM Assembly Timing Multiplication BankLayout
open ANTLocal.RandomIntRAM (deterministicCode)
private abbrev randomPrefix := (deterministicCode randomizedProgram).take 7
private theorem step_random_cap {n t : ℕ} {x y : State} (hx : bounded (n+256*t) x.memory)
    (r : step randomPrefix x=some y) : bounded (n+256*(t+1)) y.memory := by
  obtain ⟨pc,m⟩ := x
  change bounded (n+256*t) m at hx
  have small : pc<7 := by
    by_contra! outside
    have size : randomPrefix.length=7 := by decide
    have miss : randomPrefix.getD pc .halt=.halt := by
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : randomPrefix.length≤pc)]
    simp only [step,miss] at r
    cases r
  interval_cases pc
  · have f : randomPrefix.getD 0 .halt=.arithmetic .add (reg 2) (imm 2) (.direct 1) := rfl
    simp only [step,f] at r
    simp [IntRAM.read,arithmetic,address] at r
    subst y
    apply cappedUpdate hx (by omega)
    exact (Int.natAbs_add_le ..).trans (by have := hx 2;norm_num;omega)
  · have f : randomPrefix.getD 1 .halt=.arithmetic .add (reg 1) (imm 256) (.direct 0) := rfl
    simp only [step,f] at r
    simp [IntRAM.read,arithmetic,address] at r
    subst y
    apply cappedUpdate hx (by omega)
    exact (Int.natAbs_add_le ..).trans (by have := hx 1;norm_num;omega)
  · have f : randomPrefix.getD 2 .halt=.branch .lt (reg 1) (imm 2) 7 := rfl
    simp only [step,f] at r
    simp [IntRAM.read,comparison] at r
    subst y
    intro j;change (m j).natAbs≤n+256*(t+1);have := hx j;omega
  · have f : randomPrefix.getD 3 .halt=.arithmetic .add (ind 1) (imm 0) (.indirect 0) := rfl
    by_cases p1 : 0≤m 1 <;> by_cases p0 : 0≤m 0 <;> simp only [step,f] at r <;> simp [IntRAM.read,arithmetic,address,p0,p1] at r
    subst y
    apply cappedUpdate hx (by omega)
    have := hx (m 1).toNat;omega
  · have f : randomPrefix.getD 4 .halt=.arithmetic .add (reg 0) (imm (-1)) (.direct 0) := rfl
    simp only [step,f] at r
    simp [IntRAM.read,arithmetic,address] at r
    subst y
    apply cappedUpdate hx (by omega)
    have hh := Int.natAbs_add_le (m 0) (-1)
    have := hx 0;omega
  · have f : randomPrefix.getD 5 .halt=.arithmetic .add (reg 1) (imm (-1)) (.direct 1) := rfl
    simp only [step,f] at r
    simp [IntRAM.read,arithmetic,address] at r
    subst y
    apply cappedUpdate hx (by omega)
    have hh := Int.natAbs_add_le (m 1) (-1)
    have := hx 1;norm_num;omega
  · have f : randomPrefix.getD 6 .halt=.branch .eq (imm 0) (imm 0) 2 := rfl
    simp only [step,f] at r
    simp [IntRAM.read,comparison] at r
    subst y
    intro j;change (m j).natAbs≤n+256*(t+1);have := hx j;omega

/-- For the actual randomized program and every intermediate instruction up to the end
of input relocation, every integer in memory obeys an explicit uniform linear
bound in the serialized input length and the elapsed instruction count. -/
theorem randomized_relocation_store_bound (p : ℕ) (elapsed : ℕ) (u : State)
    (he : elapsed ≤ 2+(5*((serialize [(p:ℤ)]).length-2)+1))
    (exec : run (deterministicCode randomizedProgram) ⟨0,inputMemory [(p:ℤ)]⟩ elapsed=some u) :
    ∀ cell, (u.memory cell).natAbs ≤ 256*((serialize [(p:ℤ)]).length+elapsed+1) := by
  let n := (serialize [(p:ℤ)]).length
  have prefixFetch : ∀ j<InputRelocation.displacement true+5,
      randomPrefix.getD (0+j) .halt=(deterministicCode ((setup true).emit 0)).getD j .halt := by
    have fetch (i : Fin 7) : randomPrefix.getD i.val .halt =
        (deterministicCode ((setup true).emit 0)).getD i.val .halt := by fin_cases i <;> rfl
    exact fun j hj => by simpa only [Nat.zero_add] using fetch ⟨j,hj⟩
  obtain ⟨final,rend,_⟩ := InputRelocation.setup_relocates randomPrefix 0 true p 0 prefixFetch
  change run randomPrefix ⟨0,inputMemory [(p:ℤ)]⟩ (2+(5*(n-2)+1))=some ⟨7,final⟩ at rend
  have partialRun : ∃ v, run randomPrefix ⟨0,inputMemory [(p:ℤ)]⟩ elapsed=some v := by
    apply earlier_state (k:=(2+(5*(n-2)+1))-elapsed)
    rwa [Nat.add_sub_of_le he]
  obtain ⟨v,rv⟩ := partialRun
  have same : v=u := Option.some.inj ((run_from_take rv).symm.trans exec)
  subst u
  suffices bound : ∀ j z, run randomPrefix ⟨0,inputMemory [(p:ℤ)]⟩ j=some z →
      bounded (n+256*j) z.memory by
    intro cell
    have h := bound elapsed v rv cell
    change _ ≤ 256*(n+elapsed+1)
    omega
  intro j
  induction j with
  | zero =>
    intro z hz
    cases hz
    intro k
    have mem := input_pair_bound true p 0 (by omega) k
    have nonneg := input_nonneg [(p:ℤ)] k
    have size : n=3+(binaryDigits p).length := by simp [n,serialize,serializeInteger];omega
    have raw (k : ℕ) : inputMemory [(p:ℤ)] k ≤ (n:ℤ) := by
      unfold inputMemory
      by_cases inside : k<n
      · rw [← List.getElem_eq_getD (h:=inside)]
        have entry:=List.getElem_mem (l:=serialize [(p:ℤ)]) inside
        generalize (serialize [(p:ℤ)])[k]=a at entry ⊢
        simp [serialize,serializeInteger] at entry
        rcases entry with rfl|rfl|rfl|⟨i,hi,rfl⟩
        · omega
        · omega
        · omega
        · have small : i≤1 := by
            by_cases z : p=0
            · simp [z,binaryDigits] at hi;omega
            · have := Nat.digits_lt_base (by decide : 1<2) (by simpa [binaryDigits,z] using hi : i∈Nat.digits 2 p);omega
          omega
      · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (show (serialize [(p:ℤ)]).length≤k by omega)]
    change (inputMemory [(p:ℤ)] k).natAbs≤n+256*0
    have bound := raw k
    omega
  | succ j ih =>
    intro z hz; rw [run] at hz
    cases mid : run randomPrefix ⟨0,inputMemory [(p:ℤ)]⟩ j with
    | none => simp [mid] at hz
    | some v =>
      rw [mid] at hz
      exact step_random_cap (ih v mid) hz

end TwoSquaresMachine.SetupWords

namespace TwoSquaresMachine.SetupWords
open ANTLocal.IntRAM Assembly Timing Multiplication BankLayout InputRelocation
open ANTLocal.RandomIntRAM (deterministicCode)

private theorem one_bound {M : ℕ} {m : Memory} (ok : bounded M m) (i : ℕ) (v : ℤ) (bound : v.natAbs≤M) :
    bounded M (Function.update m i v) := cappedUpdate ok le_rfl i v bound

/-- All 38 descriptor-setup instructions individually preserve this bound.
In particular the products giving the actual bank addresses do not make the
machine store an entire p-sized integer. -/
theorem layout_store_bound (P : Program) (pc w M : ℕ) (m : Memory) (loc : Located P pc)
    (bound : ∀ j, (m j).natAbs≤M) (widthVal : m 258=(w:ℤ))
    (e : ℕ) (v : State) (time : e≤38) (run : IntRAM.run P ⟨pc,m⟩ e=some v) :
    ∀ k, (v.memory k).natAbs ≤ max M (300+17*(2*w+2)) := by
  let s := 2*w+2
  let B := max M (300+17*s)
  have bm : bounded B m := fun k => (bound k).trans (le_max_left ..)
  have norm1 (a : ℕ) (ha : a≤300+17*s) : (a:ℤ).natAbs≤B :=
    ha.trans (le_max_right ..)
  let m1 := Function.update m width (w:ℤ)
  let m2 := Function.update m1 span ((2*w:ℕ):ℤ)
  let m3 := Function.update m2 span (s:ℤ)
  let m4 := Function.update m3 roundLimit ((s+1:ℕ):ℤ)
  have r1 : IntRAM.run P ⟨pc,m⟩ 1=some ⟨pc+1,m1⟩ := by
    change step P ⟨pc,m⟩=some ⟨pc+1,m1⟩
    simpa [m1,widthVal] using InputRelocation.addRead (m:=m) loc.widthOp
  have r2 : IntRAM.run P ⟨pc,m⟩ 2=some ⟨pc+2,m2⟩ := by
    apply InputRelocation.next_run r1
    simpa [m2,m1,Nat.cast_mul,mul_comm] using BankLayout.mulStep (m:=m1) loc.spanScale
  have r3 : IntRAM.run P ⟨pc,m⟩ 3=some ⟨pc+3,m3⟩ := by
    apply InputRelocation.next_run r2
    simpa [m3,m2,s,Nat.cast_add,Nat.cast_mul] using InputRelocation.addRead (m:=m2) loc.spanAdd
  have r4 : IntRAM.run P ⟨pc,m⟩ 4=some ⟨pc+4,m4⟩ := by
    apply InputRelocation.next_run r3
    simpa [m4,m3,Nat.cast_add] using InputRelocation.addRead (m:=m3) loc.limitOp
  have b1 : bounded B m1 := one_bound bm _ _ (norm1 w (by dsimp [s];omega))
  have b2 : bounded B m2 := one_bound b1 _ _ (norm1 _ (by dsimp [s];omega))
  have b3 : bounded B m3 := one_bound b2 _ _ (norm1 _ (by omega))
  have b4 : bounded B m4 := one_bound b3 _ _ (norm1 _ (by omega))
  have select {k} {a : State} (ra : IntRAM.run P ⟨pc,m⟩ k=some a) (h : e=k)
      (ba : bounded B a.memory) : bounded B v.memory := by
    rw [h] at run;exact (Option.some.inj (ra.symm.trans run)) ▸ ba
  by_cases init : e<4
  · interval_cases e
    · exact select rfl rfl bm
    · exact select r1 rfl b1
    · exact select r2 rfl b2
    · exact select r3 rfl b3
  have pair (j : ℕ) (hj : j<17) (a : Memory) (good : bounded B a) (ss : a span=(s:ℤ)) :
      ∃ a1 a2, step P ⟨pc+4+2*j,a⟩=some ⟨pc+4+2*j+1,a1⟩ ∧
        step P ⟨pc+4+2*j+1,a1⟩=some ⟨pc+4+2*j+2,a2⟩ ∧
        bounded B a1 ∧ bounded B a2 ∧ a2 span=(s:ℤ) := by
    let n := s*(j+1)
    let a1 := Function.update a (modulus+j) (n:ℤ)
    let a2 := Function.update a1 (modulus+j) ((n+300:ℕ):ℤ)
    have mul : n≤17*s := by dsimp [n];rw [mul_comm];exact Nat.mul_le_mul_right _ (by omega)
    have ba1 : bounded B a1 := one_bound good _ _ (norm1 _ (by omega))
    have ba2 : bounded B a2 := one_bound ba1 _ _ (norm1 _ (by omega))
    refine ⟨a1,a2,?_,?_,ba1,ba2,?_⟩
    · simpa [a1,n,ss,Nat.cast_mul] using BankLayout.mulStep (m:=a) (loc.bankScale j hj)
    · simpa only [a2,Nat.cast_add,Nat.cast_ofNat,show a1 (modulus+j)=(n:ℤ) from Function.update_self ..]
        using InputRelocation.addRead (m:=a1) (loc.bankAdd j hj)
    · simp [a1,a2,Function.update_of_ne (show span≠modulus+j by change 5≠32+j;omega),ss]
  have completed (j : ℕ) (hj : j≤17) : ∃ a, IntRAM.run P ⟨pc,m⟩ (4+2*j)=some ⟨pc+4+2*j,a⟩ ∧
      bounded B a ∧ a span=(s:ℤ) := by
    induction j with
    | zero => exact ⟨m4,r4,b4,by simp [m4,m3,span,roundLimit]⟩
    | succ j ih =>
      obtain ⟨a,ra,ba,ss⟩ := ih (by omega)
      obtain ⟨a1,a2,ra1,ra2,_,ba2,ss2⟩ := pair j (by omega) a ba ss
      refine ⟨a2,?_,ba2,ss2⟩
      simpa [Nat.mul_succ,Nat.add_assoc] using InputRelocation.next_run (InputRelocation.next_run ra ra1) ra2
  let j := (e-4)/2
  have jmax : j≤17 := by dsimp [j];omega
  obtain ⟨a,ra,ba,ss⟩ := completed j jmax
  by_cases even : e=4+2*j
  · exact select ra even ba
  · have odd : e=4+2*j+1 := by dsimp [j] at *;omega
    obtain ⟨a1,_,ra1,_,ba1,_,_⟩ := pair j (by omega) a ba ss
    exact select (InputRelocation.next_run ra ra1) odd ba1

end TwoSquaresMachine.SetupWords

namespace TwoSquaresMachine.SetupWords
open ANTLocal.IntRAM Assembly BankLayout
open ANTLocal.RandomIntRAM (deterministicCode)
private structure ClearObserved (orig : Memory) (s addr bank j : ℕ) (m : Memory) : Prop where
  hslot : m bank = (addr : ℤ)
  hspan : m span = (s : ℤ)
  hlane : m lane = (j : ℤ)
  zeroed : ∀ i < j, m (addr+i) = 0
  keep : ∀ k, k ≠ lane → k ≠ ptr → (k < addr ∨ addr+j ≤ k) → m k = orig k
  last : 0<j → m ptr=((addr+(j-1):ℕ):ℤ)
  boundedAt : ∀ B, bounded B orig → addr+s≤B → bounded B m

private theorem clearObservedCycle {P : Program} {pc bank addr s j : ℕ} {orig m : Memory}
    (loc : ∀ i : Fin 6, P.getD (pc+i.val) .halt = (clearCode pc bank).getD i.val .halt)
    (hb : 32 ≤ bank ∧ bank ≤ 48) (ha : 64 ≤ addr) (hj : j < s)
    (h : ClearObserved orig s addr bank j m) :
    ∃ m', run P ⟨pc+1,m⟩ 5 = some ⟨pc+1,m'⟩ ∧ ClearObserved orig s addr bank (j+1) m' ∧
      ∀ B, bounded B orig → addr+s≤B → ∀ k≤5, ∀ v, run P ⟨pc+1,m⟩ k=some v → bounded B v.memory := by
  let a := addr+j
  let m1 := Function.update m ptr (a : ℤ)
  let m2 := Function.update m1 a 0
  let m3 := Function.update m2 lane ((j+1 : ℕ) : ℤ)
  have r0 : run P ⟨pc+1,m⟩ 0 = some ⟨pc+1,m⟩ := rfl
  have r1 : run P ⟨pc+1,m⟩ 1 = some ⟨pc+2,m⟩ := by
    apply execNext r0
    unfold step
    rw [show P.getD (pc+1) .halt = .branch .ge (reg lane) (reg span) (pc+6) from loc 1]
    simp [IntRAM.read,comparison,h.hlane,h.hspan,hj.not_ge]
  have r2 : run P ⟨pc+1,m⟩ 2 = some ⟨pc+3,m1⟩ := by
    apply execNext r1
    unfold step
    rw [show P.getD (pc+2) .halt = .arithmetic .add (reg bank) (reg lane) (.direct ptr) from loc 2]
    simp [IntRAM.read,arithmetic,address,h.hslot,h.hlane,m1,a,Nat.cast_add]
  have r3 : run P ⟨pc+1,m⟩ 3 = some ⟨pc+4,m2⟩ := by
    apply execNext r2
    unfold step
    rw [show P.getD (pc+3) .halt = .arithmetic .add (imm 0) (imm 0) (.indirect ptr) from loc 3]
    simp [IntRAM.read,arithmetic,address,m2,m1]
  have r4 : run P ⟨pc+1,m⟩ 4 = some ⟨pc+5,m3⟩ := by
    apply execNext r3
    have he : m2 lane = (j : ℤ) := by
      simp (disch := omega) [m2,m1,a,lane,ptr,Function.update_apply,h.hlane]
    simpa [m3,he,Nat.cast_add] using
      (addStep (m := m2) (show P.getD (pc+4) .halt =
        .arithmetic .add (reg lane) (imm 1) (.direct lane) from loc 4))
  have r5 : run P ⟨pc+1,m⟩ 5 = some ⟨pc+1,m3⟩ := by
    apply execNext r4
    unfold step
    rw [show P.getD (pc+5) .halt = .branch .eq (imm 0) (imm 0) (pc+1) from loc 5]
    simp [IntRAM.read,comparison]
  have bounds (B : ℕ) (bm : bounded B orig) (hd : addr+s≤B) :
      bounded B m ∧ bounded B m1 ∧ bounded B m2 ∧ bounded B m3 := by
    have b0 := h.boundedAt B bm hd
    have b1 : bounded B m1 := cappedUpdate b0 le_rfl _ _ (by change addr+j ≤ B;omega)
    have b2 : bounded B m2 := cappedUpdate b1 le_rfl _ _ (by simp)
    exact ⟨b0,b1,b2,cappedUpdate b2 le_rfl _ _ (by change j+1≤B;omega)⟩
  refine ⟨m3,r5,⟨?_,?_,by simp [m3],?_,?_,?_,?_⟩,?_⟩
  · simpa (disch := omega) [m3,m2,m1,a,lane,ptr,Function.update_apply] using h.hslot
  · simpa (disch := omega) [m3,m2,m1,a,lane,ptr,span,Function.update_apply] using h.hspan
  · intro i hi
    by_cases he : i = j
    · subst i
      simp (disch := omega) [m3,m2,a,lane,Function.update_apply]
    · simpa (disch := omega) [m3,m2,m1,a,lane,ptr,Function.update_apply,
        show addr+i ≠ addr+j by omega] using h.zeroed i (by omega)
  · intro k hk hl hh
    have hn : k ≠ a := by dsimp [a]; omega
    simpa [m3,m2,m1,Function.update_apply,hn,hk,hl] using h.keep k hk hl (by omega)
  · intro _; simp (disch := omega) [m3,m2,m1,a,lane,ptr]
  · exact fun B bm hd => (bounds B bm hd).2.2.2
  · intro B bm hd k hk v r
    obtain ⟨b0,b1,b2,b3⟩ := bounds B bm hd
    interval_cases k
    all_goals first | exact Option.some.inj (r0.symm.trans r) ▸ b0 | exact Option.some.inj (r1.symm.trans r) ▸ b0 |
      exact Option.some.inj (r2.symm.trans r) ▸ b1 | exact Option.some.inj (r3.symm.trans r) ▸ b2 |
      exact Option.some.inj (r4.symm.trans r) ▸ b3 | exact Option.some.inj (r5.symm.trans r) ▸ b3

theorem clear_word_with_bound (P : Program) (pc s addr bank : ℕ) (orig : Memory)
    (hb : 32 ≤ bank ∧ bank ≤ 48) (ha : 64 ≤ addr)
    (hw : orig span = (s : ℤ)) (hbank : orig bank = (addr : ℤ))
    (loc : ∀ i : Fin 6, P.getD (pc+i.val) .halt =
      (deterministicCode ((clearWord bank).emit pc)).getD i.val .halt) :
    ∃ out, run P ⟨pc,orig⟩ (5*s+2) = some ⟨pc+6,out⟩ ∧
      out bank = (addr : ℤ) ∧ out span = (s : ℤ) ∧ out lane = (s : ℤ) ∧
      (∀ i < s, out (addr+i) = 0) ∧
      (0<s → out ptr=((addr+(s-1):ℕ):ℤ)) ∧
      (∀ B, (∀ k, (orig k).natAbs≤B) → addr+s≤B → ∀ e≤5*s+2, ∀ v, run P ⟨pc,orig⟩ e=some v → ∀ k, (v.memory k).natAbs≤B) ∧
      ∀ k, k ≠ lane → k ≠ ptr → (k < addr ∨ addr+s ≤ k) → out k = orig k := by
  have fetch (i : Fin 6) := loc i
  simp only [clearCode_eq] at fetch
  have init : run P ⟨pc,orig⟩ 1 = some ⟨pc+1,Function.update orig lane 0⟩ := by
    apply execNext (n := 0) (t := ⟨pc,orig⟩) rfl
    unfold step
    rw [show P.getD pc .halt = .arithmetic .add (imm 0) (imm 0) (.direct lane) from fetch 0]
    rfl
  have progress (j : ℕ) (hj : j ≤ s) :
      ∃ out, run P ⟨pc,orig⟩ (1+5*j) = some ⟨pc+1,out⟩ ∧ ClearObserved orig s addr bank j out := by
    induction j with
    | zero =>
      refine ⟨_,by simpa using init,?_,?_,by simp,by omega,?_,by omega,?_⟩
      · simpa (disch := omega) [lane,Function.update_apply] using hbank
      · simp [span,lane,hw]
      · intro k hk
        simp [Function.update_apply,hk]
      · intro B bm _;exact cappedUpdate bm le_rfl _ _ (by simp)
    | succ j ih =>
      obtain ⟨m,hr,hm⟩ := ih (by omega)
      obtain ⟨m',hr',hm',_⟩ := clearObservedCycle fetch hb ha (by omega) hm
      exact ⟨m',by simpa [Nat.mul_succ,Nat.add_assoc] using InputRelocation.append_run hr hr',hm'⟩
  obtain ⟨out,hr,hout⟩ := progress s le_rfl
  have exit : step P ⟨pc+1,out⟩ = some ⟨pc+6,out⟩ := by
    unfold step
    rw [show P.getD (pc+1) .halt = .branch .ge (reg lane) (reg span) (pc+6) from fetch 1]
    simp [IntRAM.read,comparison,hout.hlane,hout.hspan]
  have finished : run P ⟨pc,orig⟩ (5*s+2)=some ⟨pc+6,out⟩ := by
    rw [show 5*s+2=(1+5*s)+1 by omega];exact execNext hr exit
  refine ⟨out,finished,hout.hslot,hout.hspan,hout.hlane,hout.zeroed,hout.last,?_,hout.keep⟩
  intro B bm hd e he v rv
  by_cases zz : e=0
  · subst e; cases rv;exact bm
  by_cases ending : 1+5*s≤e
  · have ep : e=1+5*s ∨ e=5*s+2 := by omega
    rcases ep with eq|eq <;> rw [eq] at rv
    · exact Option.some.inj (hr.symm.trans rv) ▸ hout.boundedAt B bm hd
    · exact Option.some.inj (finished.symm.trans rv) ▸ hout.boundedAt B bm hd
  let j := (e-1)/5
  let k := (e-1)%5
  have js : j<s := by dsimp [j];omega
  have kk : k≤5 := by dsimp [k];omega
  have count : e=(1+5*j)+k := by dsimp [j,k];omega
  obtain ⟨m,rm,hm⟩ := progress j (by omega)
  obtain ⟨m',next,_,each⟩ := clearObservedCycle fetch hb ha js hm
  obtain ⟨x,part⟩ := earlier_state (P:=P) (a:=⟨pc+1,m⟩) (n:=k) (k:=5-k)
    (by simpa only [Nat.add_sub_of_le kk] using next)
  rw [count] at rv
  exact Option.some.inj ((InputRelocation.append_run rm part).symm.trans rv) ▸ each B bm hd k kk x part

end TwoSquaresMachine.SetupWords

namespace TwoSquaresMachine.SetupWords
open ANTLocal.IntRAM Assembly BankLayout
open ANTLocal.RandomIntRAM (deterministicCode)
private structure LoadObserved (orig : Memory) (w dst bank header src j : ℕ)
    (m : Memory) : Prop where
  hbank : m bank = (dst : ℤ)
  hwidth : m header = (w : ℤ)
  hlane : m lane = (j : ℤ)
  hin : m inputPtr = (src+j : ℕ)
  copied : ∀ i < j, m (dst+i) = orig (src+i)
  keep : ∀ k, k ≠ lane → k ≠ ptr → k ≠ inputPtr →
    (k < dst ∨ dst+j ≤ k) → m k = orig k
  last : 0<j → m ptr=((dst+(j-1):ℕ):ℤ)
  boundedAt : ∀ B, bounded B orig → dst+w≤B → bounded B m

private theorem loadObservedCycle {P : Program} {pc w dst bank header src j : ℕ} {orig m : Memory}
    (loc : ∀ (i : Fin 8), (0 < i.val) → P.getD (pc+i.val) .halt = (loadCode pc bank header src).getD i.val .halt)
    (hb : 32 ≤ bank ∧ bank ≤ 48) (hs : 64 ≤ src) (hd : src+w ≤ dst)
    (hh : header = width ∨ header = argumentWidth) (hj : j < w)
    (h : LoadObserved orig w dst bank header src j m) :
    ∃ m', run P ⟨pc+2,m⟩ 6 = some ⟨pc+2,m'⟩ ∧
      LoadObserved orig w dst bank header src (j+1) m' ∧
      ∀ B, bounded B orig → dst+w≤B → ∀ k≤6, ∀ v, run P ⟨pc+2,m⟩ k=some v → bounded B v.memory := by
  let a := dst+j
  let b := src+j
  let m1 := Function.update m ptr (a : ℤ)
  let m2 := Function.update m1 a (orig b)
  let m3 := Function.update m2 inputPtr ((src+(j+1) : ℕ) : ℤ)
  let m4 := Function.update m3 lane ((j+1 : ℕ) : ℤ)
  have hn : header = 3 ∨ header = 4 := hh
  have t0 : run P ⟨pc+2,m⟩ 0 = some ⟨pc+2,m⟩ := rfl
  have t1 : run P ⟨pc+2,m⟩ 1 = some ⟨pc+3,m⟩ := by
    apply execNext t0
    unfold step
    rw [show P.getD (pc+2) .halt = .branch .ge (reg lane) (reg header) (pc+8) from loc 2 (by decide)]
    simp [IntRAM.read,comparison,h.hlane,h.hwidth,hj.not_ge]
  have t2 : run P ⟨pc+2,m⟩ 2 = some ⟨pc+4,m1⟩ := by
    apply execNext t1
    unfold step
    rw [show P.getD (pc+3) .halt = .arithmetic .add (reg bank) (reg lane) (.direct ptr) from loc 3 (by decide)]
    simp [IntRAM.read,arithmetic,address,h.hbank,h.hlane,m1,a,Nat.cast_add]
  have t3 : run P ⟨pc+2,m⟩ 3 = some ⟨pc+5,m2⟩ := by
    apply execNext t2
    unfold step
    rw [show P.getD (pc+4) .halt = .arithmetic .add (ind inputPtr) (imm 0) (.indirect ptr) from loc 4 (by decide)]
    have he : m1 inputPtr = (b : ℤ) := by simpa [m1,inputPtr,ptr,b] using h.hin
    have hbEq : m1 b = orig b := by
      simp (disch := omega) [m1,b,ptr,Function.update_apply]
      exact h.keep b (by change src+j ≠ 13; omega) (by change src+j ≠ 19; omega)
        (by change src+j ≠ 20; omega) (.inl (by dsimp [b]; omega))
    simp [IntRAM.read,arithmetic,address,m2,he,hbEq,
      show m1 ptr = (a : ℤ) by simp [m1]]
  have t4 : run P ⟨pc+2,m⟩ 4 = some ⟨pc+6,m3⟩ := by
    apply execNext t3
    have he : m2 inputPtr = (b : ℤ) := by
      simpa (disch := omega) [m2,m1,a,b,inputPtr,ptr,Function.update_apply] using h.hin
    simpa [m3,he,b,Nat.cast_add,add_assoc] using
      (addStep (m := m2) (show P.getD (pc+5) .halt =
        .arithmetic .add (reg inputPtr) (imm 1) (.direct inputPtr) from loc 5 (by decide)))
  have t5 : run P ⟨pc+2,m⟩ 5 = some ⟨pc+7,m4⟩ := by
    apply execNext t4
    have he : m3 lane = (j : ℤ) := by
      simpa (disch := omega) [m3,m2,m1,a,inputPtr,lane,ptr,Function.update_apply] using h.hlane
    simpa [m4,he,Nat.cast_add] using
      (addStep (m := m3) (show P.getD (pc+6) .halt =
        .arithmetic .add (reg lane) (imm 1) (.direct lane) from loc 6 (by decide)))
  have t6 : run P ⟨pc+2,m⟩ 6 = some ⟨pc+2,m4⟩ := by
    apply execNext t5
    unfold step
    rw [show P.getD (pc+7) .halt = .branch .eq (imm 0) (imm 0) (pc+2) from loc 7 (by decide)]
    simp [IntRAM.read,comparison]
  have bounds (B : ℕ) (bm : bounded B orig) (dstB : dst+w≤B) :
      bounded B m ∧ bounded B m1 ∧ bounded B m2 ∧ bounded B m3 ∧ bounded B m4 := by
    have b0 := h.boundedAt B bm dstB
    have b1 : bounded B m1 := cappedUpdate b0 le_rfl _ _ (by change dst+j≤B;omega)
    have b2 : bounded B m2 := cappedUpdate b1 le_rfl _ _ (bm b)
    have b3 : bounded B m3 := cappedUpdate b2 le_rfl _ _ (by change src+(j+1)≤B;omega)
    exact ⟨b0,b1,b2,b3,cappedUpdate b3 le_rfl _ _ (by change j+1≤B;omega)⟩
  refine ⟨m4,t6,⟨?_,?_,by simp [m4],by simp [m4,m3,lane,inputPtr],?_,?_,?_,?_⟩,?_⟩
  · simpa (disch := omega) [m4,m3,m2,m1,a,lane,ptr,inputPtr,Function.update_apply] using h.hbank
  · simpa (disch := omega) [m4,m3,m2,m1,a,lane,ptr,inputPtr,Function.update_apply] using h.hwidth
  · intro i hi
    by_cases he : i = j
    · subst i
      simp (disch := omega) [m4,m3,m2,a,b,lane,inputPtr,Function.update_apply]
    · simpa (disch := omega) [m4,m3,m2,m1,a,lane,ptr,inputPtr,Function.update_apply,
        show dst+i ≠ dst+j by omega] using h.copied i (by omega)
  · intro k hk hl hp hk'
    have hneq : k ≠ a := by dsimp [a]; omega
    simpa [m4,m3,m2,m1,Function.update_apply,hneq,hk,hl,hp] using h.keep k hk hl hp (by omega)
  · intro _; simp (disch := omega) [m4,m3,m2,m1,a,inputPtr,lane,ptr]
  · exact fun B bm hd => (bounds B bm hd).2.2.2.2
  · intro B bm bd k hk v r
    obtain ⟨b0,b1,b2,b3,b4⟩ := bounds B bm bd
    interval_cases k
    all_goals first | exact Option.some.inj (t0.symm.trans r) ▸ b0 | exact Option.some.inj (t1.symm.trans r) ▸ b0 |
      exact Option.some.inj (t2.symm.trans r) ▸ b1 | exact Option.some.inj (t3.symm.trans r) ▸ b2 |
      exact Option.some.inj (t4.symm.trans r) ▸ b3 | exact Option.some.inj (t5.symm.trans r) ▸ b4 |
      exact Option.some.inj (t6.symm.trans r) ▸ b4

private theorem loadObservedFrom (P : Program) (pc w dst bank header src : ℕ) (orig : Memory)
    (hb : 32 ≤ bank ∧ bank ≤ 48) (hs : 64 ≤ src) (hd : src+w ≤ dst)
    (hh : header = width ∨ header = argumentWidth)
    (hbank : orig bank = (dst : ℤ)) (hwidth : orig header = (w : ℤ))
    (fetch : ∀ (i : Fin 8), (0 < i.val) → P.getD (pc+i.val) .halt = (loadCode pc bank header src).getD i.val .halt)
    (hfirst : run P ⟨pc,orig⟩ 1=some ⟨pc+1,Function.update orig inputPtr (src:ℤ)⟩) :
    ∃ out, run P ⟨pc,orig⟩ (6*w+3) = some ⟨pc+8,out⟩ ∧
      out bank = (dst : ℤ) ∧ out header = (w : ℤ) ∧
      out lane = (w : ℤ) ∧ out inputPtr = (src+w : ℕ) ∧
      (∀ i < w, out (dst+i) = orig (src+i)) ∧
      (0<w → out ptr=((dst+(w-1):ℕ):ℤ)) ∧
      (∀ B, bounded B orig → dst+w≤B → ∀ e≤6*w+3, ∀ v, run P ⟨pc,orig⟩ e=some v → bounded B v.memory) ∧
      ∀ k, k ≠ lane → k ≠ ptr → k ≠ inputPtr →
        (k < dst ∨ dst+w ≤ k) → out k = orig k := by
  let m1 := Function.update orig inputPtr (src : ℤ)
  let m2 := Function.update m1 lane 0
  have hn : header = 3 ∨ header = 4 := hh
  have one : run P ⟨pc,orig⟩ 1=some ⟨pc+1,m1⟩ := hfirst
  have two : run P ⟨pc,orig⟩ 2 = some ⟨pc+2,m2⟩ := by
    apply execNext one
    unfold step
    rw [show P.getD (pc+1) .halt = .arithmetic .add (imm 0) (imm 0) (.direct lane) from fetch 1 (by decide)]
    rfl
  have progress (j : ℕ) (hj : j ≤ w) :
      ∃ out, run P ⟨pc,orig⟩ (2+6*j) = some ⟨pc+2,out⟩ ∧
        LoadObserved orig w dst bank header src j out := by
    induction j with
    | zero =>
      refine ⟨m2, by simpa using two, ?_, ?_, by simp [m2],
        by simp [m2,m1,lane,inputPtr], by omega, ?_,by omega,?_⟩
      · simpa (disch := omega) [m2,m1,lane,inputPtr,Function.update_apply] using hbank
      · simpa (disch := omega) [m2,m1,lane,inputPtr,Function.update_apply] using hwidth
      · intro k hk _ hki
        simp [m2,m1,Function.update_apply,hk,hki]
      · intro B bm bd
        have b1 : bounded B m1 := cappedUpdate bm le_rfl _ _ (by change src≤B;omega)
        exact cappedUpdate b1 le_rfl _ _ (by simp)
    | succ j ih =>
      obtain ⟨m,hr,hm⟩ := ih (by omega)
      obtain ⟨m',hr',hm',_⟩ := loadObservedCycle fetch hb hs hd hh (by omega) hm
      exact ⟨m',by simpa [Nat.mul_succ,Nat.add_assoc] using InputRelocation.append_run hr hr',hm'⟩
  obtain ⟨out,hr,hout⟩ := progress w le_rfl
  have exit : step P ⟨pc+2,out⟩ = some ⟨pc+8,out⟩ := by
    unfold step
    rw [show P.getD (pc+2) .halt = .branch .ge (reg lane) (reg header) (pc+8) from fetch 2 (by decide)]
    simp [IntRAM.read,comparison,hout.hlane,hout.hwidth]
  have finished : run P ⟨pc,orig⟩ (6*w+3)=some ⟨pc+8,out⟩ := by
    rw [show 6*w+3=(2+6*w)+1 by omega];exact execNext hr exit
  refine ⟨out,finished,hout.hbank,hout.hwidth,hout.hlane,hout.hin,hout.copied,hout.last,?_,hout.keep⟩
  intro B bm bd e he v rv
  by_cases early : e<2
  · interval_cases e
    · cases rv; exact bm
    · exact Option.some.inj (one.symm.trans rv) ▸ cappedUpdate bm le_rfl _ _ (by change src≤B;omega)
  by_cases ending : 2+6*w≤e
  · have ep : e=2+6*w ∨ e=6*w+3 := by omega
    rcases ep with eq|eq <;> rw [eq] at rv
    · exact Option.some.inj (hr.symm.trans rv) ▸ hout.boundedAt B bm bd
    · exact Option.some.inj (finished.symm.trans rv) ▸ hout.boundedAt B bm bd
  let j := (e-2)/6
  let k := (e-2)%6
  have js : j<w := by dsimp [j];omega
  have kk : k≤6 := by dsimp [k];omega
  have count : e=(2+6*j)+k := by dsimp [j,k];omega
  obtain ⟨m,rm,hm⟩ := progress j (by omega)
  obtain ⟨m',next,_,each⟩ := loadObservedCycle fetch hb hs hd hh js hm
  obtain ⟨x,part⟩ := earlier_state (P:=P) (a:=⟨pc+2,m⟩) (n:=k) (k:=6-k)
    (by simpa only [Nat.add_sub_of_le kk] using next)
  rw [count] at rv
  exact Option.some.inj ((InputRelocation.append_run rm part).symm.trans rv) ▸ each B bm bd k kk x part

theorem load_word_with_bound (P : Program) (pc w dst bank header src : ℕ) (orig : Memory)
    (hb : 32 ≤ bank ∧ bank ≤ 48) (hs : 64 ≤ src) (hd : src+w ≤ dst)
    (hh : header = width ∨ header = argumentWidth)
    (hbank : orig bank = (dst : ℤ)) (hwidth : orig header = (w : ℤ))
    (loc : ∀ i : Fin 8, P.getD (pc+i.val) .halt =
      (deterministicCode ((blocks [put inputPtr (imm (src : ℕ)),
        up lane (reg header) (blocks [set bank lane (ind inputPtr), bump inputPtr])]).emit pc)).getD i.val .halt) :
    ∃ out, run P ⟨pc,orig⟩ (6*w+3) = some ⟨pc+8,out⟩ ∧
      out bank = (dst : ℤ) ∧ out header = (w : ℤ) ∧
      out lane = (w : ℤ) ∧ out inputPtr = (src+w : ℕ) ∧
      (∀ i < w, out (dst+i) = orig (src+i)) ∧
      (0<w → out ptr=((dst+(w-1):ℕ):ℤ)) ∧
      (∀ B, (∀ k, (orig k).natAbs≤B) → dst+w≤B → ∀ e≤6*w+3, ∀ v, run P ⟨pc,orig⟩ e=some v → ∀ k, (v.memory k).natAbs≤B) ∧
      ∀ k, k ≠ lane → k ≠ ptr → k ≠ inputPtr →
        (k < dst ∨ dst+w ≤ k) → out k = orig k := by
  have fetch (i : Fin 8) := loc i
  simp only [loadCode_eq] at fetch
  let m1 := Function.update orig inputPtr (src : ℤ)
  let m2 := Function.update m1 lane 0
  have hn : header = 3 ∨ header = 4 := hh
  have one : run P ⟨pc,orig⟩ 1 = some ⟨pc+1,m1⟩ := by
    apply execNext (n := 0) (t := ⟨pc,orig⟩) rfl
    unfold step
    rw [show P.getD pc .halt = .arithmetic .add (imm (src : ℕ)) (imm 0) (.direct inputPtr) from fetch 0]
    simp [IntRAM.read,arithmetic,address,m1]
  exact loadObservedFrom P pc w dst bank header src orig hb hs hd hh hbank hwidth (fun i _ => fetch i) one

theorem load_advance_with_bound (P : Program) (pc w dst bank header src : ℕ) (orig : Memory)
    (hb : 32 ≤ bank ∧ bank ≤ 48) (hs : 64 ≤ src) (hd : src+w ≤ dst)
    (hh : header = width ∨ header = argumentWidth)
    (hbank : orig bank = (dst : ℤ)) (hwidth : orig header = (w : ℤ))
    (hsrc : orig inputPtr + 1 = (src : ℤ))
    (loc : ∀ i : Fin 8, P.getD (pc+i.val) .halt =
      (deterministicCode ((blocks [bump inputPtr,
        up lane (reg header) (blocks [set bank lane (ind inputPtr), bump inputPtr])]).emit pc)).getD i.val .halt) :
    ∃ out, run P ⟨pc,orig⟩ (6*w+3) = some ⟨pc+8,out⟩ ∧
      out bank = (dst : ℤ) ∧ out header = (w : ℤ) ∧
      out lane = (w : ℤ) ∧ out inputPtr = (src+w : ℕ) ∧
      (∀ i < w, out (dst+i) = orig (src+i)) ∧
      (0<w → out ptr=((dst+(w-1):ℕ):ℤ)) ∧
      (∀ B, (∀ k, (orig k).natAbs≤B) → dst+w≤B → ∀ e≤6*w+3, ∀ v, run P ⟨pc,orig⟩ e=some v → ∀ k, (v.memory k).natAbs≤B) ∧
      ∀ k, k ≠ lane → k ≠ ptr → k ≠ inputPtr →
        (k < dst ∨ dst+w ≤ k) → out k = orig k := by
  have fetch (i : Fin 8) := loc i
  simp only [loadAdvanceCode_eq] at fetch
  let m1 := Function.update orig inputPtr (src : ℤ)
  let m2 := Function.update m1 lane 0
  have hn : header = 3 ∨ header = 4 := hh
  have one : run P ⟨pc,orig⟩ 1 = some ⟨pc+1,m1⟩ := by
    apply execNext (n := 0) (t := ⟨pc,orig⟩) rfl
    unfold step
    rw [show P.getD pc .halt = .arithmetic .add (reg inputPtr) (imm 1) (.direct inputPtr) from fetch 0]
    simp [IntRAM.read,arithmetic,address,m1,hsrc]
  apply loadObservedFrom P pc w dst bank header src orig hb hs hd hh hbank hwidth _ one
  intro i hi
  fin_cases i
  · exact False.elim (by exact (Nat.lt_irrefl 0) hi)
  · exact fetch 1
  · exact fetch 2
  · exact fetch 3
  · exact fetch 4
  · exact fetch 5
  · exact fetch 6
  · exact fetch 7


end TwoSquaresMachine.SetupWords

namespace TwoSquaresMachine.SetupWords
open ANTLocal.IntRAM Assembly Timing Multiplication BankLayout InputRelocation
open ANTLocal.RandomIntRAM (deterministicCode)

private def segmentBound (P : Program) (v : State) (n B : ℕ) :=
  ∀ e≤n, ∀ u, run P v e=some u → bounded B u.memory

private theorem join_bound {P : Program} {v m f : State} {a b B : ℕ}
    (ra : run P v a=some m) (rb : run P m b=some f)
    (first : segmentBound P v a B) (next : segmentBound P m b B) : segmentBound P v (a+b) B := by
  intro e he u ru
  by_cases early : e≤a
  · exact first e early u ru
  · have left : e=a+(e-a) := by omega
    have rest : e-a≤b := by omega
    have clock : (e-a)+(b-(e-a))=b := by omega
    obtain ⟨z,rz⟩ := earlier_state (P:=P) (a:=m) (n:=e-a) (k:=b-(e-a)) (clock ▸ rb)
    rw [left] at ru
    exact Option.some.inj ((append_run ra rz).symm.trans ru) ▸ next _ rest z rz

private theorem canonical_relocation_cap (P : Program) (random : Bool) (p g : ℕ) (hg : g≤p)
    (loc : ∀ j<displacement random+5, P.getD (0+j) .halt=(deterministicCode ((setup random).emit 0)).getD j .halt) :
    let args : List ℤ := if random then [p] else [p,g]
    let n := (serialize args).length
    let w := (binaryDigits p).length
    ∃ m, run P ⟨0,inputMemory args⟩ (displacement random+(5*(n-2)+1))=some ⟨displacement random+5,m⟩ ∧
      m 258=(w:ℤ) ∧ bounded (max 257 (2*w+5)) m := by
  let args : List ℤ := if random then [p] else [p,g]
  let n := (serialize args).length
  let w := (binaryDigits p).length
  let B := max 257 (2*w+5)
  obtain ⟨m,rm,h0,h1,hdr,copy⟩ := setup_relocates P 0 random p g loc
  obtain ⟨u,ru,frame⟩ := relocated_frame P 0 random p g loc
  have eq : u=m := congrArg State.memory (Option.some.inj (ru.symm.trans rm))
  subst u
  have orig (k : ℕ) : (inputMemory args k).natAbs≤B := by
    have low := input_nonneg args k
    have high : inputMemory args k≤(2*w+5:ℕ) := input_pair_bound random p g hg k
    dsimp [B];omega
  refine ⟨m,by simpa only [Nat.zero_add] using rm,hdr,?_⟩
  intro k
  by_cases less : k<2
  · interval_cases k
    · rw [h0];exact le_max_left 257 _
    · rw [h1];change 1≤max 257 _;omega
  · by_cases copied : 258≤k ∧ k<n+256
    · have val := copy (k-256) (by omega) (by change k-256<n;omega)
      rw [show k-256+256=k by omega] at val
      exact val ▸ orig (k-256)
    · exact frame k (by omega) (by change k<258 ∨ n+256≤k;omega) ▸ orig k

/-- From the end of relocation through the modulus loader, every memory cell
at every instruction in either program is bounded by the largest bank base. -/
theorem canonical_modulus_store_bound (random : Bool) (p g : ℕ) (hg : g≤p) :
    let P := if random then deterministicCode randomizedProgram else attemptProgram
    let args : List ℤ := if random then [p] else [p,g]
    let n := (serialize args).length
    let w := (binaryDigits p).length
    let s := 2*w+2
    let start := displacement random+(5*(n-2)+1)
    ∀ e≤38+(5*s+2)+(6*w+3), ∀ v, run P ⟨0,inputMemory args⟩ (start+e)=some v →
      ∀ k, (v.memory k).natAbs≤300+17*s := by
  let P := setupMachine random
  let args : List ℤ := if random then [p] else [p,g]
  let n := (serialize args).length
  let w := (binaryDigits p).length
  let s := 2*w+2
  let B := 300+17*s
  let pc := displacement random+5
  let a := baseAddress s 0
  have aa : a=300+s := by simp [a,baseAddress]
  have loc (j : ℕ) (hj : j<displacement random+43) :
      P.getD j .halt=(deterministicCode ((setup random).emit 0)).getD j .halt := by
    cases random
    · have f (i : Fin 47) : P.getD i.val .halt=(deterministicCode ((setup false).emit 0)).getD i.val .halt :=
        by fin_cases i <;> rfl
      exact f ⟨j,hj⟩
    · have f (i : Fin 45) : P.getD i.val .halt=(deterministicCode ((setup true).emit 0)).getD i.val .halt :=
        by fin_cases i <;> rfl
      exact f ⟨j,hj⟩
  obtain ⟨m,initial,widthVal,cap⟩ := canonical_relocation_cap P random p g hg
    (fun j hj => by simpa only [Nat.zero_add] using loc j (by omega))
  have found : Located P (0+pc) := located_setup random P 0 pc rfl (fun j hj => by
    simpa only [Nat.zero_add] using loc (pc+j) (by dsimp [pc];omega))
  simp only [Nat.zero_add] at found
  obtain ⟨z,layout,ws,ss,_,banks,_⟩ := run_layout P pc w m found widthVal
  have boundL : segmentBound P ⟨pc,m⟩ 38 B := by
    intro e he v r k
    have b := layout_store_bound P pc w _ m found cap widthVal e v he r k
    dsimp [B,s];omega
  have capZ : bounded B z := boundL _ le_rfl _ layout
  have cloc (i : Fin 6) : P.getD (pc+38+i.val) .halt =
      (deterministicCode ((clearWord modulus).emit (pc+38))).getD i.val .halt := by
    cases random <;> fin_cases i <;> rfl
  obtain ⟨u,clear,bu,_,_,_,_,boundC,keep⟩ := clear_word_with_bound P (pc+38) s a modulus z
    (by decide) (by omega) ss (banks 0 (by decide)) cloc
  have cseg : segmentBound P ⟨pc+38,z⟩ (5*s+2) B := boundC B capZ (by dsimp [B];omega)
  have cu : bounded B u := cseg _ le_rfl _ clear
  have uw : u width=(w:ℤ) := (keep _ (by decide) (by decide) (.inl (by change 3<a;omega))).trans ws
  have l : ∀ i : Fin 8, P.getD (pc+38+6+i.val) .halt =
      (deterministicCode ((blocks [put inputPtr (imm (259:ℕ)),up lane (reg width)
        (blocks [set modulus lane (ind inputPtr),bump inputPtr])]).emit (pc+38+6))).getD i.val .halt := by
    intro i; cases random <;> fin_cases i <;> rfl
  obtain ⟨b,load,_,_,_,_,_,_,boundD,_⟩ := load_word_with_bound P (pc+38+6) w a modulus width 259 u
    (by decide) (by decide) (by dsimp [s] at aa;omega) (.inl rfl) bu uw l
  have dseg : segmentBound P ⟨pc+38+6,u⟩ (6*w+3) B := boundD B cu (by dsimp [B,s] at *;omega)
  have final := append_run (append_run layout clear) load
  have all := join_bound (append_run layout clear) load (join_bound layout clear boundL cseg) dseg
  dsimp only
  intro e he v rv
  have same (x : State) (r : run P ⟨pc,m⟩ e=some x) : x=v := by
    exact Option.some.inj ((append_run initial r).symm.trans rv)
  have ht : e≤38+(5*s+2)+(6*w+3) := he
  obtain ⟨x,r⟩ := earlier_state (P:=P) (a:=⟨pc,m⟩) (n:=e) (k:=38+(5*s+2)+(6*w+3)-e)
    (by rw [Nat.add_sub_of_le ht];exact final)
  exact same x r ▸ all e he x r

end TwoSquaresMachine.SetupWords

namespace TwoSquaresMachine.SetupWords
open ANTLocal.IntRAM Assembly Timing
private structure CombineObserved (sub : Bool) (orig : Memory) (a b d w j : ℕ) (m : Memory) : Prop where
  frame : ∀ r, ¬combineWorkRegister r → (r<d ∨ d+j≤r) → m r = orig r
  limit : m span = (w : ℤ)
  index : m lane = (j : ℤ)
  carryOK : m carry=0 ∨ m carry=1
  binary : ∀ i < j, m (d+i)=0 ∨ m (d+i)=1
  equation : wordValue m d j + polarity sub*2^j*m carry =
    wordValue orig a j + polarity sub*wordValue orig b j
  last : 0<j → (m xDigit=0 ∨ m xDigit=1) ∧ (m yDigit=0 ∨ m yDigit=1) ∧
    (m value=0 ∨ m value=1) ∧ m ptr=((d+(j-1):ℕ):ℤ)

set_option maxHeartbeats 1400000 in
private theorem combineObservedCycle {sub : Bool} {P : Program} {pc ar br dest a b d w j : ℕ}
    {orig m : Memory} (loc : Occurs P pc (combine sub ar br dest))
    (ha : 32 ≤ ar) (hb : 32 ≤ br) (hd : 32 ≤ dest)
    (lA : ar<d) (lB : br<d) (lD : dest<d) (a0 : 32 ≤ a) (b0 : 32 ≤ b)
    (A : orig ar = (a : ℤ)) (B : orig br = (b : ℤ)) (D : orig dest = (d : ℤ))
    (ca : compatibleWords a d w) (cb : compatibleWords b d w)
    (ba : orig (a+j)=0 ∨ orig (a+j)=1) (bb : orig (b+j)=0 ∨ orig (b+j)=1)
    (hj : j<w) (inv : CombineObserved sub orig a b d w j m) :
    ∃ t out, 13≤t ∧ t≤15 ∧ run P ⟨pc+2,m⟩ t = some ⟨pc+2,out⟩ ∧
      CombineObserved sub orig a b d w (j+1) out ∧
      ∀ C, bounded C m → a+w≤C → b+w≤C → d+w≤C → segmentBound P ⟨pc+2,m⟩ t C := by
  have fetch (i : Fin 17) : P.getD (pc+i.val) .halt = (combineCode sub pc ar br dest).getD i .halt := by
    cases sub <;> exact loc i
  have RA := (inv.frame ar (notWork ha) (Or.inl lA)).trans A
  have RB := (inv.frame br (notWork hb) (Or.inl lB)).trans B
  have RD := (inv.frame dest (notWork hd) (Or.inl lD)).trans D
  have source {k : ℕ} (hk : 32≤k) (hc : compatibleWords k d w) :
      m (k+j) = orig (k+j) := by
    apply inv.frame _ (notWork (by omega))
    unfold compatibleWords at hc
    omega
  let x := orig (a+j)
  let y := orig (b+j)
  let c := m carry
  let z := rawDigit sub x y c
  let u := if sub then x-y else x+y
  let f := spills sub z
  let extra : ℕ := if f then 2 else 0
  have X : m (a+j) = x := source a0 ca
  have Y : m (b+j) = y := source b0 cb
  have posA : 0 ≤ (a:ℤ)+j := by positivity
  have posB : 0 ≤ (b:ℤ)+j := by positivity
  have posD : 0 ≤ (d:ℤ)+j := by positivity
  have natA : ((a:ℤ)+j).toNat = a+j := by omega
  have natB : ((b:ℤ)+j).toNat = b+j := by omega
  have natD : ((d:ℤ)+j).toNat = d+j := by omega
  let m1 := Function.update m ptr (↑(a+j) : ℤ)
  let m2 := Function.update m1 xDigit x
  let m3 := Function.update m2 ptr (↑(b+j) : ℤ)
  let m4 := Function.update m3 yDigit y
  let m5 := Function.update m4 value u
  let m6 := Function.update m5 value z
  let m7 := Function.update m6 carry 0
  let m8 := Function.update m7 value (normalized sub z)
  let m9 := if f then Function.update m8 carry 1 else m7
  let m10 := Function.update m9 ptr (↑(d+j) : ℤ)
  let m11 := Function.update m10 (d+j) (normalized sub z)
  let m12 := Function.update m11 lane (↑(j+1) : ℤ)
  have move {t : ℕ} {s v : State} (r : run P ⟨pc+2,m⟩ t = some s)
      (k : step P s = some v) : run P ⟨pc+2,m⟩ (t+1) = some v := by simp [run,r,k]
  have r0 : run P ⟨pc+2,m⟩ 0 = some ⟨pc+2,m⟩ := rfl
  have r1 : run P ⟨pc+2,m⟩ 1 = some ⟨pc+3,m⟩ := by
    apply move r0
    unfold step
    rw [show P.getD (pc+2) .halt =
      .branch .ge (reg lane) (reg span) (pc+17) from fetch 2]
    simp (disch := omega) [IntRAM.read,comparison,inv.index,inv.limit,show ¬(w:ℤ)≤j by exact_mod_cast hj.not_ge]
  have r2 : run P ⟨pc+2,m⟩ 2 = some ⟨pc+4,m1⟩ := by
    apply move r1
    unfold step
    rw [show P.getD (pc+3) .halt =
      .arithmetic .add (reg ar) (reg lane) (.direct ptr) from fetch 3]
    simp (disch := omega) [IntRAM.read,arithmetic,address,RA,inv.index,m1]
  have r3 : run P ⟨pc+2,m⟩ 3 = some ⟨pc+5,m2⟩ := by
    apply move r2
    unfold step
    rw [show P.getD (pc+4) .halt =
      .arithmetic .add (ind ptr) (imm 0) (.direct xDigit) from fetch 4]
    simp (disch := omega) [IntRAM.read,arithmetic,address,m2,m1,ptr,posA,natA,X]
  have r4 : run P ⟨pc+2,m⟩ 4 = some ⟨pc+6,m3⟩ := by
    apply move r3
    unfold step
    rw [show P.getD (pc+5) .halt =
      .arithmetic .add (reg br) (reg lane) (.direct ptr) from fetch 5]
    simp (disch := omega) [IntRAM.read,arithmetic,address,m3,m2,m1,ptr,xDigit,lane,RB,inv.index,Function.update_apply]
  have r5 : run P ⟨pc+2,m⟩ 5 = some ⟨pc+7,m4⟩ := by
    apply move r4
    unfold step
    rw [show P.getD (pc+6) .halt =
      .arithmetic .add (ind ptr) (imm 0) (.direct yDigit) from fetch 6]
    simp (disch := omega) [IntRAM.read,arithmetic,address,m4,m3,m2,m1,ptr,xDigit,posB,natB,Y,Function.update_apply]

  have x4 : m4 xDigit=x := by simp [m4,m3,m2,ptr,yDigit,xDigit]
  have y4 : m4 yDigit=y := by simp [m4]
  have c5 : m5 carry=c := by simp [m5,m4,m3,m2,m1,value,carry,yDigit,xDigit,ptr,c]
  have r6 : run P ⟨pc+2,m⟩ 6 = some ⟨pc+8,m5⟩ := by
    apply move r5
    unfold step
    rw [show P.getD (pc+7) .halt =
      .arithmetic (if sub then .sub else .add) (reg xDigit) (reg yDigit) (.direct value) from fetch 7]
    cases sub <;> simp [IntRAM.read,arithmetic,address,x4,y4,u,m5]
  have r7 : run P ⟨pc+2,m⟩ 7 = some ⟨pc+9,m6⟩ := by
    apply move r6
    unfold step
    rw [show P.getD (pc+8) .halt =
      .arithmetic (if sub then .sub else .add) (reg value) (reg carry) (.direct value) from fetch 8]
    have uv : m5 value=u := by simp [m5]
    cases sub <;> simp [IntRAM.read,arithmetic,address,uv,c5,m6,z,rawDigit,u]
  have r8 : run P ⟨pc+2,m⟩ 8 = some ⟨pc+10,m7⟩ := by
    apply move r7
    unfold step
    rw [show P.getD (pc+9) .halt = .arithmetic .add (imm 0) (imm 0) (.direct carry) from fetch 9]
    simp [IntRAM.read,arithmetic,address,m7]
  have z7 : m7 value=z := by simp [m7,m6,value,carry]
  have branch : step P ⟨pc+10,m7⟩ = some ⟨if f then pc+11 else pc+13,m7⟩ := by
    unfold step
    rw [show P.getD (pc+10) .halt =
      .branch (if sub then .ge else .lt) (reg value) (imm (if sub then 0 else 2)) (pc+13) from fetch 10]
    cases sub <;> simp [IntRAM.read,comparison,z7,f,spills] <;> split_ifs <;> omega
  have arrive : run P ⟨pc+2,m⟩ (9+extra) = some ⟨pc+13,m9⟩ := by
    cases hf : f with
    | false => simpa [extra,m9,hf] using move r8 branch
    | true =>
      have r9 : run P ⟨pc+2,m⟩ 9 = some ⟨pc+11,m7⟩ := by simpa [hf] using move r8 branch
      have r10 : run P ⟨pc+2,m⟩ 10 = some ⟨pc+12,m8⟩ := by
        apply move r9
        unfold step
        rw [show P.getD (pc+11) .halt = .arithmetic .add (reg value)
          (imm (if sub then 2 else -2)) (.direct value) from fetch 11]
        change spills sub z = true at hf
        simp [IntRAM.read,arithmetic,address,m8,z7,spillFix sub z hf]
      have r11 : run P ⟨pc+2,m⟩ 11 = some ⟨pc+13,Function.update m8 carry 1⟩ := by
        apply move r10
        unfold step
        rw [show P.getD (pc+12) .halt =
          .arithmetic .add (imm 1) (imm 0) (.direct carry) from fetch 12]
        simp [IntRAM.read,arithmetic,address]
      simpa [extra,m9,hf] using r11
  have noWrite {k : ℕ} (h : ¬combineWorkRegister k) : m9 k=m k := by
    simp only [combineWorkRegister, not_or] at h
    obtain ⟨hl,hp,hx,hy,hv,hc⟩ := h
    cases hf : f <;> simp [m9,hf,m8,m7,m6,m5,m4,m3,m2,m1,Function.update_apply,
      hl,hp,hx,hy,hv,hc]
  have destVal : m9 dest = (d:ℤ) := (noWrite (notWork hd)).trans RD
  have laneVal : m9 lane = (j:ℤ) := by
    cases hf : f <;> simp [m9,hf,m8,m7,m6,m5,m4,m3,m2,m1,lane,carry,value,yDigit,xDigit,ptr,inv.index]
  have normalizedVal : m9 value = normalized sub z := by
    cases hf : f
    · change spills sub z = false at hf
      simp [m9,show f=false from hf,z7,normalized,carryBit,hf]
    · simp [m9,hf,m8,value,carry]
  have carryVal : m9 carry = carryBit sub z := by
    cases hf : f <;> simp [m9,hf,m7,carryBit,show spills sub z=_ from hf]
  have end1 : run P ⟨pc+2,m⟩ ((9+extra)+1) = some ⟨pc+14,m10⟩ := by
    apply move arrive
    unfold step
    rw [show P.getD (pc+13) .halt =
      .arithmetic .add (reg dest) (reg lane) (.direct ptr) from fetch 13]
    simp [IntRAM.read,arithmetic,address,destVal,laneVal,m10]
  have end2 : run P ⟨pc+2,m⟩ ((9+extra)+2) = some ⟨pc+15,m11⟩ := by
    apply move end1
    unfold step
    rw [show P.getD (pc+14) .halt =
      .arithmetic .add (reg value) (imm 0) (.indirect ptr) from fetch 14]
    simp [IntRAM.read,arithmetic,address,m11,m10,ptr,value,normalizedVal,posD,natD]
  have end3 : run P ⟨pc+2,m⟩ ((9+extra)+3) = some ⟨pc+16,m12⟩ := by
    apply move end2
    unfold step
    rw [show P.getD (pc+15) .halt = .arithmetic .add (reg lane) (imm 1) (.direct lane) from fetch 15]
    simp (disch := omega) [IntRAM.read,arithmetic,address,m12,m11,m10,lane,ptr,laneVal]
  have end4 : run P ⟨pc+2,m⟩ ((9+extra)+4) = some ⟨pc+2,m12⟩ := by
    apply move end3
    unfold step
    rw [show P.getD (pc+16) .halt = .branch .eq (imm 0) (imm 0) (pc+2) from fetch 16]
    simp [IntRAM.read,comparison]
  have frame {k : ℕ} (nr : ¬combineWorkRegister k) (ne : k ≠ d+j) : m12 k=m k := by
    have nl : k≠lane := fun e => nr (Or.inl e)
    have np : k≠ptr := fun e => nr (Or.inr (Or.inl e))
    simpa [m12,m11,m10,Function.update_apply,ne,nl,np] using noWrite nr
  have latest : m12 (d+j) = normalized sub z := by simp (disch := omega) [m12,m11,lane]
  have carry12 : m12 carry = carryBit sub z := by
    simpa (disch := omega) [m12,m11,m10,lane,ptr,carry] using carryVal
  have prev : ∀ i<j, m12 (d+i)=m (d+i) := by
    intro i hi
    exact frame (notWork (by omega)) (by omega)
  have cap : extra≤2 := by cases hf : f <;> simp [extra,hf]
  have window : ∀ C, bounded C m → a+w≤C → b+w≤C → d+w≤C →
      segmentBound P ⟨pc+2,m⟩ ((9+extra)+4) C := by
    intro C bm aC bC dC
    have bit (v : ℤ) (h : v=0 ∨ v=1) : v.natAbs≤C := by rcases h with rfl|rfl <;> simp <;> omega
    have bx : x=0 ∨ x=1 := ba
    have by' : y=0 ∨ y=1 := bb
    have bc : c=0 ∨ c=1 := inv.carryOK
    have nval : (normalized sub z).natAbs≤C := bit _ (normalized_bit sub x y c ba bb inv.carryOK)
    have ub : u.natAbs≤C := by
      rcases bx with hx|hx <;> rcases by' with hy|hy <;> cases sub <;> simp [u,hx,hy] <;> omega
    have zb : z.natAbs≤C := by
      rcases bx with hx|hx <;> rcases by' with hy|hy <;> rcases bc with hc|hc <;> cases sub <;>
        simp [z,rawDigit,hx,hy,hc] <;> omega
    have B1 : bounded C m1 := cappedUpdate bm le_rfl _ _ (by change a+j≤C;omega)
    have B2 : bounded C m2 := cappedUpdate B1 le_rfl _ _ (bit _ bx)
    have B3 : bounded C m3 := cappedUpdate B2 le_rfl _ _ (by change b+j≤C;omega)
    have B4 : bounded C m4 := cappedUpdate B3 le_rfl _ _ (bit _ by')
    have B5 : bounded C m5 := cappedUpdate B4 le_rfl _ _ ub
    have B6 : bounded C m6 := cappedUpdate B5 le_rfl _ _ zb
    have B7 : bounded C m7 := cappedUpdate B6 le_rfl _ _ (by simp)
    have B8 : bounded C m8 := cappedUpdate B7 le_rfl _ _ nval
    have B9 : bounded C m9 := by
      cases hf : f
      · simpa only [m9,hf,Bool.false_eq_true,ite_false] using B7
      · simpa only [m9,hf,ite_true] using cappedUpdate B8 le_rfl carry 1 (bit 1 (.inr rfl))
    have B10 : bounded C m10 := cappedUpdate B9 le_rfl _ _ (by change d+j≤C;omega)
    have B11 : bounded C m11 := cappedUpdate B10 le_rfl _ _ nval
    have B12 : bounded C m12 := cappedUpdate B11 le_rfl _ _ (by change j+1≤C;omega)
    intro e he v re
    have useAt {k : ℕ} {state : State} (r : run P ⟨pc+2,m⟩ k=some state) (eq : e=k)
        (h : bounded C state.memory) : bounded C v.memory := by
      rw [eq] at re;exact Option.some.inj (r.symm.trans re) ▸ h
    by_cases early : e≤8
    · interval_cases e
      all_goals first | exact useAt r0 rfl bm | exact useAt r1 rfl bm | exact useAt r2 rfl B1 |
        exact useAt r3 rfl B2 | exact useAt r4 rfl B3 | exact useAt r5 rfl B4 |
        exact useAt r6 rfl B5 | exact useAt r7 rfl B6 | exact useAt r8 rfl B7
    by_cases tail : 9+extra≤e
    · have opts : e=9+extra ∨ e=(9+extra)+1 ∨ e=(9+extra)+2 ∨ e=(9+extra)+3 ∨ e=(9+extra)+4 := by omega
      rcases opts with eq|eq|eq|eq|eq
      · exact useAt arrive eq B9
      · exact useAt end1 eq B10
      · exact useAt end2 eq B11
      · exact useAt end3 eq B12
      · exact useAt end4 eq B12
    have hf : f=true := by
      by_contra ne
      have ff := Bool.eq_false_iff.mpr ne
      have ex : extra=0 := by simp [extra,ff]
      omega
    have r9 : run P ⟨pc+2,m⟩ 9 = some ⟨pc+11,m7⟩ := by simpa only [hf,ite_true] using move r8 branch
    by_cases at9 : e=9
    · exact useAt r9 at9 B7
    have r10 : run P ⟨pc+2,m⟩ 10 = some ⟨pc+12,m8⟩ := by
      apply move r9
      unfold step
      rw [show P.getD (pc+11) .halt = .arithmetic .add (reg value)
        (imm (if sub then 2 else -2)) (.direct value) from fetch 11]
      change spills sub z = true at hf
      simp [IntRAM.read,arithmetic,address,m8,z7,spillFix sub z hf]
    exact useAt r10 (by simp [extra,hf] at tail;omega) B8
  refine ⟨(9+extra)+4,m12,by omega,by omega,end4,?_,window⟩
  constructor
  · intro k nr sk
    exact (frame nr (by omega)).trans (inv.frame k nr (by omega))
  · have ns : ¬combineWorkRegister span := by unfold combineWorkRegister; decide
    exact (frame ns (by change 5≠d+j; omega)).trans inv.limit
  · simp [m12]
  · rw [carry12]
    unfold carryBit
    split <;> simp
  · intro i hi
    rcases Nat.lt_or_eq_of_le (show i≤j by omega) with hij|rfl
    · simpa [prev i hij] using inv.binary i hij
    · rw [latest]
      exact normalized_bit sub x y c ba bb inv.carryOK
  · have earlier := value_congr m12 m d j prev
    have col := columnIdentity sub x y c
    change normalized sub z + 2 * polarity sub * carryBit sub z = x + polarity sub * (y+c) at col
    rw [wordValue,wordValue,wordValue,earlier,carry12,latest,pow_succ]
    change wordValue m d j+2^j*normalized sub z + _ =
      (wordValue orig a j+2^j*x)+polarity sub*(wordValue orig b j+2^j*y)
    have old := inv.equation
    change wordValue m d j + polarity sub*2^j*c =
      wordValue orig a j + polarity sub*wordValue orig b j at old
    linear_combination old + (2:ℤ)^j*col

  · intro _
    have X9 : m9 xDigit=x := by
      cases hf : f <;> simp [m9,hf,m8,m7,m6,m5,m4,m3,m2,xDigit,yDigit,value,carry,ptr]
    have Y9 : m9 yDigit=y := by
      cases hf : f <;> simp [m9,hf,m8,m7,m6,m5,m4,xDigit,yDigit,value,carry,ptr]
    have X12 : m12 xDigit=x := by
      simpa (disch := omega) [m12,m11,m10,lane,ptr,xDigit] using X9
    have Y12 : m12 yDigit=y := by
      simpa (disch := omega) [m12,m11,m10,lane,ptr,yDigit] using Y9
    have V12 : m12 value=normalized sub z := by
      simpa (disch := omega) [m12,m11,m10,lane,ptr,value] using normalizedVal
    refine ⟨X12 ▸ ba,Y12 ▸ bb,V12 ▸ normalized_bit sub x y c ba bb inv.carryOK,?_⟩
    simp (disch := omega) [m12,m11,m10,ptr,lane]

theorem combine_run_with_last (sub : Bool) (P : Program) (pc ar br dest a b d w : ℕ) (m : Memory)
    (loc : Occurs P pc (combine sub ar br dest)) (ha : 32 ≤ ar) (hb : 32 ≤ br) (hd : 32 ≤ dest)
    (lA : ar<d) (lB : br<d) (lD : dest<d) (a0 : 32≤a) (b0 : 32≤b)
    (A : m ar = (a : ℤ)) (B : m br = (b : ℤ)) (D : m dest = (d : ℤ)) (W : m span = (w : ℤ))
    (ca : compatibleWords a d w) (cb : compatibleWords b d w)
    (ba : ∀ i<w, m (a+i)=0 ∨ m (a+i)=1) (bb : ∀ i<w, m (b+i)=0 ∨ m (b+i)=1) :
    ∃ t out, 3+13*w ≤ t ∧ t ≤ 3+15*w ∧ run P ⟨pc,m⟩ t = some ⟨pc+17,out⟩ ∧
      (out carry=0 ∨ out carry=1) ∧ (∀ i<w, out (d+i)=0 ∨ out (d+i)=1) ∧
      (∀ r, ¬combineWorkRegister r → (r<d ∨ d+w≤r) → out r=m r) ∧
      out lane=(w:ℤ) ∧ (0<w → (out xDigit=0 ∨ out xDigit=1) ∧ (out yDigit=0 ∨ out yDigit=1) ∧
        (out value=0 ∨ out value=1) ∧ out ptr=((d+(w-1):ℕ):ℤ)) ∧
      (∀ C, (∀ k, (m k).natAbs≤C) → a+w≤C → b+w≤C → d+w≤C →
        ∀ e≤t, ∀ v, run P ⟨pc,m⟩ e=some v → ∀ k, (v.memory k).natAbs≤C) ∧
      (if sub then wordValue out d w - 2^w*out carry = wordValue m a w - wordValue m b w
       else wordValue out d w + 2^w*out carry = wordValue m a w + wordValue m b w) := by
  have fetch (i : Fin 17) : P.getD (pc+i.val) .halt = (combineCode sub pc ar br dest).getD i .halt := by
    cases sub <;> exact loc i
  let n := Function.update m carry 0
  let n' := Function.update n lane 0
  have r1 : run P ⟨pc,m⟩ 1 = some ⟨pc+1,n⟩ := by
    apply tick_run
    unfold step
    rw [show P.getD pc .halt = .arithmetic .add (imm 0) (imm 0) (.direct carry) from fetch 0]
    simp [IntRAM.read,arithmetic,address,n]
  have r2 : run P ⟨pc,m⟩ 2 = some ⟨pc+2,n'⟩ := by
    rw [run,r1]; change step P ⟨pc+1,n⟩ = _
    unfold step
    rw [show P.getD (pc+1) .halt = .arithmetic .add (imm 0) (imm 0) (.direct lane) from fetch 1]
    simp [IntRAM.read,arithmetic,address,n']
  have stages (j : ℕ) (hj : j≤w) : ∃ t out, 2+13*j ≤ t ∧ t ≤ 2+15*j ∧
      run P ⟨pc,m⟩ t = some ⟨pc+2,out⟩ ∧ CombineObserved sub m a b d w j out ∧
      ∀ C, bounded C m → a+w≤C → b+w≤C → d+w≤C → segmentBound P ⟨pc,m⟩ t C := by
    induction j with
    | zero =>
      have window : ∀ C, bounded C m → a+w≤C → b+w≤C → d+w≤C → segmentBound P ⟨pc,m⟩ 2 C := by
        intro C bm _ _ _ e he v re
        have b1 : bounded C n := cappedUpdate bm le_rfl _ _ (by simp)
        have b2 : bounded C n' := cappedUpdate b1 le_rfl _ _ (by simp)
        interval_cases e
        · cases re;exact bm
        · exact Option.some.inj (r1.symm.trans re) ▸ b1
        · exact Option.some.inj (r2.symm.trans re) ▸ b2
      refine ⟨2,n',by omega,by omega,r2,?_,window⟩
      constructor
      · intro k wr _
        have nl : k≠lane := fun h => wr (Or.inl h)
        have nc : k≠carry := fun h => wr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
        simp [n',n,Function.update_apply,nl,nc]
      · simpa [n',n,lane,carry,span] using W
      · simp [n']
      · simp [n',n,lane,carry]
      · omega
      · simp [wordValue,n',n,lane,carry]
      · omega
    | succ j ih =>
      obtain ⟨t,m',tl,tu,reach,inv,before⟩ := ih (by omega)
      obtain ⟨tick,v,fl,fu,path,next,during⟩ := combineObservedCycle loc ha hb hd lA lB lD a0 b0 A B D ca cb
        (ba j (by omega)) (bb j (by omega)) (by omega : j<w) inv
      refine ⟨t+tick,v,by omega,by omega,run_append reach path,next,?_⟩
      intro C bm aC bC dC
      have first := before C bm aC bC dC
      exact join_bound reach path first (during C (first _ le_rfl _ reach) aC bC dC)
  obtain ⟨t,out,lo,up,hr,inv,upTo⟩ := stages w le_rfl
  have finish : step P ⟨pc+2,out⟩ = some ⟨pc+17,out⟩ := by
    unfold step
    rw [show P.getD (pc+2) .halt = .branch .ge (reg lane) (reg span) (pc+17) from fetch 2]
    simp [IntRAM.read,comparison,inv.index,inv.limit]
  refine ⟨t+1,out,by omega,by omega,run_append hr (tick_run finish),inv.carryOK,inv.binary,inv.frame,inv.index,inv.last,?_,?_⟩
  · intro C bm aC bC dC
    have prev := upTo C bm aC bC dC
    have saved : bounded C out := prev _ le_rfl _ hr
    apply join_bound hr (tick_run finish) prev
    intro e he v rv
    interval_cases e
    · cases rv;exact saved
    · exact Option.some.inj ((tick_run finish).symm.trans rv) ▸ saved
  have eqn := inv.equation
  cases sub <;> simpa [polarity,sub_eq_add_neg] using eqn

end TwoSquaresMachine.SetupWords

namespace TwoSquaresMachine.SetupWords
open ANTLocal.IntRAM Assembly Timing Multiplication BankLayout InputRelocation
open ANTLocal.RandomIntRAM (deterministicCode)

private theorem grow_window {P : Program} {v : State} {t a b : ℕ} (h : segmentBound P v t a)
    (le : a≤b) : segmentBound P v t b := fun e he u r k => (h e he u r k).trans le

private theorem pre_modulus_bound (random : Bool) (p g : ℕ) (hg : g≤p) :
    let P := setupMachine random
    let args : List ℤ := if random then [p] else [p,g]
    let n := (serialize args).length
    let w := (binaryDigits p).length
    let s := 2*w+2
    let start := displacement random+(5*(n-2)+1)
    segmentBound P ⟨0,inputMemory args⟩ (start+(38+(5*s+2)+(6*w+3))) (40000*(w+1)) := by
  let args : List ℤ := if random then [p] else [p,g]
  let w := (binaryDigits p).length
  let s := 2*w+2
  let n := (serialize args).length
  let t := displacement random+(5*(n-2)+1)
  have len : n≤2*w+5 := by
    have eq := InputRelocation.inputCount random p g
    change n=if random then w+3 else w+(binaryDigits g).length+5 at eq
    have small := serialized_width_mono hg
    split at eq <;> dsimp [w] at * <;> omega
  change segmentBound _ _ (t+(38+(5*s+2)+(6*w+3))) (40000*(w+1))
  intro e he v rv k
  by_cases early : e≤t
  · cases random
    · have small := attempt_relocation_store_bound (p:ℤ) (g:ℤ) e v early rv k
      change (v.memory k).natAbs≤512*(n+e+1) at small
      change e≤4+(5*(n-2)+1) at early;omega
    · have small := randomized_relocation_store_bound p e v early rv k
      change (v.memory k).natAbs≤256*(n+e+1) at small
      change e≤2+(5*(n-2)+1) at early;omega
  · have eq : e=t+(e-t) := by omega
    have tail := canonical_modulus_store_bound random p g hg (e-t) (show e-t≤38+(5*s+2)+(6*w+3) by omega) v
    have small := tail (eq ▸ rv) k
    change (v.memory k).natAbs≤300+17*s at small
    dsimp [s] at small;omega

end TwoSquaresMachine.SetupWords

namespace TwoSquaresMachine.SetupWords
open ANTLocal.IntRAM Assembly Timing Multiplication BankLayout
open ANTLocal.RandomIntRAM (deterministicCode)

/-- Values of the physical digit, carry, pointer and general memory cells on
entry to the full-width arithmetic. -/
def entryScratch (s : ℕ) (m : Memory) : Prop :=
  (m xDigit=0 ∨ m xDigit=1) ∧ (m yDigit=0 ∨ m yDigit=1) ∧ (m value=0 ∨ m value=1) ∧
  (m carry=0 ∨ m carry=1) ∧ (300+s:ℕ)≤m ptr ∧ m ptr≤(300+17*s:ℕ) ∧
  ∀ k, (m k).natAbs≤300+17*s

private theorem liftScratch {s : ℕ} {m out : Memory} (prev : entryScratch s m)
    (hptr : (300+s:ℕ)≤out ptr ∧ out ptr≤(300+17*s:ℕ))
    (bound : bounded (300+17*s) out)
    (frame : ∀ k, k=xDigit ∨ k=yDigit ∨ k=value ∨ k=carry → out k=m k) : entryScratch s out := by
  obtain ⟨x,y,v,c,_,_,_⟩ := prev
  exact ⟨frame _ (.inl rfl) ▸ x,frame _ (.inr (.inl rfl)) ▸ y,frame _ (.inr (.inr (.inl rfl))) ▸ v,
    frame _ (.inr (.inr (.inr rfl))) ▸ c,hptr.1,hptr.2,bound⟩

private theorem unit_bound (random : Bool) (s unit B : ℕ) (m : Memory)
    (hu : 64≤unit) (hw : m span=(s:ℤ)) (hb : m unitWord=(unit:ℤ))
    (initial : bounded B m) (room : unit+s≤B) :
    segmentBound (setupMachine random) ⟨setupStart random,m⟩ (5*s+3) B := by
  have loc (i : Fin 6) : (setupMachine random).getD ((setupStart random)+i.val) .halt =
      (deterministicCode ((clearWord unitWord).emit (setupStart random))).getD i.val .halt := by
    cases random <;> fin_cases i <;> rfl
  obtain ⟨v,rv,bv,_,_,_,_,bound,_⟩ := clear_word_with_bound _ (setupStart random) s unit unitWord m
    (by decide) hu hw hb loc
  let u := Function.update v unit 1
  have step1 : step (setupMachine random) ⟨(setupStart random+6),v⟩=some ⟨(setupStart random+7),u⟩ := by
    unfold step
    rw [show (setupMachine random).getD (setupStart random+6) .halt =
      .arithmetic .add (imm 1) (imm 0) (.indirect unitWord) by cases random <;> rfl]
    simp [IntRAM.read,arithmetic,address,bv,u]
  have ru : run (setupMachine random) ⟨(setupStart random+6),v⟩ 1=some ⟨(setupStart random+7),u⟩ := step1
  have c : segmentBound _ ⟨setupStart random,m⟩ (5*s+2) B := bound B initial room
  have vb : bounded B v := c _ le_rfl _ rv
  apply join_bound rv ru c
  intro e he z rz
  interval_cases e
  · cases rz;exact vb
  · exact Option.some.inj (ru.symm.trans rz) ▸ cappedUpdate vb le_rfl _ _ (by change 1≤B;omega)

end TwoSquaresMachine.SetupWords

namespace TwoSquaresMachine.SetupWords
open ANTLocal.IntRAM Assembly Timing Multiplication BankLayout
open ANTLocal.RandomIntRAM (deterministicCode)
private theorem subtractRich (random : Bool) (s : ℕ) (m : Memory) (regs : registers s m) (hs : 0<s) (init : bounded (300+17*s) m)
    (mp : bits m (addressOf s modulus) s) (up : bits m (addressOf s unitWord) s)
    (pPos : 0 < wordValue m (addressOf s modulus) s)
    (unit : wordValue m (addressOf s unitWord) s = 1) :
    ∃ t u, 3+13*s≤t ∧ t≤3+15*s ∧ run (setupMachine random) ⟨(setupStart random+7),m⟩ t=some ⟨(setupStart random+24),u⟩ ∧
      entryScratch s u ∧ segmentBound (setupMachine random) ⟨setupStart random+7,m⟩ t (300+17*s) ∧ registers s u ∧ u carry=0 ∧ bits u (addressOf s pMinusOne) s ∧
      wordValue u (addressOf s pMinusOne) s = wordValue m (addressOf s modulus) s - 1 ∧
      (∀ k, ¬combineWorkRegister k → (k<addressOf s pMinusOne ∨ addressOf s pMinusOne+s≤k) →
        u k=m k) := by
  let a := addressOf s modulus
  let b := addressOf s unitWord
  let d := addressOf s pMinusOne
  have ad := addr_large s pMinusOne
  have loc : Occurs (setupMachine random) (setupStart random+7) (combine true modulus unitWord pMinusOne) := by
    intro i; change Fin 17 at i; cases random <;> fin_cases i <;> rfl
  obtain ⟨t,u,tl,tu,rv,c,bitsU,keep,hLane,hw,capC,eq⟩ :=
    combine_run_with_last true (setupMachine random) (setupStart random+7) modulus unitWord pMinusOne a b d s m loc
      (by decide) (by decide) (by decide)
      (by change 32<addressOf s pMinusOne; omega)
      (by change 37<addressOf s pMinusOne; omega)
      (by change 36<addressOf s pMinusOne; omega)
      (le_trans (by decide : 32≤64) (addr_large _ _))
      (le_trans (by decide : 32≤64) (addr_large _ _))
      (regs.2 _ (by decide) (by decide)) (regs.2 _ (by decide) (by decide))
      (regs.2 _ (by decide) (by decide)) regs.1
      (.inr (.inl (by dsimp [a,d,addressOf,modulus,pMinusOne]; omega)))
      (.inr (.inr (by dsimp [b,d,addressOf,unitWord,pMinusOne]; omega)))
      mp up
  change wordValue u d s - 2^s*u carry = wordValue m a s-wordValue m b s at eq
  rw [unit] at eq
  have clear : u carry=0 := by
    rcases c with zero|one
    · exact zero
    · have h := (bounds_of_binary u d s bitsU).2
      rw [one,mul_one] at eq
      change 0<wordValue m a s at pPos
      omega
  rw [clear,mul_zero,sub_zero] at eq
  obtain ⟨x,y,v,pointer⟩ := hw hs
  have layout : d=300+5*s := by dsimp [d,addressOf,pMinusOne]
  have dir : (300+s:ℕ)≤u ptr ∧ u ptr≤(300+17*s:ℕ) := by rw [pointer];omega
  have full : bounded (300+17*s) u := by
    intro k
    by_cases work : combineWorkRegister k
    · rcases work with rfl|rfl|rfl|rfl|rfl|rfl
      · rw [hLane];change s≤_;omega
      · rw [pointer];change d+(s-1)≤_;omega
      · rcases x with h|h <;> rw [h] <;> simp <;> omega
      · rcases y with h|h <;> rw [h] <;> simp <;> omega
      · rcases v with h|h <;> rw [h] <;> simp <;> omega
      · rw [clear];simp
    · by_cases gap : k<d ∨ d+s≤k
      · rw [keep k work gap];exact init k
      · have dst : k=d+(k-d) := by omega
        have bit := bitsU (k-d) (by omega)
        rw [←dst] at bit
        rcases bit with h|h <;> rw [h] <;> simp <;> omega
  have ac : addressOf s modulus=300+s := by simp [addressOf,modulus]
  have bc : addressOf s unitWord=300+6*s := by simp [addressOf,unitWord]
  exact ⟨t,u,tl,tu,rv,⟨x,y,v,c,dir.1,dir.2,full⟩,capC _ init (by dsimp [a];omega) (by dsimp [b];omega) (by omega),regs_by_frame regs (fun k hk h => keep k h (.inl (hk.trans_le ad))),
    clear,bitsU,eq,keep⟩


end TwoSquaresMachine.SetupWords

namespace TwoSquaresMachine.SetupWords
open ANTLocal.IntRAM Assembly Timing Multiplication BankLayout
open ANTLocal.RandomIntRAM (deterministicCode)
private theorem constantsRich (random : Bool) (s : ℕ) (m : Memory) (hs : 0<s) (reg : registers s m) (init : bounded (300+17*s) m)
    (bm : bits m (addressOf s modulus) s) (positive : 0 < wordValue m (addressOf s modulus) s) :
    ∃ n out, n ≤ 25*s+8 ∧ run (setupMachine random) ⟨(setupStart random),m⟩ n=some ⟨(setupStart random+30),out⟩ ∧
      entryScratch s out ∧ segmentBound (setupMachine random) ⟨setupStart random,m⟩ n (300+17*s) ∧ out lane=(s:ℤ) ∧ registers s out ∧
      (∀ i<s, out (addressOf s modulus+i)=m (addressOf s modulus+i)) ∧
      (∀ i<s, out (addressOf s unitWord+i)=if i=0 then 1 else 0) ∧
      bits out (addressOf s pMinusOne) s ∧
      wordValue out (addressOf s pMinusOne) s=wordValue m (addressOf s modulus) s-1 ∧
      (∀ i<s, out (addressOf s generator+i)=0) ∧
      (∀ k, ¬combineWorkRegister k → away s unitWord k → away s pMinusOne k → away s generator k →
        out k=m k) := by
  obtain ⟨a,ra,ones,oneval,fa⟩ := unitSpec random s (addressOf s unitWord) m hs (addr_large _ _)
    reg.1 (reg.2 _ (by decide) (by decide))
  have unitFrame (k : ℕ) (safe : ¬combineWorkRegister k) (gap : away s unitWord k) : a k=m k :=
    fa k (frame_side safe).1 (frame_side safe).2 gap
  have areg : registers s a := regs_by_frame reg
    (fun k hk safe => unitFrame k safe (.inl (hk.trans_le (addr_large _ _))))
  have modA (i : ℕ) (hi : i<s) : a (addressOf s modulus+i)=m (addressOf s modulus+i) :=
    unitFrame _ (digit_notwork _ _ _) (other_bank (by decide) (by decide) (by decide) hi)
  have aBits : bits a (addressOf s unitWord) s := by
    intro i hi; rw [ones i hi]; split <;> simp
  have roomU : addressOf s unitWord+s≤300+17*s := by dsimp [addressOf,unitWord];omega
  have boundU := unit_bound random s (addressOf s unitWord) (300+17*s) m (addr_large _ _) reg.1
    (reg.2 _ (by decide) (by decide)) init roomU
  have boundA := boundU _ le_rfl _ ra
  obtain ⟨t,b,_,th,rb,scratch,subWindow,breg,_,smallB,minusB,fb⟩ :=
    subtractRich random s a areg hs boundA (sameBits modA bm) aBits (by rwa [sameValue modA]) oneval
  have cloc (i : Fin 6) : (setupMachine random).getD ((setupStart random+24)+i.val) .halt =
      (deterministicCode ((clearWord generator).emit (setupStart random+24))).getD i.val .halt := by
    cases random <;> fin_cases i <;> rfl
  obtain ⟨out,rc,_,_,ln,zeros,lastPtr,ce,fc⟩ := clear_word_with_bound (setupMachine random) (setupStart random+24) s (addressOf s generator)
    generator b (by decide) (addr_large _ _) breg.1 (breg.2 _ (by decide) (by decide)) cloc
  have finalFrame (k : ℕ) (safe : ¬combineWorkRegister k) (gap : away s generator k) : out k=b k :=
    fc k (frame_side safe).1 (frame_side safe).2 gap
  have preserve (bank i : ℕ) (lo : 32≤bank) (ne : generator≠bank) (hi : i<s) :
      out (addressOf s bank+i)=b (addressOf s bank+i) :=
    finalFrame _ (digit_notwork _ _ _) (other_bank (by decide) lo ne hi)
  have prev (bank i : ℕ) (lo : 32≤bank) (ne : pMinusOne≠bank) (hi : i<s) :
      b (addressOf s bank+i)=a (addressOf s bank+i) :=
    fb _ (digit_notwork _ _ _) (other_bank (by decide) lo ne hi)
  have gen : addressOf s generator=300+2*s := by dsimp [addressOf,generator]
  have upper : bounded (300+17*s) b := scratch.2.2.2.2.2.2
  have boundOut := ce _ upper (by omega) _ le_rfl _ rc
  have aPtr := lastPtr hs
  have good : entryScratch s out := by
    apply liftScratch (out:=out) scratch (by rw [aPtr];omega) boundOut
    intro k hk
    have low : k=15 ∨ k=16 ∨ k=17 ∨ k=18 := hk
    exact fc k (by change k≠13;omega) (by change k≠19;omega) (.inl (by omega))
  have tailWindow : segmentBound (setupMachine random) ⟨setupStart random+24,b⟩ (5*s+2) (300+17*s) :=
    ce _ upper (by omega)
  refine ⟨(5*s+3)+t+(5*s+2),out,by omega,appendPath (appendPath ra rb) rc,good,
    join_bound (appendPath ra rb) rc (join_bound ra rb boundU subWindow) tailWindow,ln,
    regs_by_frame breg (fun k hk h => finalFrame k h (.inl (hk.trans_le (addr_large _ _)))),?_,?_,?_,?_,zeros,?_⟩
  · intro i hi
    exact (preserve _ _ (by decide) (by decide) hi).trans ((prev _ _ (by decide) (by decide) hi).trans (modA i hi))
  · intro i hi
    exact (preserve _ _ (by decide) (by decide) hi).trans ((prev _ _ (by decide) (by decide) hi).trans (ones i hi))
  · exact sameBits (fun i hi => preserve _ i (by decide) (by decide) hi) smallB
  · rw [sameValue (fun i hi => preserve pMinusOne i (by decide) (by decide) hi),minusB,sameValue modA]
  · intro k h g1 g2 g3
    exact (finalFrame k h g3).trans ((fb k h g2).trans (unitFrame k h g1))


end TwoSquaresMachine.SetupWords

namespace TwoSquaresMachine.SetupWords
open ANTLocal.IntRAM Assembly Timing Multiplication BankLayout
open ANTLocal.RandomIntRAM (deterministicCode)

private theorem gammaScratch (w u : ℕ) (hu : 0<u) (short : u≤w) (m : Memory)
    (start : entryScratch (2*w+2) m) (hw : m width=(w:ℤ)) (header : m (260+w)=(u:ℤ))
    (bank : m generator=(baseAddress (2*w+2) 1:ℕ)) :
    let s := 2*w+2
    ∀ out, run attemptProgram ⟨91,m⟩ (6*u+5)=some ⟨101,out⟩ →
      entryScratch s out ∧ segmentBound attemptProgram ⟨91,m⟩ (6*u+5) (300+17*s) := by
  let s := 2*w+2
  let a := baseAddress s 1
  let B := 300+17*s
  let z1 := Function.update m inputPtr ((260+w:ℕ):ℤ)
  let z := Function.update z1 argumentWidth (u:ℤ)
  have loc0 : attemptProgram.getD 91 .halt=.arithmetic .add (reg width) (imm 260) (.direct inputPtr) := rfl
  have one : run attemptProgram ⟨91,m⟩ 1=some ⟨92,z1⟩ := by
    apply execNext (n:=0) (t:=⟨91,m⟩) rfl
    simpa [z1,hw,Nat.cast_add,add_comm] using addStep (m:=m) loc0
  have hz : run attemptProgram ⟨91,m⟩ 2=some ⟨93,z⟩ := gamma_header_run w u m hw header
  have hkeep (k : ℕ) (ha : k≠argumentWidth) (hi : k≠inputPtr) : z k=m k := by simp [z,z1,Function.update_apply,ha,hi]
  have src : z inputPtr+1=((261+w:ℕ):ℤ) := by simp [z,z1,argumentWidth,inputPtr,Nat.cast_add];omega
  have limit : z argumentWidth=(u:ℤ) := by simp [z]
  have bb : z generator=(a:ℤ) := (hkeep _ (by decide) (by decide)).trans bank
  have loc (i : Fin 8) : attemptProgram.getD (93+i.val) .halt =
      (deterministicCode ((blocks [bump inputPtr,
        up lane (reg argumentWidth) (blocks [set generator lane (ind inputPtr),bump inputPtr])]).emit 93)).getD i.val .halt := by
    fin_cases i <;> rfl
  have addr : a=300+2*s := rfl
  have gap : 261+w+u≤a := by dsimp [s] at addr;omega
  obtain ⟨b,rload,_,_,_,_,_,pval,loadcap,keep⟩ := load_advance_with_bound attemptProgram 93 u a generator argumentWidth
    (261+w) z (by decide) (by omega) gap (.inr rfl) bb limit src loc
  have bm : bounded B m := start.2.2.2.2.2.2
  have b1 : bounded B z1 := cappedUpdate bm le_rfl _ _ (by change 260+w≤300+17*(2*w+2);omega)
  have bz : bounded B z := cappedUpdate b1 le_rfl _ _ (by change u≤300+17*(2*w+2);omega)
  have bound0 : segmentBound attemptProgram ⟨91,m⟩ 2 B := by
    intro e he v rv;interval_cases e
    · cases rv;exact bm
    · exact Option.some.inj (one.symm.trans rv) ▸ b1
    · exact Option.some.inj (hz.symm.trans rv) ▸ bz
  have bound8 : segmentBound attemptProgram ⟨93,z⟩ (6*u+3) B :=
    loadcap _ bz (by dsimp [B,s] at *;omega)
  have good : entryScratch s b := by
    apply liftScratch (out:=b) start (by rw [pval hu];dsimp [s] at *;omega) (bound8 _ le_rfl _ rload)
    intro k d
    have small : k=15 ∨ k=16 ∨ k=17 ∨ k=18 := d
    exact (keep k (by change k≠13;omega) (by change k≠19;omega) (by change k≠20;omega) (.inl (by omega))).trans
      (hkeep _ (by change k≠4;omega) (by change k≠20;omega))
  have elapsed : 2+(6*u+3)=6*u+5 := by omega
  have r := InputRelocation.append_run hz rload
  rw [elapsed] at r
  dsimp only
  intro out ran
  have same : b=out := congrArg State.memory (Option.some.inj (r.symm.trans ran))
  exact ⟨same ▸ good,elapsed ▸ join_bound hz rload bound0 bound8⟩

end TwoSquaresMachine.SetupWords

namespace TwoSquaresMachine.SetupWords
open ANTLocal.IntRAM Assembly Timing Multiplication BankLayout InputRelocation
open ANTLocal.RandomIntRAM (deterministicCode)

private def dataCell (k : ℕ) := k=productIndex ∨ k=divisionIndex ∨ 64≤k ∨ k=exponentIndex ∨ k=iteration

private theorem nonwork {k : ℕ} (h : dataCell k) :
    ¬combineWorkRegister k ∧ k≠inputPtr ∧ k≠argumentWidth := by
  unfold dataCell productIndex divisionIndex exponentIndex iteration at h
  unfold combineWorkRegister lane ptr xDigit yDigit value carry inputPtr argumentWidth
  omega

private theorem safe_patch {s d len : ℕ} {m out : Memory} (safe : safeData s m) (ad : 64≤d)
    (written : bits out d len)
    (keep : ∀ k, dataCell k → (k<d ∨ d+len≤k) → out k=m k) : safeData s out := by
  refine ⟨(keep _ (Or.inl rfl) (.inl (by change 11<d;omega))) ▸ safe.1,
    (keep _ (.inr (.inl rfl)) (.inl (by change 12<d;omega))) ▸ safe.2.1,?_⟩
  intro k hk
  by_cases inside : d≤k ∧ k<d+len
  · have eq : k=d+(k-d) := by omega
    simpa only [←eq] using written (k-d) (by omega)
  · have high : 64≤k := (addr_large s modulus).trans hk
    rw [keep k (.inr (.inr (.inl high))) (by omega)]
    exact safe.2.2 k hk

private theorem counterCell {k : ℕ} (h : k=exponentIndex ∨ k=iteration ∨ k=productIndex ∨ k=divisionIndex) :
    dataCell k := by rcases h with rfl|rfl|rfl|rfl <;> unfold dataCell <;> decide

private theorem counter_patch {s d len : ℕ} {m out : Memory} (h : entryCounters s m) (big : 64≤d)
    (keep : ∀ k, dataCell k → (k<d ∨ d+len≤k) → out k=m k) : entryCounters s out := by
  intro k hk
  have low := (counter_sizes hk).2.1
  rw [keep _ (counterCell hk) (.inl (by omega))]
  exact h _ hk

private theorem counters_keep {s : ℕ} {m out : Memory} (prev : entryCounters s m)
    (keep : ∀ k, ¬combineWorkRegister k → away s unitWord k → away s pMinusOne k →
      away s generator k → out k=m k) : entryCounters s out := by
  intro k hk
  have low := (counter_sizes hk).2.1
  have nw := (nonwork (counterCell hk)).1
  have clear (bank : ℕ) : away s bank k := Or.inl (by have := addr_large s bank;omega)
  rw [keep _ nw (clear _) (clear _) (clear _)]
  exact prev _ hk

private theorem pc47 (random : Bool) : displacement random+43=setupStart random-14 := by
  cases random <;> rfl

private theorem canonical_modulus_safe (random : Bool) (p g : ℕ) (hg : g≤p) :
    let P := setupMachine random
    let args : List ℤ := if random then [p] else [p,g]
    let n := (serialize args).length
    let w := (binaryDigits p).length
    let s := 2*w+2
    ∀ m, run P ⟨0,inputMemory args⟩
      (displacement random+(5*(n-2)+1)+38+(5*s+2)+(6*w+3))=some ⟨setupStart random,m⟩ →
      safeData s m ∧ entryCounters s m := by
  dsimp only
  let P := setupMachine random
  let args : List ℤ := if random then [p] else [p,g]
  let n := (serialize args).length
  let w := (binaryDigits p).length
  let s := 2*w+2
  let a := baseAddress s 0
  let pc := displacement random+43
  have loc (j : ℕ) (hj : j<displacement random+43) : P.getD j .halt=(deterministicCode ((setup random).emit 0)).getD j .halt := by
    by_cases h : random=true
    · subst random; have f (i : Fin 45) : P.getD i.val .halt=(deterministicCode ((setup true).emit 0)).getD i.val .halt :=
        by fin_cases i <;> rfl
      exact f ⟨j,hj⟩
    · have z : random=false := Bool.eq_false_iff.mpr h
      subst random; have f (i : Fin 47) : P.getD i.val .halt=(deterministicCode ((setup false).emit 0)).getD i.val .halt :=
        by fin_cases i <;> rfl
      exact f ⟨j,hj⟩
  obtain ⟨m,run47,ws,ss,_,banks,raw⟩ := modulus_payload P 0 random p g
    (fun j hj => by simpa only [Nat.zero_add] using loc j hj)
  obtain ⟨m',r47,safe,counters⟩ := startup_data P random p g hg loc
  have reach : run P ⟨0,inputMemory args⟩ (displacement random+(5*(n-2)+1)+38)=some ⟨pc,m⟩ := by
    simpa only [Nat.zero_add] using run47
  have eq : m'=m := congrArg State.memory (Option.some.inj (r47.symm.trans reach))
  subst m'
  have addr : a=300+s := by simp [a,baseAddress]
  have big : 64≤a := by omega
  have hclear (i : Fin 6) : P.getD (pc+i.val) .halt=(deterministicCode ((clearWord modulus).emit pc)).getD i.val .halt :=
    by cases random <;> fin_cases i <;> rfl
  obtain ⟨v,clear,bv,_,_,zeros,keepV⟩ := clear_word_run P pc s a modulus m (by decide) big ss (banks 0 (by decide)) hclear
  have sv : safeData s v := safe_patch safe big (fun i hi => Or.inl (zeros i hi))
    (fun k ck gap => keepV k (frame_side (nonwork ck).1).1 (frame_side (nonwork ck).1).2 gap)
  have cv := counter_patch (len:=s) counters big (fun k ck gap =>
    keepV k (frame_side (nonwork ck).1).1 (frame_side (nonwork ck).1).2 gap)
  have vw : v width=(w:ℤ) := (keepV _ (by decide) (by decide) (.inl (by change 3<a;omega))).trans ws
  have hload (i : Fin 8) : P.getD (pc+6+i.val) .halt =
      (deterministicCode ((blocks [put inputPtr (imm (259 : ℕ)),
        up lane (reg width) (blocks [set modulus lane (ind inputPtr), bump inputPtr])]).emit (pc+6))).getD i.val .halt :=
    by cases random <;> fin_cases i <;> rfl
  have gap : 259+w≤a := by change a=300+(2*w+2) at addr;omega
  obtain ⟨b,load,_,_,_,_,copied,keepB⟩ := load_word_run P (pc+6) w a modulus width 259 v
    (by decide) (by decide) gap (.inl rfl) bv vw hload
  have dat (i : ℕ) (hi : i<w) : b (a+i)=((binaryDigits p).getD i 0:ℤ) :=
    (copied i hi).trans ((keepV _ (by change 259+i≠13;omega) (by change 259+i≠19;omega)
      (.inl (by omega))).trans (raw i hi))
  have bwrite : bits b a w := fun i hi => (dat i hi) ▸ canonical_bit p i hi
  have sb := safe_patch sv big bwrite
    (fun k ck gap => keepB k (frame_side (nonwork ck).1).1 (frame_side (nonwork ck).1).2 (nonwork ck).2.1 gap)
  have cb := counter_patch (len:=w) cv big (fun k ck gap =>
    keepB k (frame_side (nonwork ck).1).1 (frame_side (nonwork ck).1).2 (nonwork ck).2.1 gap)
  have elapsed := appendPath (appendPath reach clear) load
  have addrRet : pc+6+8=setupStart random := by cases random <;> rfl
  rw [addrRet] at elapsed
  intro result hr
  have eqMem : b=result := congrArg State.memory (Option.some.inj (elapsed.symm.trans hr))
  subst result
  exact ⟨sb,cb⟩

private theorem constants_keep_safe {s : ℕ} {m out : Memory} (previous : safeData s m)
    (ones : ∀ i<s, out (addressOf s unitWord+i)=if i=0 then 1 else 0)
    (minus : bits out (addressOf s pMinusOne) s)
    (zeroGen : ∀ i<s, out (addressOf s generator+i)=0)
    (keep : ∀ k, ¬combineWorkRegister k → away s unitWord k → away s pMinusOne k →
      away s generator k → out k=m k) : safeData s out := by
  have low (k : ℕ) (hk : k<64) (ck : dataCell k) : out k=m k :=
    keep k (nonwork ck).1 (.inl (hk.trans_le (addr_large _ _))) (.inl (hk.trans_le (addr_large _ _)))
      (.inl (hk.trans_le (addr_large _ _)))
  refine ⟨(low _ (by decide) (Or.inl rfl)) ▸ previous.1,
    (low _ (by decide) (.inr (.inl rfl))) ▸ previous.2.1,?_⟩
  intro k hk
  have locate (bank : ℕ) (h : ¬away s bank k) :
      k=addressOf s bank+(k-addressOf s bank) ∧ k-addressOf s bank<s := by
    unfold away at h;omega
  by_cases u : away s unitWord k
  · by_cases pm : away s pMinusOne k
    · by_cases g : away s generator k
      · rw [keep k (notwork_large (le_trans (by decide : 32≤64) ((addr_large s modulus).trans hk))) u pm g]
        exact previous.2.2 k hk
      · obtain ⟨eq,hi⟩ := locate _ g
        exact Or.inl (by simpa only [←eq] using zeroGen _ hi)
    · obtain ⟨eq,hi⟩ := locate _ pm
      simpa only [←eq] using minus _ hi
  · obtain ⟨eq,hi⟩ := locate _ u
    have v := ones _ hi
    rw [←eq] at v; rw [v];split <;> simp

end TwoSquaresMachine.SetupWords

namespace TwoSquaresMachine.SetupWords
open ANTLocal.IntRAM Assembly Timing Multiplication BankLayout

private theorem below_banks_rich (k s : ℕ) (h : k<300+s) (b : ℕ) (hb : 32≤b) :
    away s b k := by
  left
  unfold addressOf
  have le : s≤(b-31)*s := by simpa using Nat.mul_le_mul_right s (show 1≤b-31 by omega)
  omega

/-- Running from the book's canonical two-integer input, the entire finite
setup reaches the modular powering entry with all four relevant binary words
holding their intended values: p, gamma, 1, and p-1. All high cells are binary and both inner loop counters are nonnegative. -/
theorem attempt_setup_bounded_trace (p g : ℕ) (hp : 0<p) (hg : g≤p) :
    let w := (binaryDigits p).length
    let u := (binaryDigits g).length
    let s := 2*w+2
    let n := (serialize [(p:ℤ),(g:ℤ)]).length
    ∃ ticks out,
      ticks ≤ 4+(5*(n-2)+1)+38+(5*s+2)+(6*w+3)+(25*s+8)+(6*u+5) ∧
      run attemptProgram ⟨0,inputMemory [(p:ℤ),(g:ℤ)]⟩ ticks=some ⟨(setup false).length,out⟩ ∧
      (∀ e≤ticks, ∀ v, run attemptProgram ⟨0,inputMemory [(p:ℤ),(g:ℤ)]⟩ e=some v → ∀ k, (v.memory k).natAbs≤40000*(w+1)) ∧ registers s out ∧ entryScratch s out ∧ (safeData s out ∧ entryCounters s out ∧ 0≤out lane ∧ out lane≤(s:ℤ)) ∧ out width=(w:ℤ) ∧ out roundLimit=((s+1:ℕ):ℤ) ∧
      (bits out (addressOf s modulus) s ∧ wordValue out (addressOf s modulus) s=(p:ℤ)) ∧
      (bits out (addressOf s generator) s ∧ wordValue out (addressOf s generator) s=(g:ℤ)) ∧
      (bits out (addressOf s unitWord) s ∧ wordValue out (addressOf s unitWord) s=1) ∧
      (bits out (addressOf s pMinusOne) s ∧ wordValue out (addressOf s pMinusOne) s=(p:ℤ)-1) := by
  let w := (binaryDigits p).length
  let u := (binaryDigits g).length
  let s := 2*w+2
  let n := (serialize [(p:ℤ),(g:ℤ)]).length
  have su : u≤w := serialized_width_mono hg
  have positive : 0<s := by dsimp [s]; omega
  obtain ⟨m,runTo61,reg0,w0,r0,pbits,pval,head,digits⟩ := attempt_modulus_and_input p g hg
  have bm : bounded (300+17*s) m := by
    apply canonical_modulus_store_bound false p g hg (38+(5*s+2)+(6*w+3)) le_rfl ⟨61,m⟩
    change run attemptProgram ⟨0,inputMemory [(p:ℤ),(g:ℤ)]⟩ (4+(5*(n-2)+1)+(38+(5*s+2)+(6*w+3)))=some ⟨61,m⟩
    simpa only [Nat.add_assoc] using runTo61
  obtain ⟨t,b,tb,rb,scratch,subCap,_,breg,mp,ones,mbits,mval,cleared,f⟩ :=
    constantsRich false s m positive reg0 bm pbits (by rw [pval]; exact_mod_cast hp)
  have lo (k : ℕ) (low : k<300+s) (hk : ¬combineWorkRegister k) : b k=m k :=
    f k hk (below_banks_rich k s low _ (by decide)) (below_banks_rich k s low _ (by decide))
      (below_banks_rich k s low _ (by decide))
  have head' : b (260+w)=(u:ℤ) :=
    (lo _ (by dsimp [s];omega) (notwork_large (by omega))).trans head
  have gamma' (i : ℕ) (hi : i<u) : b (261+w+i)=((binaryDigits g).getD i 0:ℤ) :=
    (lo _ (by dsimp [s];omega) (notwork_large (by omega))).trans (digits i hi)
  have wb : b width=(w:ℤ) :=
    (lo _ (by change 3<300+s;omega) (by unfold combineWorkRegister; decide)).trans w0
  have roundB : b roundLimit=((s+1:ℕ):ℤ) :=
    (lo _ (by change 10<300+s;omega) (by unfold combineWorkRegister; decide)).trans r0
  have gammaAddr : addressOf s generator=baseAddress s 1 := address_layout s 1
  obtain ⟨out,last,laneValue,_,gbits,gzero,gval,fr⟩ := attempt_loads_generator (g:ℤ) w b wb su
    head' gamma' (by change b generator=(baseAddress s 1 : ℕ); rw [←gammaAddr]; exact breg.2 generator (by decide) (by decide))
    (by exact gammaAddr ▸ cleared)
  have lowReg (k : ℕ) (hk : k<64) (kl : k≠lane) (kp : k≠ptr) (ki : k≠inputPtr)
      (ka : k≠argumentWidth) : out k=b k :=
    fr k kl kp ki ka (.inl (gammaAddr ▸ hk.trans_le (addr_large s generator)))
  have rg : registers s out := by
    refine ⟨(lowReg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans breg.1,?_⟩
    intro bank l h
    exact (lowReg _ (by omega) (by change bank≠13;omega) (by change bank≠19;omega)
      (by change bank≠20;omega) (by change bank≠4;omega)).trans (breg.2 _ l h)
  have unchanged (bank i : ℕ) (l : 32≤bank) (d : generator≠bank) (hi : i<s) :
      out (addressOf s bank+i)=b (addressOf s bank+i) := by
    let j := addressOf s bank+i
    have hj : 64≤j := by dsimp [j]; have := addr_large s bank; omega
    apply fr j (by change j≠13;omega) (by change j≠19;omega) (by change j≠20;omega) (by change j≠4;omega)
    rcases other_bank (s:=s) (dst:=generator) (i:=i) (by decide) l d hi with less|more
    · exact Or.inl (gammaAddr ▸ less)
    · right
      change baseAddress s 1 + u ≤ j
      rw [←gammaAddr]
      have us : u≤s := by dsimp [s];omega
      exact (Nat.add_le_add_left us _).trans more
  have modEq (i : ℕ) (hi : i<s) : out (addressOf s modulus+i)=m (addressOf s modulus+i) :=
    (unchanged _ _ (by decide) (by decide) hi).trans (mp i hi)
  have gBits : bits out (baseAddress s 1) s := by
    intro i hi
    by_cases il : i<u
    · have hb : out (baseAddress s 1+i)=((binaryDigits g).getD i 0:ℤ) := gbits i il
      rw [hb]; exact canonical_bit _ _ il
    · exact Or.inl (gzero i (show u ≤ i by omega) hi)
  have unitDigits (i : ℕ) (hi : i<s) : out (addressOf s unitWord+i)=if i=0 then 1 else 0 :=
    (unchanged _ _ (by decide) (by decide) hi).trans (ones i hi)
  obtain ⟨sm,cm⟩ := canonical_modulus_safe false p g hg m runTo61
  have sb : safeData s b := constants_keep_safe sm ones mbits cleared f
  have afterGen : safeData s out := by
    apply safe_patch (d:=baseAddress s 1) (len:=s) sb (gammaAddr ▸ addr_large s generator) gBits
    intro k ck gap
    apply fr k (frame_side (nonwork ck).1).1 (frame_side (nonwork ck).1).2 (nonwork ck).2.1 (nonwork ck).2.2
    rcases gap with a|b
    · exact .inl a
    · exact .inr ((Nat.add_le_add_left (show u ≤ s by dsimp [s];omega) _).trans b)
  have cm' := counters_keep cm f
  have cg : entryCounters s out := by
    apply counter_patch (len:=u) cm' (gammaAddr ▸ addr_large s generator)
    intro k ck gap
    exact fr k (frame_side (nonwork ck).1).1 (frame_side (nonwork ck).1).2 (nonwork ck).2.1 (nonwork ck).2.2 gap
  have ui : 0<u := by
    dsimp [u,binaryDigits];split
    · decide
    · rename_i nz;exact List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr nz)
  have ⟨good,gCap⟩ := gammaScratch w u ui su b scratch wb head'
    (by change b generator=(baseAddress s 1:ℕ);rw [←gammaAddr];exact breg.2 _ (by decide) (by decide)) out last

  have pre : segmentBound attemptProgram ⟨0,inputMemory [(p:ℤ),(g:ℤ)]⟩
      (4+(5*(n-2)+1)+38+(5*s+2)+(6*w+3)) (40000*(w+1)) := by
    have h := pre_modulus_bound false p g hg
    change segmentBound attemptProgram ⟨0,inputMemory [(p:ℤ),(g:ℤ)]⟩ (4+(5*(n-2)+1)+(38+(5*s+2)+(6*w+3))) (40000*(w+1)) at h
    simpa only [Nat.add_assoc] using h
  have inflate : 300+17*s≤40000*(w+1) := by dsimp [s];omega
  have all := join_bound (appendPath runTo61 rb) last
    (join_bound runTo61 rb pre (grow_window subCap inflate)) (grow_window gCap inflate)
  have ln : out lane=(u:ℤ) := laneValue
  refine ⟨_+t+(6*u+5),out,Nat.add_le_add_right (Nat.add_le_add_left tb _) _,
    appendPath (appendPath runTo61 rb) last,all,rg,good,⟨afterGen,cg,by rw [ln];positivity,by rw [ln];exact_mod_cast (show u ≤ s by dsimp [s];omega)⟩,
    (lowReg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans wb,
    (lowReg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans roundB,
    ⟨sameBits modEq pbits,(sameValue modEq).trans pval⟩,?_,?_,?_⟩
  · rw [gammaAddr]
    refine ⟨gBits,?_⟩
    exact (encode_value out gBits).trans (congrArg Nat.cast gval)
  · refine ⟨fun i hi => by rw [unitDigits i hi]; split <;> simp,?_⟩
    exact unit_value (2*w+1) out _ unitDigits
  · let eq := fun i hi => unchanged pMinusOne i (by decide) (by decide) hi
    exact ⟨sameBits eq mbits,(sameValue eq).trans (mval.trans (congrArg (·-1) pval))⟩


end TwoSquaresMachine.SetupWords

namespace TwoSquaresMachine.SetupWords
open ANTLocal.IntRAM Assembly Timing Multiplication BankLayout
open ANTLocal.RandomIntRAM (deterministicCode)

/-- The actual initialized random RAM reaches its rejection loop with the
entire modulus, the zero generator, one, and p-1 stored as binary words. All high cells are binary and both inner loop counters are nonnegative. -/
theorem randomized_setup_bounded_trace (p : ℕ) (hp : 0<p) :
    let w := (binaryDigits p).length
    let s := 2*w+2
    let n := (serialize [(p:ℤ)]).length
    ∃ ticks out,
      ticks ≤ 2+(5*(n-2)+1)+38+(5*s+2)+(6*w+3)+(25*s+8) ∧
      (RandomIntRAM.runSegment randomizedProgram (RandomIntRAM.initial [(p:ℤ)]) ticks =
        PMF.pure ⟨⟨(setup true).length,out⟩,.running,ticks⟩ ∧
       run (deterministicCode randomizedProgram) ⟨0,inputMemory [(p:ℤ)]⟩ ticks=some ⟨(setup true).length,out⟩) ∧
      (∀ e≤ticks, ∀ v, run (deterministicCode randomizedProgram) ⟨0,inputMemory [(p:ℤ)]⟩ e=some v → ∀ k, (v.memory k).natAbs≤40000*(w+1)) ∧ registers s out ∧ entryScratch s out ∧ (safeData s out ∧ entryCounters s out ∧ 0≤out lane ∧ out lane≤(s:ℤ)) ∧ out width=(w:ℤ) ∧ out roundLimit=((s+1:ℕ):ℤ) ∧
      (bits out (addressOf s modulus) s ∧ wordValue out (addressOf s modulus) s=(p:ℤ)) ∧
      (∀ i<s, out (addressOf s generator+i)=0) ∧
      (bits out (addressOf s unitWord) s ∧ wordValue out (addressOf s unitWord) s=1) ∧
      (bits out (addressOf s pMinusOne) s ∧ wordValue out (addressOf s pMinusOne) s=(p:ℤ)-1) := by
  let P := deterministicCode randomizedProgram
  let w := (binaryDigits p).length
  let s := 2*w+2
  let n := (serialize [(p:ℤ)]).length
  let a := baseAddress s 0
  have addr : a=300+s := by simp [a,baseAddress]
  have big : 64≤a := by omega
  have hloc (i : Fin 45) : P.getD i.val .halt=(deterministicCode ((setup true).emit 0)).getD i.val .halt := by
    fin_cases i <;> rfl
  obtain ⟨m,r45,w45,s45,lim45,d45,payload⟩ := modulus_payload P 0 true p 0
    (fun i hi => by simpa only [Nat.zero_add] using hloc ⟨i,hi⟩)
  have hclear (i : Fin 6) : P.getD (45+i.val) .halt=(deterministicCode ((clearWord modulus).emit 45)).getD i.val .halt :=
    by fin_cases i <;> rfl
  obtain ⟨v,clear,bv,_,_,zeros,keepV⟩ := clear_word_run P 45 s a modulus m (by decide) big s45 (d45 0 (by decide)) hclear
  have vw : v width=(w:ℤ) := (keepV _ (by decide) (by decide) (.inl (by change 3<a;omega))).trans w45
  have hload (i : Fin 8) : P.getD (51+i.val) .halt =
      (deterministicCode ((blocks [put inputPtr (imm (259 : ℕ)),
        up lane (reg width) (blocks [set modulus lane (ind inputPtr), bump inputPtr])]).emit 51)).getD i.val .halt :=
    by fin_cases i <;> rfl
  have gap : 259+w≤a := by change a=300+(2*w+2) at addr;omega
  obtain ⟨b,load,_,wb,_,_,copied,keepB⟩ := load_word_run P 51 w a modulus width 259 v
    (by decide) (by decide) gap (.inl rfl) bv vw hload
  have low (j : ℕ) (hj : j<a) (l : j≠lane) (q : j≠ptr) (ip : j≠inputPtr) : b j=m j :=
    (keepB j l q ip (.inl hj)).trans (keepV j l q (.inl hj))
  have breg : registers s b := by
    apply physical_regs
    · exact (low _ (by change 5<a;omega) (by decide) (by decide) (by decide)).trans s45
    · intro j hj
      exact (low _ (by change 32+j<a;omega) (by change 32+j≠13;omega)
        (by change 32+j≠19;omega) (by change 32+j≠20;omega)).trans (d45 j hj)
  have dat (i : ℕ) (hi : i<w) : b (a+i)=((binaryDigits p).getD i 0:ℤ) :=
    (copied i hi).trans ((keepV (259+i) (by change 259+i≠13;omega) (by change 259+i≠19;omega)
      (.inl (by omega))).trans (payload i hi))
  have tail (i : ℕ) (lo' : w ≤ i) (hi : i<s) : b (a+i)=0 :=
    (keepB _ (by change a+i≠13;omega) (by change a+i≠19;omega) (by change a+i≠20;omega)
      (.inr (by omega))).trans (zeros i hi)
  have binary : bits b a s := by
    intro i hi
    by_cases iw : i<w
    · rw [dat i iw]; exact canonical_bit _ _ iw
    · exact Or.inl (tail i (by omega) hi)
  have val : wordValue b a s=(p:ℤ) :=
    (encode_value b binary).trans (congrArg Nat.cast (BankLayout.word_value p (show w ≤ s by dsimp [s];omega) dat tail))
  have dd : addressOf s modulus=a := address_layout s 0
  have val' : wordValue b (addressOf s modulus) s=(p:ℤ) := dd ▸ val
  have start : run P ⟨0,inputMemory [(p:ℤ)]⟩ (2+(5*(n-2)+1)+38) = some ⟨45,m⟩ := r45
  have bb0 : bounded (300+17*s) b := by
    apply canonical_modulus_store_bound true p 0 (Nat.zero_le _) (38+(5*s+2)+(6*w+3)) le_rfl ⟨59,b⟩
    change run P ⟨0,inputMemory [(p:ℤ)]⟩ (2+(5*(n-2)+1)+(38+(5*s+2)+(6*w+3)))=some ⟨59,b⟩
    simpa only [Nat.add_assoc] using appendPath (appendPath start clear) load
  obtain ⟨t,out,tb,rfin,scratch,subCap,ln,reg,mp,ones,mbits,mval,zg,fr⟩ :=
    constantsRich true s b (by dsimp [s];omega) breg bb0 (dd ▸ binary) (by rw [val'];exact_mod_cast hp)
  have stable (k : ℕ) (hk : k<64) (safe : ¬combineWorkRegister k) : out k=b k :=
    fr k safe (.inl (hk.trans_le (addr_large _ _))) (.inl (hk.trans_le (addr_large _ _)))
      (.inl (hk.trans_le (addr_large _ _)))
  have limit : b roundLimit=((s+1:ℕ):ℤ) :=
    (low _ (by change 10<a;omega) (by decide) (by decide) (by decide)).trans lim45
  obtain ⟨sb,cb⟩ := canonical_modulus_safe true p 0 (Nat.zero_le _) b
    (appendPath (appendPath start clear) load)
  have afterInit : safeData s out := constants_keep_safe sb ones mbits zg fr
  have ran := appendPath (appendPath (appendPath start clear) load) rfin

  have pre : segmentBound P ⟨0,inputMemory [(p:ℤ)]⟩
      (2+(5*(n-2)+1)+38+(5*s+2)+(6*w+3)) (40000*(w+1)) := by
    have h := pre_modulus_bound true p 0 (Nat.zero_le _)
    change segmentBound P ⟨0,inputMemory [(p:ℤ)]⟩ (2+(5*(n-2)+1)+(38+(5*s+2)+(6*w+3))) (40000*(w+1)) at h
    simpa only [Nat.add_assoc] using h
  have inflate : 300+17*s≤40000*(w+1) := by dsimp [s];omega
  have all := join_bound (appendPath (appendPath start clear) load) rfin pre (grow_window subCap inflate)
  have endpc : setupStart true+30=(setup true).length := by decide
  refine ⟨_,out,Nat.add_le_add_left tb _,
    ⟨by simpa only [Nat.zero_add,RandomIntRAM.initial,endpc] using Timing.runSegment_of_projection _ _ _ 0 _ ran,
     by simpa only [endpc] using ran⟩,
    all,reg,scratch,⟨afterInit,counters_keep cb fr,by rw [ln];positivity,le_of_eq ln⟩,(stable _ (by decide) (by unfold combineWorkRegister;decide)).trans wb,
    (stable _ (by decide) (by unfold combineWorkRegister;decide)).trans limit,
    ⟨sameBits mp (dd ▸ binary),(sameValue mp).trans val'⟩,zg,?_,⟨mbits,mval.trans (congrArg (·-1) val')⟩⟩
  exact ⟨fun i hi => by rw [ones i hi]; split <;> simp,unit_value (2*w+1) out _ ones⟩


end TwoSquaresMachine.SetupWords

namespace TwoSquaresMachine.SetupWords
open ANTLocal.IntRAM Assembly Timing Multiplication BankLayout
open ANTLocal.RandomIntRAM (deterministicCode)
theorem attempt_setup_arithmetic_entry (p g : ℕ) (hp : 0<p) (hg : g≤p) :
    let w := (binaryDigits p).length
    let u := (binaryDigits g).length
    let s := 2*w+2
    let n := (serialize [(p:ℤ),(g:ℤ)]).length
    ∃ ticks out,
      ticks ≤ 4+(5*(n-2)+1)+38+(5*s+2)+(6*w+3)+(25*s+8)+(6*u+5) ∧
      run attemptProgram ⟨0,inputMemory [(p:ℤ),(g:ℤ)]⟩ ticks=some ⟨(setup false).length,out⟩ ∧
      registers s out ∧ entryScratch s out ∧ (safeData s out ∧ entryCounters s out ∧ 0≤out lane ∧ out lane≤(s:ℤ)) ∧ out width=(w:ℤ) ∧ out roundLimit=((s+1:ℕ):ℤ) ∧
      (bits out (addressOf s modulus) s ∧ wordValue out (addressOf s modulus) s=(p:ℤ)) ∧
      (bits out (addressOf s generator) s ∧ wordValue out (addressOf s generator) s=(g:ℤ)) ∧
      (bits out (addressOf s unitWord) s ∧ wordValue out (addressOf s unitWord) s=1) ∧
      (bits out (addressOf s pMinusOne) s ∧ wordValue out (addressOf s pMinusOne) s=(p:ℤ)-1) := by
  obtain ⟨t,out,clock,run,_,rest⟩ := attempt_setup_bounded_trace p g hp hg
  exact ⟨t,out,clock,run,rest⟩

theorem randomized_setup_arithmetic_entry (p : ℕ) (hp : 0<p) :
    let w := (binaryDigits p).length
    let s := 2*w+2
    let n := (serialize [(p:ℤ)]).length
    ∃ ticks out,
      ticks ≤ 2+(5*(n-2)+1)+38+(5*s+2)+(6*w+3)+(25*s+8) ∧
      RandomIntRAM.runSegment randomizedProgram (RandomIntRAM.initial [(p:ℤ)]) ticks =
        PMF.pure ⟨⟨(setup true).length,out⟩,.running,ticks⟩ ∧
      registers s out ∧ entryScratch s out ∧ (safeData s out ∧ entryCounters s out ∧ 0≤out lane ∧ out lane≤(s:ℤ)) ∧ out width=(w:ℤ) ∧ out roundLimit=((s+1:ℕ):ℤ) ∧
      (bits out (addressOf s modulus) s ∧ wordValue out (addressOf s modulus) s=(p:ℤ)) ∧
      (∀ i<s, out (addressOf s generator+i)=0) ∧
      (bits out (addressOf s unitWord) s ∧ wordValue out (addressOf s unitWord) s=1) ∧
      (bits out (addressOf s pMinusOne) s ∧ wordValue out (addressOf s pMinusOne) s=(p:ℤ)-1) := by
  obtain ⟨t,out,clock,⟨run,_⟩,_,rest⟩ := randomized_setup_bounded_trace p hp
  exact ⟨t,out,clock,run,rest⟩

end TwoSquaresMachine.SetupWords

namespace TwoSquaresMachine.SetupWords
open ANTLocal.IntRAM Assembly Timing Multiplication BankLayout

private theorem below_banks (k s : ℕ) (h : k<300+s) (b : ℕ) (hb : 32≤b) :
    away s b k := by
  left
  unfold addressOf
  have le : s≤(b-31)*s := by simpa using Nat.mul_le_mul_right s (show 1≤b-31 by omega)
  omega

/-- Running from the book's canonical two-integer input, the entire finite
setup reaches the modular powering entry with all four relevant binary words
holding their intended values: p, gamma, 1, and p-1. All high cells are binary and both inner loop counters are nonnegative. -/
theorem attempt_setup_values_and_storage (p g : ℕ) (hp : 0<p) (hg : g≤p) :
    let w := (binaryDigits p).length
    let u := (binaryDigits g).length
    let s := 2*w+2
    let n := (serialize [(p:ℤ),(g:ℤ)]).length
    ∃ ticks out,
      ticks ≤ 4+(5*(n-2)+1)+38+(5*s+2)+(6*w+3)+(25*s+8)+(6*u+5) ∧
      run attemptProgram ⟨0,inputMemory [(p:ℤ),(g:ℤ)]⟩ ticks=some ⟨(setup false).length,out⟩ ∧
      registers s out ∧ (safeData s out ∧ entryCounters s out ∧ 0≤out lane ∧ out lane≤(s:ℤ)) ∧ out width=(w:ℤ) ∧ out roundLimit=((s+1:ℕ):ℤ) ∧
      (bits out (addressOf s modulus) s ∧ wordValue out (addressOf s modulus) s=(p:ℤ)) ∧
      (bits out (addressOf s generator) s ∧ wordValue out (addressOf s generator) s=(g:ℤ)) ∧
      (bits out (addressOf s unitWord) s ∧ wordValue out (addressOf s unitWord) s=1) ∧
      (bits out (addressOf s pMinusOne) s ∧ wordValue out (addressOf s pMinusOne) s=(p:ℤ)-1) := by
  let w := (binaryDigits p).length
  let u := (binaryDigits g).length
  let s := 2*w+2
  let n := (serialize [(p:ℤ),(g:ℤ)]).length
  have su : u≤w := serialized_width_mono hg
  have positive : 0<s := by dsimp [s]; omega
  obtain ⟨m,runTo61,reg0,w0,r0,pbits,pval,head,digits⟩ := attempt_modulus_and_input p g hg
  obtain ⟨t,b,tb,rb,breg,mp,ones,mbits,mval,cleared,f⟩ :=
    attempt_prepare_constants s m positive reg0 pbits (by rw [pval]; exact_mod_cast hp)
  have lo (k : ℕ) (low : k<300+s) (hk : ¬combineWorkRegister k) : b k=m k :=
    f k hk (below_banks k s low _ (by decide)) (below_banks k s low _ (by decide))
      (below_banks k s low _ (by decide))
  have head' : b (260+w)=(u:ℤ) :=
    (lo _ (by dsimp [s];omega) (notwork_large (by omega))).trans head
  have gamma' (i : ℕ) (hi : i<u) : b (261+w+i)=((binaryDigits g).getD i 0:ℤ) :=
    (lo _ (by dsimp [s];omega) (notwork_large (by omega))).trans (digits i hi)
  have wb : b width=(w:ℤ) :=
    (lo _ (by change 3<300+s;omega) (by unfold combineWorkRegister; decide)).trans w0
  have roundB : b roundLimit=((s+1:ℕ):ℤ) :=
    (lo _ (by change 10<300+s;omega) (by unfold combineWorkRegister; decide)).trans r0
  have gammaAddr : addressOf s generator=baseAddress s 1 := address_layout s 1
  obtain ⟨out,last,laneValue,_,gbits,gzero,gval,fr⟩ := attempt_loads_generator (g:ℤ) w b wb su
    head' gamma' (by change b generator=(baseAddress s 1 : ℕ); rw [←gammaAddr]; exact breg.2 generator (by decide) (by decide))
    (by exact gammaAddr ▸ cleared)
  have lowReg (k : ℕ) (hk : k<64) (kl : k≠lane) (kp : k≠ptr) (ki : k≠inputPtr)
      (ka : k≠argumentWidth) : out k=b k :=
    fr k kl kp ki ka (.inl (gammaAddr ▸ hk.trans_le (addr_large s generator)))
  have rg : registers s out := by
    refine ⟨(lowReg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans breg.1,?_⟩
    intro bank l h
    exact (lowReg _ (by omega) (by change bank≠13;omega) (by change bank≠19;omega)
      (by change bank≠20;omega) (by change bank≠4;omega)).trans (breg.2 _ l h)
  have unchanged (bank i : ℕ) (l : 32≤bank) (d : generator≠bank) (hi : i<s) :
      out (addressOf s bank+i)=b (addressOf s bank+i) := by
    let j := addressOf s bank+i
    have hj : 64≤j := by dsimp [j]; have := addr_large s bank; omega
    apply fr j (by change j≠13;omega) (by change j≠19;omega) (by change j≠20;omega) (by change j≠4;omega)
    rcases other_bank (s:=s) (dst:=generator) (i:=i) (by decide) l d hi with less|more
    · exact Or.inl (gammaAddr ▸ less)
    · right
      change baseAddress s 1 + u ≤ j
      rw [←gammaAddr]
      have us : u≤s := by dsimp [s];omega
      exact (Nat.add_le_add_left us _).trans more
  have modEq (i : ℕ) (hi : i<s) : out (addressOf s modulus+i)=m (addressOf s modulus+i) :=
    (unchanged _ _ (by decide) (by decide) hi).trans (mp i hi)
  have gBits : bits out (baseAddress s 1) s := by
    intro i hi
    by_cases il : i<u
    · have hb : out (baseAddress s 1+i)=((binaryDigits g).getD i 0:ℤ) := gbits i il
      rw [hb]; exact canonical_bit _ _ il
    · exact Or.inl (gzero i (show u ≤ i by omega) hi)
  have unitDigits (i : ℕ) (hi : i<s) : out (addressOf s unitWord+i)=if i=0 then 1 else 0 :=
    (unchanged _ _ (by decide) (by decide) hi).trans (ones i hi)
  obtain ⟨sm,cm⟩ := canonical_modulus_safe false p g hg m runTo61
  have sb : safeData s b := constants_keep_safe sm ones mbits cleared f
  have afterGen : safeData s out := by
    apply safe_patch (d:=baseAddress s 1) (len:=s) sb (gammaAddr ▸ addr_large s generator) gBits
    intro k ck gap
    apply fr k (frame_side (nonwork ck).1).1 (frame_side (nonwork ck).1).2 (nonwork ck).2.1 (nonwork ck).2.2
    rcases gap with a|b
    · exact .inl a
    · exact .inr ((Nat.add_le_add_left (show u ≤ s by dsimp [s];omega) _).trans b)
  have cm' := counters_keep cm f
  have cg : entryCounters s out := by
    apply counter_patch (len:=u) cm' (gammaAddr ▸ addr_large s generator)
    intro k ck gap
    exact fr k (frame_side (nonwork ck).1).1 (frame_side (nonwork ck).1).2 (nonwork ck).2.1 (nonwork ck).2.2 gap
  have ln : out lane=(u:ℤ) := laneValue
  refine ⟨_+t+(6*u+5),out,Nat.add_le_add_right (Nat.add_le_add_left tb _) _,
    appendPath (appendPath runTo61 rb) last,rg,⟨afterGen,cg,by rw [ln];positivity,by rw [ln];exact_mod_cast (show u ≤ s by dsimp [s];omega)⟩,
    (lowReg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans wb,
    (lowReg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans roundB,
    ⟨sameBits modEq pbits,(sameValue modEq).trans pval⟩,?_,?_,?_⟩
  · rw [gammaAddr]
    refine ⟨gBits,?_⟩
    exact (encode_value out gBits).trans (congrArg Nat.cast gval)
  · refine ⟨fun i hi => by rw [unitDigits i hi]; split <;> simp,?_⟩
    exact unit_value (2*w+1) out _ unitDigits
  · let eq := fun i hi => unchanged pMinusOne i (by decide) (by decide) hi
    exact ⟨sameBits eq mbits,(sameValue eq).trans (mval.trans (congrArg (·-1) pval))⟩

/-- Running from the book's canonical two-integer input, the entire finite
setup reaches the modular powering entry with all four relevant binary words
holding their intended values: p, gamma, 1, and p-1. -/
theorem attempt_setup_values (p g : ℕ) (hp : 0<p) (hg : g≤p) :
    let w := (binaryDigits p).length
    let u := (binaryDigits g).length
    let s := 2*w+2
    let n := (serialize [(p:ℤ),(g:ℤ)]).length
    ∃ ticks out,
      ticks ≤ 4+(5*(n-2)+1)+38+(5*s+2)+(6*w+3)+(25*s+8)+(6*u+5) ∧
      run attemptProgram ⟨0,inputMemory [(p:ℤ),(g:ℤ)]⟩ ticks=some ⟨(setup false).length,out⟩ ∧
      registers s out ∧ out width=(w:ℤ) ∧ out roundLimit=((s+1:ℕ):ℤ) ∧
      (bits out (addressOf s modulus) s ∧ wordValue out (addressOf s modulus) s=(p:ℤ)) ∧
      (bits out (addressOf s generator) s ∧ wordValue out (addressOf s generator) s=(g:ℤ)) ∧
      (bits out (addressOf s unitWord) s ∧ wordValue out (addressOf s unitWord) s=1) ∧
      (bits out (addressOf s pMinusOne) s ∧ wordValue out (addressOf s pMinusOne) s=(p:ℤ)-1) := by
  obtain ⟨t,v,clock,run,regs,_,rest⟩ := attempt_setup_values_and_storage p g hp hg
  exact ⟨t,v,clock,run,regs,rest⟩

end TwoSquaresMachine.SetupWords

namespace TwoSquaresMachine.SetupWords
open ANTLocal.IntRAM Assembly Timing Multiplication BankLayout
open ANTLocal.RandomIntRAM (deterministicCode)

/-- The actual initialized random RAM reaches its rejection loop with the
entire modulus, the zero generator, one, and p-1 stored as binary words. All high cells are binary and both inner loop counters are nonnegative. -/
theorem randomized_setup_values_and_storage (p : ℕ) (hp : 0<p) :
    let w := (binaryDigits p).length
    let s := 2*w+2
    let n := (serialize [(p:ℤ)]).length
    ∃ ticks out,
      ticks ≤ 2+(5*(n-2)+1)+38+(5*s+2)+(6*w+3)+(25*s+8) ∧
      RandomIntRAM.runSegment randomizedProgram (RandomIntRAM.initial [(p:ℤ)]) ticks =
        PMF.pure ⟨⟨(setup true).length,out⟩,.running,ticks⟩ ∧
      registers s out ∧ (safeData s out ∧ entryCounters s out ∧ 0≤out lane ∧ out lane≤(s:ℤ)) ∧ out width=(w:ℤ) ∧ out roundLimit=((s+1:ℕ):ℤ) ∧
      (bits out (addressOf s modulus) s ∧ wordValue out (addressOf s modulus) s=(p:ℤ)) ∧
      (∀ i<s, out (addressOf s generator+i)=0) ∧
      (bits out (addressOf s unitWord) s ∧ wordValue out (addressOf s unitWord) s=1) ∧
      (bits out (addressOf s pMinusOne) s ∧ wordValue out (addressOf s pMinusOne) s=(p:ℤ)-1) := by
  let P := deterministicCode randomizedProgram
  let w := (binaryDigits p).length
  let s := 2*w+2
  let n := (serialize [(p:ℤ)]).length
  let a := baseAddress s 0
  have addr : a=300+s := by simp [a,baseAddress]
  have big : 64≤a := by omega
  have hloc (i : Fin 45) : P.getD i.val .halt=(deterministicCode ((setup true).emit 0)).getD i.val .halt := by
    fin_cases i <;> rfl
  obtain ⟨m,r45,w45,s45,lim45,d45,payload⟩ := modulus_payload P 0 true p 0
    (fun i hi => by simpa only [Nat.zero_add] using hloc ⟨i,hi⟩)
  have hclear (i : Fin 6) : P.getD (45+i.val) .halt=(deterministicCode ((clearWord modulus).emit 45)).getD i.val .halt :=
    by fin_cases i <;> rfl
  obtain ⟨v,clear,bv,_,_,zeros,keepV⟩ := clear_word_run P 45 s a modulus m (by decide) big s45 (d45 0 (by decide)) hclear
  have vw : v width=(w:ℤ) := (keepV _ (by decide) (by decide) (.inl (by change 3<a;omega))).trans w45
  have hload (i : Fin 8) : P.getD (51+i.val) .halt =
      (deterministicCode ((blocks [put inputPtr (imm (259 : ℕ)),
        up lane (reg width) (blocks [set modulus lane (ind inputPtr), bump inputPtr])]).emit 51)).getD i.val .halt :=
    by fin_cases i <;> rfl
  have gap : 259+w≤a := by change a=300+(2*w+2) at addr;omega
  obtain ⟨b,load,_,wb,_,_,copied,keepB⟩ := load_word_run P 51 w a modulus width 259 v
    (by decide) (by decide) gap (.inl rfl) bv vw hload
  have low (j : ℕ) (hj : j<a) (l : j≠lane) (q : j≠ptr) (ip : j≠inputPtr) : b j=m j :=
    (keepB j l q ip (.inl hj)).trans (keepV j l q (.inl hj))
  have breg : registers s b := by
    apply physical_regs
    · exact (low _ (by change 5<a;omega) (by decide) (by decide) (by decide)).trans s45
    · intro j hj
      exact (low _ (by change 32+j<a;omega) (by change 32+j≠13;omega)
        (by change 32+j≠19;omega) (by change 32+j≠20;omega)).trans (d45 j hj)
  have dat (i : ℕ) (hi : i<w) : b (a+i)=((binaryDigits p).getD i 0:ℤ) :=
    (copied i hi).trans ((keepV (259+i) (by change 259+i≠13;omega) (by change 259+i≠19;omega)
      (.inl (by omega))).trans (payload i hi))
  have tail (i : ℕ) (lo' : w ≤ i) (hi : i<s) : b (a+i)=0 :=
    (keepB _ (by change a+i≠13;omega) (by change a+i≠19;omega) (by change a+i≠20;omega)
      (.inr (by omega))).trans (zeros i hi)
  have binary : bits b a s := by
    intro i hi
    by_cases iw : i<w
    · rw [dat i iw]; exact canonical_bit _ _ iw
    · exact Or.inl (tail i (by omega) hi)
  have val : wordValue b a s=(p:ℤ) :=
    (encode_value b binary).trans (congrArg Nat.cast (BankLayout.word_value p (show w ≤ s by dsimp [s];omega) dat tail))
  have dd : addressOf s modulus=a := address_layout s 0
  have val' : wordValue b (addressOf s modulus) s=(p:ℤ) := dd ▸ val
  obtain ⟨t,out,tb,rfin,ln,reg,mp,ones,mbits,mval,zg,fr⟩ :=
    constantsAndLane true s b (by dsimp [s];omega) breg (dd ▸ binary) (by rw [val'];exact_mod_cast hp)
  have stable (k : ℕ) (hk : k<64) (safe : ¬combineWorkRegister k) : out k=b k :=
    fr k safe (.inl (hk.trans_le (addr_large _ _))) (.inl (hk.trans_le (addr_large _ _)))
      (.inl (hk.trans_le (addr_large _ _)))
  have limit : b roundLimit=((s+1:ℕ):ℤ) :=
    (low _ (by change 10<a;omega) (by decide) (by decide) (by decide)).trans lim45
  have start : run P ⟨0,inputMemory [(p:ℤ)]⟩ (2+(5*(n-2)+1)+38) = some ⟨45,m⟩ := r45
  obtain ⟨sb,cb⟩ := canonical_modulus_safe true p 0 (Nat.zero_le _) b
    (appendPath (appendPath start clear) load)
  have afterInit : safeData s out := constants_keep_safe sb ones mbits zg fr
  have ran := appendPath (appendPath (appendPath start clear) load) rfin
  have endpc : setupStart true+30=(setup true).length := by decide
  refine ⟨_,out,Nat.add_le_add_left tb _,
    by simpa only [Nat.zero_add,RandomIntRAM.initial,endpc] using Timing.runSegment_of_projection _ _ _ 0 _ ran,
    reg,⟨afterInit,counters_keep cb fr,by rw [ln];positivity,le_of_eq ln⟩,(stable _ (by decide) (by unfold combineWorkRegister;decide)).trans wb,
    (stable _ (by decide) (by unfold combineWorkRegister;decide)).trans limit,
    ⟨sameBits mp (dd ▸ binary),(sameValue mp).trans val'⟩,zg,?_,⟨mbits,mval.trans (congrArg (·-1) val')⟩⟩
  exact ⟨fun i hi => by rw [ones i hi]; split <;> simp,unit_value (2*w+1) out _ ones⟩

/-- The actual initialized random RAM reaches its rejection loop with the
entire modulus, the zero generator, one, and p-1 stored as binary words. -/
theorem randomized_setup_values (p : ℕ) (hp : 0<p) :
    let w := (binaryDigits p).length
    let s := 2*w+2
    let n := (serialize [(p:ℤ)]).length
    ∃ ticks out,
      ticks ≤ 2+(5*(n-2)+1)+38+(5*s+2)+(6*w+3)+(25*s+8) ∧
      RandomIntRAM.runSegment randomizedProgram (RandomIntRAM.initial [(p:ℤ)]) ticks =
        PMF.pure ⟨⟨(setup true).length,out⟩,.running,ticks⟩ ∧
      registers s out ∧ out width=(w:ℤ) ∧ out roundLimit=((s+1:ℕ):ℤ) ∧
      (bits out (addressOf s modulus) s ∧ wordValue out (addressOf s modulus) s=(p:ℤ)) ∧
      (∀ i<s, out (addressOf s generator+i)=0) ∧
      (bits out (addressOf s unitWord) s ∧ wordValue out (addressOf s unitWord) s=1) ∧
      (bits out (addressOf s pMinusOne) s ∧ wordValue out (addressOf s pMinusOne) s=(p:ℤ)-1) := by
  obtain ⟨t,v,clock,run,regs,_,rest⟩ := randomized_setup_values_and_storage p hp
  exact ⟨t,v,clock,run,regs,rest⟩

end TwoSquaresMachine.SetupWords

namespace TwoSquaresMachine.Acceptance
open ANTLocal.IntRAM Assembly Timing
open ANTLocal.RandomIntRAM (deterministicCode)

private structure TestAt (P : Program) (pc : ℕ) : Prop where
  compare : Occurs P pc (compareWords product pMinusOne)
  zero : P.getD (pc+11) .halt = .arithmetic .add (imm 0) (imm 0) (.direct accepted)
  jump : P.getD (pc+12) .halt = .branch .ne (reg ord) (imm 0) (pc+14)
  one : P.getD (pc+13) .halt = .arithmetic .add (imm 1) (imm 0) (.direct accepted)

private theorem tick {P : Program} {v u : State} (h : step P v = some u) :
    run P v 1 = some u := h

private theorem join {P : Program} {x y z : State} {n k : ℕ}
    (a : run P x n = some y) (b : run P y k = some z) : run P x (n+k) = some z := by
  have e (k : ℕ) : run P x (n+k) = run P y k := by
    induction k with
    | zero => exact a
    | succ k h => simp [run,h]
  rw [e,b]

private theorem run_flag (P : Program) (pc : ℕ) (m : Memory) (loc : TestAt P pc)
    (z : ℤ) (hz : m ord = z) :
    ∃ t out, t ≤ 3 ∧ run P ⟨pc+11,m⟩ t = some ⟨pc+14,out⟩ ∧
      out accepted = (if z=0 then 1 else 0) ∧ ∀ k, 32≤k → out k=m k := by
  let m0 := Function.update m accepted 0
  have a : run P ⟨pc+11,m⟩ 1 = some ⟨pc+12,m0⟩ := by
    apply tick
    unfold step
    rw [loc.zero]
    simp [m0,IntRAM.read,address,arithmetic]
  have regOrd : m0 ord=z := by simpa [m0,ord,accepted] using hz
  by_cases hit : z=0
  · let m1 := Function.update m0 accepted 1
    have b : run P ⟨pc+12,m0⟩ 1 = some ⟨pc+13,m0⟩ := by
      apply tick
      unfold step
      rw [loc.jump]
      simp [IntRAM.read,comparison,regOrd,hit]
    have c : run P ⟨pc+13,m0⟩ 1 = some ⟨pc+14,m1⟩ := by
      apply tick
      unfold step
      rw [loc.one]
      simp [m1,IntRAM.read,address,arithmetic]
    refine ⟨3,m1,by decide,join (join a b) c,by simp [m1,hit],?_⟩
    intro k hk
    simp [m1,m0,Function.update_of_ne (show k≠accepted by change k≠6; omega)]
  · have b : run P ⟨pc+12,m0⟩ 1 = some ⟨pc+14,m0⟩ := by
      apply tick
      unfold step
      rw [loc.jump]
      simp [IntRAM.read,comparison,regOrd,hit]
    refine ⟨2,m0,by decide,join a b,by simp [m0,hit],?_⟩
    intro k hk
    simp [m0,Function.update_of_ne (show k≠accepted by change k≠6; omega)]

private theorem run_test (P : Program) (pc a b w : ℕ) (m : Memory) (loc : TestAt P pc)
    (aa : 32 ≤ a) (bb : 32 ≤ b) (ra : m product = (a : ℤ))
    (rb : m pMinusOne = (b : ℤ)) (hw : m span = (w : ℤ))
    (A : ∀ i < w, m (a+i) = 0 ∨ m (a+i) = 1)
    (B : ∀ i < w, m (b+i) = 0 ∨ m (b+i) = 1) :
    ∃ t out, t ≤ 6+9*w ∧ run P ⟨pc,m⟩ t = some ⟨pc+14,out⟩ ∧
      out accepted = (if wordValue m a w = wordValue m b w then 1 else 0) ∧
      ∀ k, 32≤k → out k=m k := by
  obtain ⟨y,r,o,frame,ticks⟩ := compareWords_run P pc _ _ a b w m loc.compare
    (by decide) (by decide) aa bb ra rb hw
  obtain ⟨t,z,bt,s,test,rest⟩ := run_flag P pc y loc _ o
  refine ⟨_,z,?_,join r s,?_,fun k hk => (rest _ hk).trans (frame _ hk)⟩
  · omega
  · simpa only [(highestDifference_spec m a b w A B).2] using test

set_option maxRecDepth 16000 in
private theorem attempt_test : TestAt attemptProgram 493 := by
  constructor
  · intro i
    change Fin 11 at i
    fin_cases i <;> rfl
  all_goals rfl

set_option maxRecDepth 16000 in
private theorem random_test : TestAt (deterministicCode randomizedProgram) 513 := by
  constructor
  · intro i
    change Fin 11 at i
    fin_cases i <;> rfl
  all_goals rfl

/-- The actual comparison and flag-setting instructions implement the source
acceptance test and preserve every word bank on both exits. -/
theorem candidate_accepts (p g a b w : ℕ) (m : Memory) (gpos : 0<g) (glt : g<p)
    (aa : 32≤a) (bb : 32≤b) (ra : m product = (a : ℤ))
    (rb : m pMinusOne = (b : ℤ)) (hw : m span = (w : ℤ))
    (A : ∀ i<w, m (a+i)=0 ∨ m (a+i)=1)
    (B : ∀ i<w, m (b+i)=0 ∨ m (b+i)=1)
    (square : wordValue m a w = ((((g^((p-1)/4)%p)^2%p : ℕ)) : ℤ))
    (threshold : wordValue m b w = ((p-1 : ℕ) : ℤ)) :
    ∃ t out, t ≤ 6+9*w ∧ run attemptProgram ⟨493,m⟩ t = some ⟨507,out⟩ ∧
      (out accepted=1 ↔ TwoSquaresComputation.good p g) ∧
      (out accepted=0 ↔ ¬ TwoSquaresComputation.good p g) ∧ ∀ k,32≤k → out k=m k := by
  obtain ⟨t,z,bt,r,h,f⟩ := run_test _ 493 a b w m attempt_test aa bb ra rb hw A B
  rw [square,threshold] at h
  simp only [Int.natCast_inj] at h
  have good : TwoSquaresComputation.good p g ↔ (g^((p-1)/4)%p)^2%p=p-1 := by
    simp [TwoSquaresComputation.good,gpos,glt]
  refine ⟨t,z,bt,r,?_,?_,f⟩ <;> rw [h,good] <;> split <;> simp_all

/-- The corresponding instructions in the randomized program are deterministic
after drawing the word, with the same decision and accumulated clock. -/
theorem randomized_candidate_accepts (p g a b w time : ℕ) (m : Memory) (gpos : 0<g) (glt : g<p)
    (aa : 32≤a) (bb : 32≤b) (ra : m product = (a : ℤ))
    (rb : m pMinusOne = (b : ℤ)) (hw : m span = (w : ℤ))
    (A : ∀ i<w, m (a+i)=0 ∨ m (a+i)=1)
    (B : ∀ i<w, m (b+i)=0 ∨ m (b+i)=1)
    (square : wordValue m a w = ((((g^((p-1)/4)%p)^2%p : ℕ)) : ℤ))
    (threshold : wordValue m b w = ((p-1 : ℕ) : ℤ)) :
    ∃ t out, t ≤ 6+9*w ∧
      RandomIntRAM.runSegment randomizedProgram ⟨⟨513,m⟩,.running,time⟩ t =
        PMF.pure ⟨⟨527,out⟩,.running,time+t⟩ ∧
      (out accepted=1 ↔ TwoSquaresComputation.good p g) ∧
      (out accepted=0 ↔ ¬ TwoSquaresComputation.good p g) ∧ ∀ k,32≤k → out k=m k := by
  obtain ⟨t,z,bt,r,h,f⟩ := run_test _ 513 a b w m random_test aa bb ra rb hw A B
  rw [square,threshold] at h
  simp only [Int.natCast_inj] at h
  have good : TwoSquaresComputation.good p g ↔ (g^((p-1)/4)%p)^2%p=p-1 := by
    simp [TwoSquaresComputation.good,gpos,glt]
  refine ⟨t,z,bt,Timing.runSegment_of_projection _ _ _ _ _ r,?_,?_,f⟩ <;>
    rw [h,good] <;> split <;> simp_all

end TwoSquaresMachine.Acceptance

namespace TwoSquaresMachine.PowerColumns
open ANTLocal.IntRAM Assembly Timing Multiplication

private theorem bounds (m : Memory) (a n : ℕ) (h : bits m a n) :
    0 ≤ wordValue m a n ∧ wordValue m a n < 2^n := by
  induction n with
  | zero => simp [wordValue]
  | succ n ih =>
    obtain ⟨lo,hi⟩ := ih (fun i lt => h i (by omega))
    rcases h n (by omega) with z|z <;> simp [wordValue,z,pow_succ] <;> omega

private theorem split_word (m : Memory) (a k n : ℕ) : wordValue m a (k+n) =
    wordValue m a k + 2^k * wordValue m (a+k) n := by
  induction n with
  | zero => simp [wordValue]
  | succ n ih =>
    change wordValue m a (k+n) + 2^(k+n)*m (a+(k+n)) =
      wordValue m a k + 2^k * (wordValue m (a+k) n + 2^n * m ((a+k)+n))
    rw [ih,pow_add,Nat.add_assoc a k n]
    ring

/-- Decoding the RAM word determines every digit read by the exponent loop. -/
theorem digit_of_word (m : Memory) (a s k p : ℕ) (hk : k<s)
    (h : bits m a s) (val : wordValue m a s=(p:ℤ)) :
    m (a+k) = ((p / 2^k % 2 : ℕ) : ℤ) := by
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (by omega : k+1 ≤ s)
  have hlow := bounds m a k (fun i hi => h i (by omega))
  have rep : (p : ℤ) = wordValue m a k + 2^k * (m (a+k) + 2*wordValue m (a+(k+1)) v) := by
    rw [← val,hv,split_word m a (k+1) v,wordValue,pow_succ]
    ring
  push_cast
  rw [rep,Int.add_mul_ediv_left _ _ (by positivity : (2:ℤ)^k≠0),
    Int.ediv_eq_zero_of_lt hlow.1 hlow.2,zero_add,Int.add_mul_emod_self_left]
  rcases h k hk with z|z <;> simp [z]

private theorem keep_word {x y : Memory} {a n : ℕ} (eq : ∀ j<n, x (a+j)=y (a+j)) :
    wordValue x a n = wordValue y a n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [wordValue,wordValue,eq _ (by omega),ih (fun j hj => eq j (by omega))]

private theorem low_step (d k : ℕ) :
    d % 2^(k+1) = d % 2^k + 2^k * (d / 2^k % 2) := by rw [pow_succ,Nat.mod_mul]

/-- At the beginning of exponent column k, the accumulator stores the power
of the k low exponent bits, and the base is the 2^k-th power of the input. -/
def accumulator (p g k : ℕ) := g^((p/4) % 2^k) % p
def repeatedSquare (p g k : ℕ) := g^(2^k) % p

private theorem select_step (p g k : ℕ) :
    (if p/4/2^k%2 = 0 then accumulator p g k
     else accumulator p g k * repeatedSquare p g k % p) = accumulator p g (k+1) := by
  unfold accumulator repeatedSquare
  rw [low_step,pow_add,Nat.mul_mod]
  by_cases e : p/4/2^k%2=0
  · simp [e]
  · have one : p/4/2^k%2=1 := by omega
    simp [one]

private theorem get_keeps {s : ℕ} {m : Memory}
    (safe : registers s m) (j : ℕ) :
    let z := updateGet m outerBit (addressOf s modulus) j
    registers s z ∧ (∀ bank i, z (addressOf s bank+i) = m (addressOf s bank+i)) := by
  dsimp only
  have keep (k : ℕ) (a : k≠outerBit) (b : k≠ptr) :
      updateGet m outerBit (addressOf s modulus) j k = m k := by
    simp [updateGet,Function.update_of_ne a,Function.update_of_ne b]
  refine ⟨⟨(keep _ (by decide) (by decide)).trans safe.1,?_⟩,?_⟩
  · intro b l h
    exact (keep b (by change b≠23; omega) (by change b≠19; omega)).trans (safe.2 b l h)
  · intro b i
    have big : 300 ≤ addressOf s b + i := by unfold addressOf; omega
    exact keep _ (by change _≠23; omega) (by change _≠19; omega)

set_option maxRecDepth 20000 in
/-- Execute the actual digit read, conditional branch, and optional modular
multiply in one RAM path. The returned accumulator represents the next prefix
of floor(p/4), for both the skipped bit and the multiplied bit. -/
theorem accumulator_column (p g k : ℕ) (hp : 0<p) (m : Memory) :
    let s := 2*bitLength (p:ℤ)+2
    registers s m → k+2<s → m exponentIndex = ((k+2 : ℕ) : ℤ) →
    bits m (addressOf s modulus) s → bits m (addressOf s power) s → bits m (addressOf s base) s →
    wordValue m (addressOf s modulus) s = (p:ℤ) →
    wordValue m (addressOf s power) s = (accumulator p g k : ℤ) →
    wordValue m (addressOf s base) s = (repeatedSquare p g k : ℤ) →
    ∃ t out, t ≤ 19+65*s+55*s^2 ∧ run attemptProgram ⟨119,m⟩ t = some ⟨245,out⟩ ∧
      registers s out ∧ (∀ i<s,out (addressOf s modulus+i)=m (addressOf s modulus+i)) ∧
      bits out (addressOf s power) s ∧ wordValue out (addressOf s power) s =
        (accumulator p g (k+1) : ℤ) := by
  let s := 2*bitLength (p:ℤ)+2
  change registers s m → _
  intro safe hk idx modBits powBits baseBits modulusVal powerVal baseVal
  let a := addressOf s modulus
  let z := updateGet m outerBit a (k+2)
  obtain ⟨tload,lb,load⟩ : Path attemptProgram ⟨119,m⟩ ⟨121,z⟩ 2 :=
    get_pair (by rfl) (by rfl) (safe.2 modulus (by decide) (by decide)) idx
      (by dsimp [a,addressOf]; omega)
  have digits := digit_of_word m a s (k+2) p hk modBits modulusVal
  have db : p / 2^(k+2) = p/4 / 2^k := by rw [Nat.div_div_eq_div_mul,pow_add]; congr 1 <;> ring
  have tag : z outerBit = ((p/4/2^k%2:ℕ):ℤ) := by
    simp [z,updateGet,digits,db]
  obtain ⟨rz,keep⟩ := get_keeps safe (k+2)
  have bv (bank : ℕ) : wordValue z (addressOf s bank) s = wordValue m (addressOf s bank) s :=
    keep_word (fun i _ => keep bank i)
  have binary (bank : ℕ) (b : bits m (addressOf s bank) s) : bits z (addressOf s bank) s := by
    intro i hi
    have eq : z (addressOf s bank+i)=m (addressOf s bank+i) := keep bank i
    rw [eq]
    exact b i hi
  have jump : step attemptProgram ⟨121,z⟩ =
      some ⟨if p/4/2^k%2=0 then 245 else 122,z⟩ := by
    unfold step
    rw [show attemptProgram.getD 121 .halt = .branch .eq (reg outerBit) (imm 0) 245 from rfl]
    by_cases e : p/4/2^k%2=0
    · rw [e] at tag
      simp [IntRAM.read,comparison,tag,e]
    · have f : p/4/2^k%2=1 := by omega
      rw [f] at tag
      simp [IntRAM.read,comparison,tag,e]
  by_cases miss : p/4/2^k%2=0
  · have skip : Path attemptProgram ⟨121,z⟩ ⟨245,z⟩ 1 := path1 (by simpa [miss] using jump)
    obtain ⟨t,ht,path⟩ := path_trans (show Path attemptProgram ⟨119,m⟩ ⟨121,z⟩ 2 from
      ⟨tload,lb,load⟩) skip
    refine ⟨t,z,by omega,path,rz,fun i _ => keep modulus i,binary _ powBits,?_⟩
    rw [← select_step p g k,if_pos miss,bv,powerVal]
  · have enter : Path attemptProgram ⟨121,z⟩ ⟨122,z⟩ 1 := path1 (by simpa [miss] using jump)
    obtain ⟨n,u,ht,path,ru,modU,bitU,valU,_⟩ := ModularProduct.multiply_reduced_residues p hp z rz
      (accumulator p g k) (repeatedSquare p g k) (Nat.mod_lt _ hp) (Nat.mod_lt _ hp)
      ⟨binary _ powBits,binary _ baseBits,binary _ modBits⟩ ((bv _).trans powerVal)
      ((bv _).trans baseVal) ((bv _).trans modulusVal)
    obtain ⟨t,bt,path'⟩ := path_trans (path_trans
      (show Path attemptProgram ⟨119,m⟩ ⟨121,z⟩ 2 from ⟨tload,lb,load⟩) enter)
      (show Path attemptProgram ⟨122,z⟩ ⟨245,u⟩ _ from ⟨n,ht,path⟩)
    refine ⟨t,u,by omega,path',ru,fun i hi => (modU i hi).trans (keep _ _),bitU,?_⟩
    simpa only [← select_step p g k,if_neg miss] using valU

end TwoSquaresMachine.PowerColumns

namespace TwoSquaresMachine.Acceptance
open ANTLocal.IntRAM Assembly Timing
open ANTLocal.RandomIntRAM (deterministicCode)
open MeasureTheory
open scoped ENNReal

private theorem split_segment (P : RandomIntRAM.Program) (s : RandomIntRAM.State) (i j : ℕ) :
    RandomIntRAM.runSegment P s (i+j) =
      (RandomIntRAM.runSegment P s i).bind (fun u => RandomIntRAM.runSegment P u j) := by
  induction j with
  | zero => simp [RandomIntRAM.runSegment]
  | succ j ih =>
    rw [Nat.add_succ,RandomIntRAM.runSegment,ih,PMF.bind_bind]
    rfl

set_option maxRecDepth 20000 in
/-- The actual outer retry jump preserves the entire memory. A rejected word
arrives at the first fair-bit instruction loop; an accepted word starts EEA. -/
theorem retry_transition (m : Memory) (time : ℕ) :
    let next := if m accepted=0 then 91 else 528
    RandomIntRAM.runSegment randomizedProgram ⟨⟨527,m⟩,.running,time⟩ 2 =
      PMF.pure ⟨⟨next,m⟩,.running,time+2⟩ := by
  dsimp only
  apply runSegment_of_projection
  let P := deterministicCode randomizedProgram
  have a : step P ⟨527,m⟩ = some ⟨90,m⟩ := by
    unfold step
    rw [show P.getD 527 .halt = .branch .eq (imm 0) (imm 0) 90 from rfl]
    rfl
  have b : step P ⟨90,m⟩ = some ⟨if m accepted=0 then 91 else 528,m⟩ := by
    unfold step
    rw [show P.getD 90 .halt = .branch .ne (reg accepted) (imm 0) 528 from rfl]
    by_cases h : m accepted=0 <;> simp [IntRAM.read,comparison,h]
  exact join (tick a) (tick b)

/-- Conditional on any rejected machine state, the next word has the original
uniform law regardless of the preceding register contents, draws or elapsed time. -/
theorem rejection_resamples (m : Memory) (base w time : ℕ) (miss : m accepted=0)
    (high : 48<base) (addr : m generator=(base:ℤ)) (widthVal : m width=(w:ℤ)) :
    (RandomIntRAM.runSegment randomizedProgram ⟨⟨527,m⟩,.running,time⟩ (4+5*w)).map
      (fun s => Draw.decodedWord w (fun i => s.core.memory (base+i.val))) =
      (PMF.uniformOfFintype (Fin (2^w))).map Fin.val := by
  rw [show 4+5*w = 2+(2+5*w) by omega,split_segment,retry_transition,if_pos miss,PMF.pure_bind]
  exact Draw.uniform_word m base w (time+2) high addr widthVal

set_option maxRecDepth 20000 in
/-- From the real comparison registers, a good witness enters reconstruction.
A bad witness halts with the serialized singleton [0]. -/
theorem accepted_or_encoded_rejection (p g a b s : ℕ) (m : Memory) (gpos : 0<g) (glt : g<p)
    (aa : 32≤a) (bb : 32≤b) (ra : m product=(a:ℤ)) (rb : m pMinusOne=(b:ℤ))
    (hs : m span=(s:ℤ)) (A : Multiplication.bits m a s) (B : Multiplication.bits m b s)
    (square : wordValue m a s = ((((g^((p-1)/4)%p)^2%p : ℕ)) : ℤ))
    (threshold : wordValue m b s=((p-1:ℕ):ℤ)) :
    ∃ t final, t ≤ 11+9*s ∧ run attemptProgram ⟨493,m⟩ t=some final ∧
      (TwoSquaresComputation.good p g → final.pc=513 ∧ final.memory accepted=1 ∧
        ∀ k, 32≤k → final.memory k = m k) ∧
      (¬TwoSquaresComputation.good p g → attemptProgram.getD final.pc .halt=.halt ∧
        outputMatches final.memory [0]) := by
  obtain ⟨t,z,cap,path,yes,no,f⟩ := candidate_accepts p g a b s m gpos glt aa bb ra rb hs A B square threshold
  by_cases hit : TwoSquaresComputation.good p g
  · have h := yes.mpr hit
    have jump : step attemptProgram ⟨507,z⟩ = some ⟨513,z⟩ := by
      unfold step
      rw [show attemptProgram.getD 507 .halt = .branch .ne (reg accepted) (imm 0) 513 from rfl]
      simp [IntRAM.read,comparison,h]
    exact ⟨t+1,⟨513,z⟩,by omega,join path (tick jump),fun _ => ⟨rfl,h,f⟩,fun e => (e hit).elim⟩
  · obtain ⟨q,path',halt,out⟩ := Output.reject_verified z (no.mpr hit)
    exact ⟨t+5,q,by omega,join path path',fun h => (hit h).elim,fun _ => ⟨halt,out⟩⟩

end TwoSquaresMachine.Acceptance

namespace TwoSquaresMachine.Reconstruction
open ANTLocal.IntRAM Assembly Timing

def machine (random : Bool) : Program :=
  if random then RandomIntRAM.deterministicCode randomizedProgram else attemptProgram

def loopHead (random : Bool) : ℕ := if random then 560 else 545

private structure IdleCode (P : Program) (pc : ℕ) : Prop where
  test : P.getD pc .halt = .branch .ge (reg iteration) (reg roundLimit) (pc+238)
  skip : P.getD (pc+1) .halt = .branch .eq (reg searching) (imm 0) (pc+236)
  bump : P.getD (pc+236) .halt = .arithmetic .add (reg iteration) (imm 1) (.direct iteration)
  jump : P.getD (pc+237) .halt = .branch .eq (imm 0) (imm 0) pc

set_option maxRecDepth 50000 in
private theorem idleCode (r : Bool) : IdleCode (machine r) (loopHead r) := by
  cases r <;> constructor <;> rfl

private theorem run_join {P : Program} {a b c : State} {j k : ℕ}
    (first : run P a j = some b) (next : run P b k = some c) :
    run P a (j+k) = some c := by
  suffices h : run P a (j+k) = run P b k from h.trans next
  clear next; induction k with
  | zero => exact first
  | succ k ih => exact congrArg (fun x => x.bind (step P)) ih

private def atCount (m : Memory) (j : ℕ) : Memory := Function.update m iteration (j : ℤ)

private theorem idle_steps (P : Program) (pc j n : ℕ) (m : Memory)
    (ins : IdleCode P pc) (hs : m searching=0) (hl : m roundLimit=(n:ℤ)) (lt : j<n) :
    let a := atCount m j
    let b := atCount m (j+1)
    step P ⟨pc,a⟩ = some ⟨pc+1,a⟩ ∧
    step P ⟨pc+1,a⟩ = some ⟨pc+236,a⟩ ∧
    step P ⟨pc+236,a⟩ = some ⟨pc+237,b⟩ ∧
    step P ⟨pc+237,b⟩ = some ⟨pc,b⟩ := by
  have no : ¬ ((n:ℤ) ≤ (j:ℤ)) := by exact_mod_cast lt.not_ge
  have aux (k : ℕ) : atCount m k roundLimit=(n:ℤ) := by
    change Function.update m iteration (k:ℤ) roundLimit = _
    rw [Function.update_of_ne (by decide : roundLimit≠iteration),hl]
  have work : atCount m j searching=0 := by
    change Function.update m iteration (j:ℤ) searching = _
    rw [Function.update_of_ne (by decide : searching≠iteration),hs]
  have hval : atCount m j iteration=(j:ℤ) := Function.update_self ..
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · unfold step; rw [ins.test]; simp [IntRAM.read,comparison,aux,hval,no]
  · unfold step; rw [ins.skip]; simp [IntRAM.read,comparison,work]
  · unfold step; rw [ins.bump]
    simp [IntRAM.read,arithmetic,address,atCount,Function.update_idem]
  · unfold step; rw [ins.jump]; simp [IntRAM.read,comparison]

private theorem idle_stop (P : Program) (pc n : ℕ) (m : Memory) (ins : IdleCode P pc)
    (hl : m roundLimit=(n:ℤ)) :
    step P ⟨pc,atCount m n⟩ = some ⟨pc+238,atCount m n⟩ := by
  have hn : atCount m n iteration=(n:ℤ) := Function.update_self ..
  have limit : atCount m n roundLimit=(n:ℤ) := by
    change Function.update m iteration (n:ℤ) roundLimit = _
    rw [Function.update_of_ne (by decide : roundLimit≠iteration),hl]
  unfold step; rw [ins.test]; simp [IntRAM.read,comparison,hn,limit]

private theorem idle_at (P : Program) (pc n j : ℕ) (m : Memory) (ins : IdleCode P pc)
    (hs : m searching=0) (hl : m roundLimit=(n:ℤ)) (k : ℕ) (hk : j+k≤n) :
    run P ⟨pc,atCount m j⟩ (4*k) = some ⟨pc,atCount m (j+k)⟩ := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    obtain ⟨h1,h2,h3,h4⟩ := idle_steps P pc (j+k) n m ins hs hl (by omega)
    have cycle : run P ⟨pc,atCount m (j+k)⟩ 4 = some ⟨pc,atCount m (j+k+1)⟩ := by
      simp only [run,Option.bind_some,h1,h2,h3,h4]
    exact Nat.mul_succ 4 k ▸ run_join (ih (by omega)) cycle

/-- Once the source remainder has been selected, all subsequent padded rounds
of the actual reconstruction leave its four words and all other arrays untouched.
Every nonfinal round takes four instructions and the exit test takes one. -/
theorem idle_rounds_run (r : Bool) (j n : ℕ) (m : Memory)
    (hj : j≤n) (hc : m iteration=(j:ℤ)) (hs : m searching=0) (hl : m roundLimit=(n:ℤ)) :
    run (machine r) ⟨loopHead r,m⟩ (4*(n-j)+1) =
      some ⟨loopHead r+238,Function.update m iteration (n:ℤ)⟩ := by
  have h := idle_at (machine r) (loopHead r) n j m (idleCode r) hs hl (n-j) (by omega)
  have start : atCount m j=m := by rw [atCount,←hc,Function.update_eq_self]
  rw [start,show j+(n-j)=n by omega] at h
  exact run_join h (idle_stop _ _ _ _ (idleCode r) hl)

end TwoSquaresMachine.Reconstruction

namespace TwoSquaresMachine.Reconstruction
open ANTLocal.IntRAM Assembly

/-- At every intermediate tick of the genuinely executed idle suffix, the
only register that can differ from entry is the loop counter. Its value and
the absolute value of every stored integer satisfy the displayed bound. -/
theorem idle_cells_bound (r : Bool) (j n : ℕ) (m : Memory)
    (hj : j≤n) (hc : m iteration=(j:ℤ)) (hs : m searching=0) (hl : m roundLimit=(n:ℤ))
    (t : ℕ) (ht : t≤4*(n-j)+1) (v : State)
    (hit : run (machine r) ⟨loopHead r,m⟩ t = some v) :
    (∀ i, i≠iteration → v.memory i=m i) ∧
      j ≤ (v.memory iteration).toNat ∧ (v.memory iteration).natAbs ≤ n ∧
      ∀ i, (v.memory i).natAbs ≤ max (m i).natAbs n := by
  let pc := loopHead r
  let P := machine r
  have cert : ∃ q, j≤q ∧ q≤n ∧ v.memory=atCount m q := by
    by_cases last : t=4*(n-j)+1
    · rw [last,idle_rounds_run r j n m hj hc hs hl] at hit
      cases hit
      exact ⟨n,hj,le_rfl,rfl⟩
    have start : atCount m j=m := by rw [atCount,←hc,Function.update_eq_self]
    let k := t/4
    let q := j+k
    have hk : k≤n-j := by dsimp [k]; omega
    have lq : q≤n := by dsimp [q]; omega
    have ax := idle_at P pc n j m (idleCode r) hs hl k lq
    rw [start] at ax
    by_cases stop : k = n-j
    · have eq : t=4*k := by dsimp [k] at *; omega
      rw [eq] at hit
      have eqs : some v = some (⟨pc,atCount m q⟩ : State) := hit.symm.trans ax
      cases Option.some.inj eqs
      exact ⟨q,by omega,lq,rfl⟩
    have lt : q<n := by dsimp [q]; omega
    obtain ⟨s1,s2,s3,_⟩ := idle_steps P pc q n m (idleCode r) hs hl lt
    have get (h : ∃ a u, j≤a ∧ a≤n ∧
        run P ⟨pc,atCount m q⟩ (t%4)=some ⟨u,atCount m a⟩) :
        ∃ a, j≤a ∧ a≤n ∧ v.memory=atCount m a := by
      obtain ⟨a,u,la,ha,tail⟩ := h
      have all := run_join ax tail
      change run P ⟨pc,m⟩ t=some v at hit
      rw [show t = 4*k+t%4 from (Nat.div_add_mod t 4).symm] at hit
      cases Option.some.inj (hit.symm.trans all)
      exact ⟨a,la,ha,rfl⟩
    apply get
    have four := Nat.mod_lt t (by decide : 0<4)
    interval_cases h : t%4
    · exact ⟨q,pc,by omega,lq,rfl⟩
    · exact ⟨q,pc+1,by omega,lq,s1⟩
    · exact ⟨q,pc+236,by omega,lq,by simp only [run,Option.bind_some,s1,s2]⟩
    · exact ⟨q+1,pc+237,by omega,by omega,by simp only [run,Option.bind_some,s1,s2,s3]⟩
  obtain ⟨q,lo,hi,eq⟩ := cert
  rw [eq]
  have frame (i : ℕ) (ne : i≠iteration) : atCount m q i=m i := Function.update_of_ne ne ..
  have val : atCount m q iteration=(q:ℤ) := Function.update_self ..
  refine ⟨frame,by simpa only [val,Int.toNat_natCast] using lo,
    by simpa only [val,Int.natAbs_natCast] using hi,?_⟩
  intro i
  by_cases e : i=iteration
  · subst i; rw [val]; simp only [Int.natAbs_natCast]; exact hi.trans (le_max_right _ _)
  · rw [frame i e]; exact le_max_left _ _

end TwoSquaresMachine.Reconstruction

namespace TwoSquaresMachine.Reconstruction
open ANTLocal.IntRAM Assembly Timing Multiplication Division

private abbrev cmp (b : Bool) := mask (machine b) (loopHead b+58) (loopHead b+69)

private def keepLow (k : ℕ) : Bool := [span,iteration,roundLimit,searching].contains k

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem protectsLow (r : Bool) (k : ℕ) (hk : keepLow k = true) :
    (cmp r).all (protects k) = true := by
  rw [List.all_eq_true]
  intro i hi
  change i ∈ List.ofFn _ at hi
  obtain ⟨v,hv⟩ := List.mem_ofFn.mp hi
  dsimp at hv
  split at hv
  · rename_i inside
    obtain ⟨lo,up⟩ := inside
    let j := v.val - (loopHead r+58)
    have jj : j<11 := by dsimp [j]; omega
    have q : v.val = (loopHead r+58)+j := by dsimp [j];omega
    have hEq : (machine r)[v.val] = (machine r).getD ((loopHead r+58)+j) .halt := by
      rw [←q,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem v.isLt];rfl
    rw [←hv,hEq]
    have casesK : k=span ∨ k=iteration ∨ k=roundLimit ∨ k=searching := by
      simpa [keepLow] using hk
    have decode : ∀ k₀ : Fin 11, protects k ((machine r).getD (loopHead r+58+k₀.val) .halt)=true := by
      intro k₀
      rcases casesK with rfl | rfl | rfl | rfl <;> cases r <;> fin_cases k₀ <;> rfl
    exact decode ⟨j,jj⟩
  · rw [←hv];rfl

set_option maxRecDepth 50000 in
private theorem cmp_loc (r : Bool) :
    Occurs (cmp r) (loopHead r+58) (compareWords product modulus) := by
  intro i
  change Fin 11 at i
  rw [show (cmp r).getD _ .halt = _ from mask_fetch _ _ _ _]
  rw [if_pos (by have hi := i.isLt; omega)]
  cases r <;> fin_cases i <;> rfl

/-- At the actual square comparison the sign in the order register implements
exactly the book's threshold. The comparison preserves every bank and all
four loop-control registers. This covers both occurrences of reconstruction. -/
theorem threshold_compare (r : Bool) (s p x : ℕ) (m : Memory) (regs : registers s m)
    (sq : bits m (addressOf s product) s) (mp : bits m (addressOf s modulus) s)
    (square : wordValue m (addressOf s product) s = (x*x : ℕ))
    (modulusValue : wordValue m (addressOf s modulus) s = (p:ℤ)) :
    ∃ k u, k ≤ 3+9*s ∧ run (machine r) ⟨loopHead r+58,m⟩ k=some ⟨loopHead r+69,u⟩ ∧
      (u ord ≤ 0 ↔ x < Nat.sqrt p+1) ∧
      (∀ i : ℕ, 32 ≤ i → u i=m i) ∧
      u span=m span ∧ u iteration=m iteration ∧ u roundLimit=m roundLimit ∧ u searching=m searching := by
  have a := (regs.2 product (by decide) (by decide))
  have b := (regs.2 modulus (by decide) (by decide))
  obtain ⟨u,rr,order,frame,cost⟩ := compareWords_run (cmp r) _ _ _ _ _ s m (cmp_loc r)
    (by decide) (by decide) (by have := bank_large s product; omega)
    (by have := bank_large s modulus;omega) a b regs.1
  have spec := highestDifference_spec m (addressOf s product) (addressOf s modulus) s sq mp
  rw [square,modulusValue] at spec
  refine ⟨_,u,cost,lift_run rr,?_,frame,?_,?_,?_,?_⟩
  · rw [order,ThresholdEEA.reconstruct_guard]
    obtain ⟨neg,zero⟩ := spec
    omega
  · exact stable_run (protectsLow r span (by decide)) rr
  · exact stable_run (protectsLow r iteration (by decide)) rr
  · exact stable_run (protectsLow r roundLimit (by decide)) rr
  · exact stable_run (protectsLow r searching (by decide)) rr

end TwoSquaresMachine.Reconstruction

namespace TwoSquaresMachine.Reconstruction
open ANTLocal.IntRAM Assembly Timing Multiplication

private structure GateCode (P : Program) (pc : ℕ) : Prop where
  positive : P.getD (pc+69) .halt = .branch .gt (reg ord) (imm 0) (pc+71)
  clear : P.getD (pc+70) .halt = .arithmetic .add (imm 0) (imm 0) (.direct searching)
  skip : P.getD (pc+71) .halt = .branch .eq (reg searching) (imm 0) (pc+236)

set_option maxRecDepth 50000 in
private theorem gateCode (r : Bool) : GateCode (machine r) (loopHead r) := by
  cases r <;> constructor <;> rfl

private theorem stopGate (P : Program) (pc j : ℕ) (m : Memory) (g : GateCode P pc)
    (it : IdleCode P pc) (val : m ord≤0) (count : m iteration=(j:ℤ)) :
    let v := Function.update m searching 0
    run P ⟨pc+69,m⟩ 5=some ⟨pc,Function.update v iteration ((j+1 : ℕ):ℤ)⟩ := by
  let v := Function.update m searching 0
  let z := Function.update v iteration ((j+1 : ℕ):ℤ)
  have a : step P ⟨pc+69,m⟩ = some ⟨pc+70,m⟩ := by
    unfold step; rw [g.positive];simp [IntRAM.read,comparison,val.not_gt]
  have b : step P ⟨pc+70,m⟩ = some ⟨pc+71,v⟩ := by
    unfold step; rw [g.clear]; simp [IntRAM.read,arithmetic,address,v]
  have c : step P ⟨pc+71,v⟩ = some ⟨pc+236,v⟩ := by
    unfold step; rw [g.skip];simp [IntRAM.read,comparison,v]
  have d : step P ⟨pc+236,v⟩ = some ⟨pc+237,z⟩ := by
    unfold step; rw [it.bump]
    simp [IntRAM.read,arithmetic,address,z,v,Function.update_of_ne (by decide : iteration≠searching),count]
  have e : step P ⟨pc+237,z⟩ = some ⟨pc,z⟩ := by
    unfold step; rw [it.jump];simp [IntRAM.read,comparison]
  exact (show run P ⟨pc+69,m⟩ 5=some ⟨pc,z⟩ by simp only [run,Option.bind_some,a,b,c,d,e])

private theorem divideGate (P : Program) (pc : ℕ) (m : Memory) (g : GateCode P pc)
    (positive : 0<m ord) (search : m searching=1) :
    run P ⟨pc+69,m⟩ 2=some ⟨pc+72,m⟩ := by
  have a : step P ⟨pc+69,m⟩ = some ⟨pc+71,m⟩ := by
    unfold step; rw [g.positive];simp [IntRAM.read,comparison,positive]
  have b : step P ⟨pc+71,m⟩ = some ⟨pc+72,m⟩ := by
    unfold step; rw [g.skip];simp [IntRAM.read,comparison,search]
  simp only [run,Option.bind_some,a,b]

/-- The real machine continues to division exactly above the source threshold.
At or below it, it clears its flag, skips every remaining arithmetic round,
and arrives at the output encoder with every original array bit unchanged. -/
theorem threshold_routes (r : Bool) (s p x j n : ℕ) (m : Memory) (regs : registers s m)
    (sq : bits m (addressOf s product) s) (mp : bits m (addressOf s modulus) s)
    (square : wordValue m (addressOf s product) s = (x*x : ℕ))
    (modulusValue : wordValue m (addressOf s modulus) s = (p:ℤ))
    (search : m searching=1) (count : m iteration=(j:ℤ)) (limit : m roundLimit=(n:ℤ)) (hj : j<n) :
    if x < Nat.sqrt p+1 then
      ∃ k u, k ≤ 9+9*s+4*(n-(j+1)) ∧
        run (machine r) ⟨loopHead r+58,m⟩ k=some ⟨loopHead r+238,u⟩ ∧
        u searching=0 ∧ u iteration=(n:ℤ) ∧ u span=m span ∧ (∀ i : ℕ, 32 ≤ i → u i=m i)
    else
      ∃ k u, k ≤ 5+9*s ∧ run (machine r) ⟨loopHead r+58,m⟩ k=some ⟨loopHead r+72,u⟩ ∧
        u searching=1 ∧ u iteration=(j:ℤ) ∧ u span=m span ∧ (∀ i : ℕ, 32 ≤ i → u i=m i) := by
  obtain ⟨k,u,hk,runC,check,frame,ws,iter,lim,searching0⟩ :=
    threshold_compare r s p x m regs sq mp square modulusValue
  split
  next short =>
    let v := Function.update u searching 0
    let z := Function.update v iteration ((j+1:ℕ):ℤ)
    have a := stopGate (machine r) (loopHead r) j u (gateCode r) (idleCode r)
      (check.mpr short) (iter.trans count)
    have rem : run (machine r) ⟨loopHead r,z⟩ (4*(n-(j+1))+1) =
        some ⟨loopHead r+238,Function.update z iteration (n:ℤ)⟩ := by
      apply idle_rounds_run r (j+1) n z (by omega) (Function.update_self ..)
      · simp [z,v,Function.update_of_ne (by decide : searching≠iteration)]
      · simpa [z,v,Function.update_of_ne (by decide : roundLimit≠iteration),
          Function.update_of_ne (by decide : roundLimit≠searching)] using lim.trans limit
    refine ⟨_,_,?_,run_join (run_join runC a) rem,?_,Function.update_self ..,?_,?_⟩
    · omega
    · simp [z,v,Function.update_of_ne (by decide : searching≠iteration)]
    · simpa [z,v,Function.update_of_ne (by decide : span≠iteration),
        Function.update_of_ne (by decide : span≠searching)] using ws
    · intro i hi
      simpa [z,v,Function.update_of_ne (show i≠iteration by change i≠8;omega),
        Function.update_of_ne (show i≠searching by change i≠9;omega)] using frame i hi
  next large =>
    have pos : 0<u ord := lt_of_not_ge (fun h => large (check.mp h))
    have gate := divideGate (machine r) (loopHead r) u (gateCode r) pos (searching0.trans search)
    exact ⟨_,u,by omega,run_join runC gate,searching0.trans search,iter.trans count,ws,frame⟩

end TwoSquaresMachine.Reconstruction

namespace TwoSquaresMachine.Reconstruction
open ANTLocal.IntRAM Assembly Timing Multiplication

/-- Numerical interpretation of a word at the instruction machine's actual
allocated address, including the binary representation invariant. -/
def Holds (s : ℕ) (m : Memory) (bank x : ℕ) : Prop :=
  bits m (addressOf s bank) s ∧ wordValue m (addressOf s bank) s=(x:ℤ)

private theorem keeps {s d b x : ℕ} {m n : Memory} (f : Outside s d m n)
    (hd : legal d) (hb : legal b) (ne : b≠d) (h : Holds s m b x) : Holds s n b x :=
  ⟨outside_bits f hd hb ne h.1,(outside_val f hd hb ne).trans h.2⟩

private theorem taken {s b d x : ℕ} {m n : Memory}
    (copy : ∀ i<s, limb s n d i=limb s m b i) (h : Holds s m b x) : Holds s n d x := by
  refine ⟨?_,(valCongr copy).trans h.2⟩
  intro i hi
  change limb s n d i=0 ∨ limb s n d i=1
  rw [copy i hi]
  exact h.1 i hi

private theorem cleared {s d : ℕ} {n : Memory} (z : ∀ i<s, limb s n d i=0) : Holds s n d 0 :=
  ⟨fun i hi => Or.inl (z i hi),zero_of_digits z⟩

private theorem write_low {s b x c : ℕ} {m : Memory} (v : ℤ) (hc : c<64)
    (h : Holds s m b x) : Holds s (Function.update m c v) b x := by
  apply taken (m:=m) _ h
  intro i hi
  exact Function.update_of_ne (by have := bank_large s b; omega) ..

private theorem low_reg {s c : ℕ} {m : Memory} (v : ℤ) (hc : c<32) (diff : c≠span)
    (regs : registers s m) : registers s (Function.update m c v) := by
  refine ⟨(Function.update_of_ne diff.symm ..).trans regs.1,?_⟩
  intro b lo hi
  exact (Function.update_of_ne (by omega : b≠c) ..).trans (regs.2 b lo hi)

def rowStart (r : Bool) := if r then 528 else 513

private structure SeedCode (P : Program) (a : ℕ) : Prop where
  n : Occurs P a (copyWord modulus prevR)
  b : Occurs P (a+8) (copyWord power currR)
  z : Occurs P (a+16) (clearWord prevT)
  o : Occurs P (a+22) (copyWord unitWord currT)
  search : P.getD (a+30) .halt = .arithmetic .add (imm 1) (imm 0) (.direct searching)
  count : P.getD (a+31) .halt = .arithmetic .add (imm 0) (imm 0) (.direct iteration)

set_option maxRecDepth 50000 in
private theorem seedCode (r : Bool) : SeedCode (machine r) (rowStart r) := by
  constructor
  · intro i;change Fin 8 at i;cases r <;> fin_cases i <;> rfl
  · intro i;change Fin 8 at i;cases r <;> fin_cases i <;> rfl
  · intro i;change Fin 6 at i;cases r <;> fin_cases i <;> rfl
  · intro i;change Fin 8 at i;cases r <;> fin_cases i <;> rfl
  · cases r <;> rfl
  · cases r <;> rfl

/-- The four EEA banks are initialized by actual instructions to the source's
two seed rows (p,0) and (b,1). The limit register is preserved, and the
searching and iteration registers are initialized for the first EEA step. -/
theorem real_seed (r : Bool) (s p b : ℕ) (m : Memory) (regs : registers s m)
    (modulusOK : Holds s m modulus p) (rootOK : Holds s m power b)
    (unitOK : Holds s m unitWord 1) :
    ∃ t u, t ≤ 10+26*s ∧ run (machine r) ⟨rowStart r,m⟩ t=some ⟨loopHead r,u⟩ ∧
      registers s u ∧ u roundLimit=m roundLimit ∧ u searching=1 ∧ u iteration=0 ∧
      Holds s u modulus p ∧ Holds s u prevR p ∧ Holds s u currR b ∧
      Holds s u prevT 0 ∧ Holds s u currT 1 := by
  let P := machine r
  let pc := rowStart r
  have ins := seedCode r
  obtain ⟨a,xa,ra,fa,da⟩ := loadWord_run true P pc s modulus prevR m (by decide) (by decide) regs ins.n
  obtain ⟨c,xc,rc,fc,dc⟩ := loadWord_run true P (pc+8) s power currR a (by decide) (by decide) ra ins.b
  obtain ⟨d,xd,rd,fd,dd⟩ := loadWord_run false P (pc+16) s prevT prevT c (by decide) (by decide) rc ins.z
  obtain ⟨e,xe,re,fe,de⟩ := loadWord_run true P (pc+22) s unitWord currT d (by decide) (by decide) rd ins.o
  have getP := taken da modulusOK
  have getB := taken dc (keeps fa (by decide) (by decide) (by decide) rootOK)
  have getZ := cleared dd
  have getU := taken de (keeps fd (by decide) (by decide) (by decide)
    (keeps fc (by decide) (by decide) (by decide) (keeps fa (by decide) (by decide) (by decide) unitOK)))
  let u := Function.update (Function.update e searching 1) iteration 0
  have q {B X : ℕ} (h : Holds s e B X) : Holds s u B X :=
    write_low 0 (by decide) (write_low 1 (by decide) h)
  have finish : run P ⟨pc+30,e⟩ 2=some ⟨loopHead r,u⟩ := by
    have eq : pc+32=loopHead r := by cases r <;> rfl
    rw [←eq]
    have s1 : step P ⟨pc+30,e⟩=some ⟨pc+31,Function.update e searching 1⟩ := by
      unfold step; rw [ins.search]; simp [IntRAM.read,arithmetic,address]
    have s2 : step P ⟨pc+31,Function.update e searching 1⟩=some ⟨pc+32,u⟩ := by
      unfold step; rw [ins.count]; simp [IntRAM.read,arithmetic,address,u]
    simp only [run,Option.bind_some,s1,s2]
  obtain ⟨ta,ca,xa'⟩ := xa;obtain ⟨tc,cc,xc'⟩ := xc
  obtain ⟨td,cd,xd'⟩ := xd;obtain ⟨te,ce,xe'⟩ := xe
  change ta ≤ 2+7*s at ca
  change tc ≤ 2+7*s at cc
  change td ≤ 2+5*s at cd
  change te ≤ 2+7*s at ce
  have lim {D : ℕ} {f g : Memory} (h : Outside s D f g) : g roundLimit=f roundLimit :=
    h _ (by unfold combineWorkRegister;decide) (.inl (by have := bank_large s D;change 10<_;omega))
  refine ⟨_,_,?_,run_join (run_join (run_join (run_join xa' xc') xd') xe') finish,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · omega
  · exact low_reg 0 (by decide) (by decide) (low_reg 1 (by decide) (by decide) re)
  · simpa [u,Function.update_of_ne (by decide : roundLimit≠iteration),
      Function.update_of_ne (by decide : roundLimit≠searching)] using
        (lim fe).trans ((lim fd).trans ((lim fc).trans (lim fa)))
  · simp [u,Function.update_of_ne (by decide : searching≠iteration)]
  · simp [u]
  · exact q (keeps fe (by decide) (by decide) (by decide) (keeps fd (by decide) (by decide) (by decide)
      (keeps fc (by decide) (by decide) (by decide) (keeps fa (by decide) (by decide) (by decide) modulusOK))))
  · exact q (keeps fe (by decide) (by decide) (by decide) (keeps fd (by decide) (by decide) (by decide)
      (keeps fc (by decide) (by decide) (by decide) getP)))
  · exact q (keeps fe (by decide) (by decide) (by decide) (keeps fd (by decide) (by decide) (by decide) getB))
  · exact q (keeps fe (by decide) (by decide) (by decide) getZ)
  · exact q getU

end TwoSquaresMachine.Reconstruction

namespace TwoSquaresMachine.Reconstruction
open ANTLocal.IntRAM Assembly Timing Multiplication

private structure WritebackCode (P : Program) (pc : ℕ) : Prop where
  add : Occurs P (pc+203) (combine false prevT product nextT)
  prev : Occurs P (pc+220) (copyWord currT prevT)
  cur : Occurs P (pc+228) (copyWord nextT currT)

set_option maxRecDepth 50000 in
private theorem wbCode (r : Bool) : WritebackCode (machine r) (loopHead r) := by
  constructor
  · intro i;change Fin 17 at i;cases r <;> fin_cases i <;> rfl
  · intro i;change Fin 8 at i;cases r <;> fin_cases i <;> rfl
  · intro i;change Fin 8 at i;cases r <;> fin_cases i <;> rfl

private theorem sum_word (P : Program) (pc s a b : ℕ) (m : Memory) (regs : registers s m)
    (A : Holds s m prevT a) (B : Holds s m product b) (fit : a+b<2^s)
    (ins : Occurs P pc (combine false prevT product nextT)) :
    ∃ u, Path P ⟨pc,m⟩ ⟨pc+17,u⟩ (3+15*s) ∧ registers s u ∧
      Outside s nextT m u ∧ Holds s u nextT (a+b) := by
  have d := bank_large s nextT
  obtain ⟨k,u,_,hk,ex,carry,ub,frame,sum⟩ := combine_run false P pc prevT product nextT
    _ _ _ s m ins (by decide) (by decide) (by decide)
    (by change 40<_; omega) (by change 45<_; omega) (by change 42<_;omega)
    (by have := bank_large s prevT;omega) (by have := bank_large s product;omega)
    (regs.2 _ (by decide) (by decide)) (regs.2 _ (by decide) (by decide))
    (regs.2 _ (by decide) (by decide)) regs.1
    (compatibles s (by decide : legal prevT) (by decide : legal nextT))
    (compatibles s (by decide : legal product) (by decide : legal nextT)) A.1 B.1
  change wordValue u _ s + 2^s*u Assembly.carry = _ at sum
  rw [A.2,B.2] at sum
  have nonneg := (wordsBound _ _ _ ub).1
  have bound : (a:ℤ)+(b:ℤ) < 2^s := by exact_mod_cast fit
  refine ⟨u,⟨k,hk,ex⟩,outside_reg frame regs,frame,ub,?_⟩
  rcases carry with c|c <;> rw [c] at sum
  · simpa using sum
  · rw [mul_one] at sum;omega

/-- Finishing an active EEA step executes the real addition and both copies.
On the same run it updates both coefficient banks to the magnitudes of the
source's signed EEA recurrence and preserves the updated remainder banks. -/
theorem active_row_writeback (r : Bool) (s : ℕ) (prev cur : ANTLocal.Euclid.Row)
    (m : Memory) (regs : registers s m) (signs : ThresholdEEA.OppositeCoefficients prev cur)
    (oldT : Holds s m prevT prev.t.natAbs) (curT : Holds s m currT cur.t.natAbs)
    (qp : Holds s m product ((prev.r / cur.r)*cur.t.natAbs))
    (leftR : Holds s m prevR cur.r) (rightR : Holds s m currR (prev.r%cur.r))
    (fit : prev.t.natAbs + prev.r / cur.r * cur.t.natAbs < 2^s) :
    ∃ k u, k≤7+29*s ∧ run (machine r) ⟨loopHead r+203,m⟩ k=some ⟨loopHead r+236,u⟩ ∧
      registers s u ∧ Holds s u prevR cur.r ∧ Holds s u currR (ThresholdEEA.nextRow prev cur).r ∧
      Holds s u prevT cur.t.natAbs ∧ Holds s u currT (ThresholdEEA.nextRow prev cur).t.natAbs ∧
      u iteration=m iteration ∧ u searching=m searching ∧ u roundLimit=m roundLimit ∧
      (∀ i<s, u (addressOf s modulus+i)=m (addressOf s modulus+i)) := by
  let pc := loopHead r
  have I := wbCode r
  obtain ⟨a,ax,ra,fa,sum⟩ := sum_word (machine r) (pc+203) s _ _ m regs oldT qp fit I.add
  obtain ⟨b,bx,rb,fb,db⟩ := loadWord_run true (machine r) (pc+220) s currT prevT a
    (by decide) (by decide) ra I.prev
  obtain ⟨c,cx,rc,fc,dc⟩ := loadWord_run true (machine r) (pc+228) s nextT currT b
    (by decide) (by decide) rb I.cur
  have left := taken db (keeps fa (by decide) (by decide) (by decide) curT)
  have right := taken dc (keeps fb (by decide) (by decide) (by decide) sum)
  have small {d : ℕ} {u v : Memory} (frame : Outside s d u v) {k : ℕ} (low : k<32)
      (safe : ¬combineWorkRegister k) : v k=u k :=
    frame _ safe (.inl (by have := bank_large s d;omega))
  have across {k : ℕ} (low : k<32) (safe : ¬combineWorkRegister k) : c k=m k :=
    (small fc low safe).trans ((small fb low safe).trans (small fa low safe))
  obtain ⟨k,kt,run⟩ := path_trans (path_trans ax bx) cx
  change k ≤ 3+15*s+(2+7*s)+(2+7*s) at kt
  refine ⟨k,c,by omega,run,rc,?_,?_,?_,?_,across (by decide) (by unfold combineWorkRegister;decide),
    across (by decide) (by unfold combineWorkRegister;decide),across (by decide) (by unfold combineWorkRegister;decide),
    fun i hi => (outside_limb fc (by decide) (by decide) (by decide : modulus≠currT) hi).trans
      ((outside_limb fb (by decide) (by decide) (by decide : modulus≠prevT) hi).trans
        (outside_limb fa (by decide) (by decide) (by decide : modulus≠nextT) hi))⟩
  · exact keeps fc (by decide) (by decide) (by decide) (keeps fb (by decide) (by decide) (by decide)
      (keeps fa (by decide) (by decide) (by decide) leftR))
  · exact keeps fc (by decide) (by decide) (by decide) (keeps fb (by decide) (by decide) (by decide)
      (keeps fa (by decide) (by decide) (by decide) rightR))
  · exact keeps fc (by decide) (by decide) (by decide) left
  · rw [ThresholdEEA.nextRow_natAbs signs];exact right

end TwoSquaresMachine.Reconstruction

namespace TwoSquaresMachine.Reconstruction
open ANTLocal.IntRAM Assembly Timing Multiplication

set_option maxRecDepth 50000 in
private theorem rem_moves (r : Bool) :
    Occurs (machine r) (loopHead r+131) (copyWord currR prevR) ∧
    Occurs (machine r) (loopHead r+139) (copyWord residue currR) := by
  constructor <;> intro i <;> change Fin 8 at i <;> cases r <;> fin_cases i <;> rfl

/-- Immediately after long division the real machine rotates both Euclidean
remainder banks, preserving the quotient for the ensuing coefficient multiply
and preserving both old coefficients and the loop controls. -/
theorem active_remainder_writeback (r : Bool) (s : ℕ) (prev cur : ANTLocal.Euclid.Row)
    (m : Memory) (regs : registers s m)
    (current : Holds s m currR cur.r) (rem : Holds s m residue (prev.r%cur.r))
    (quot : Holds s m quotient (prev.r/cur.r)) (tp : Holds s m prevT prev.t.natAbs)
    (tc : Holds s m currT cur.t.natAbs) :
    ∃ k u, k≤4+14*s ∧ run (machine r) ⟨loopHead r+131,m⟩ k=some ⟨loopHead r+147,u⟩ ∧
      registers s u ∧ Holds s u prevR cur.r ∧ Holds s u currR (ThresholdEEA.nextRow prev cur).r ∧
      Holds s u quotient (prev.r/cur.r) ∧ Holds s u prevT prev.t.natAbs ∧ Holds s u currT cur.t.natAbs ∧
      u iteration=m iteration ∧ u searching=m searching ∧ u roundLimit=m roundLimit ∧
      (∀ i<s, u (addressOf s modulus+i)=m (addressOf s modulus+i)) := by
  have loc := rem_moves r
  obtain ⟨a,h₁,r₁,f₁,d₁⟩ := loadWord_run true (machine r) (loopHead r+131) s currR prevR m
    (by decide) (by decide) regs loc.1
  obtain ⟨b,h₂,r₂,f₂,d₂⟩ := loadWord_run true (machine r) (loopHead r+139) s residue currR a
    (by decide) (by decide) r₁ loc.2
  have keep {B X} (hb : legal B) (one : B≠prevR) (two : B≠currR) (h : Holds s m B X) : Holds s b B X :=
    keeps f₂ (by decide) hb two (keeps f₁ (by decide) hb one h)
  have small {d : ℕ} {u v : Memory} (frame : Outside s d u v) {k : ℕ} (low : k<32)
      (safe : ¬combineWorkRegister k) : v k=u k :=
    frame _ safe (.inl (by have := bank_large s d;omega))
  have small2 {k : ℕ} (low : k<32) (safe : ¬combineWorkRegister k) : b k=m k :=
    (small f₂ low safe).trans (small f₁ low safe)
  obtain ⟨k,cost,run⟩ := path_trans h₁ h₂
  change k≤(2+7*s)+(2+7*s) at cost
  exact ⟨k,b,by omega,run,r₂,
    keeps f₂ (by decide) (by decide) (by decide) (taken d₁ current),
    taken d₂ (keeps f₁ (by decide) (by decide) (by decide) rem),
    keep (by decide) (by decide) (by decide) quot,keep (by decide) (by decide) (by decide) tp,
    keep (by decide) (by decide) (by decide) tc,small2 (by decide) (by unfold combineWorkRegister;decide),
    small2 (by decide) (by unfold combineWorkRegister;decide),small2 (by decide) (by unfold combineWorkRegister;decide),
    fun i hi => (outside_limb f₂ (by decide) (by decide) (by decide : modulus≠currR) hi).trans
      (outside_limb f₁ (by decide) (by decide) (by decide : modulus≠prevR) hi)⟩

end TwoSquaresMachine.Reconstruction

namespace TwoSquaresMachine.Reconstruction
open ANTLocal.IntRAM Assembly Timing Multiplication

private def naturalDigits (m : Memory) (a w : ℕ) :=
  (List.range w).map (fun i => (m (a+i)).toNat)

private theorem digits_value (m : Memory) (a w : ℕ) (hb : bits m a w) :
    wordValue m a w = ((Nat.ofDigits 2 (naturalDigits m a w) : ℕ) : ℤ) := by
  induction w with
  | zero =>simp [naturalDigits,wordValue,Nat.ofDigits]
  | succ w ih =>
    have bv : 0 ≤ m (a+w) := (hb w (by omega)).elim (fun h => by omega) (fun h => by omega)
    rw [wordValue,ih (fun i hi => hb i (by omega))]
    have sn : naturalDigits m a (w+1)=naturalDigits m a w ++ [(m (a+w)).toNat] := by
      simp [naturalDigits,List.range_succ]
    rw [sn,Nat.ofDigits_append]
    simp [naturalDigits,Nat.ofDigits,Int.toNat_of_nonneg bv]

/-- A binary bank with the correct positional value has exactly the book's
canonical digits padded by zero. This bridges the arithmetic specifications
to the actual integer output serializer, including the zero convention. -/
theorem canonical_bank (s b x : ℕ) (m : Memory) (pos : 0<s) (h : Holds s m b x) :
    (binaryDigits x).length ≤ s ∧
    ∀ i < s, m (addressOf s b+i) = (((binaryDigits x).getD i 0 : ℕ) : ℤ) := by
  let a := addressOf s b
  let L := naturalDigits m a s
  have n : x=Nat.ofDigits 2 L := Int.ofNat_inj.mp ((h.2.symm.trans (digits_value m a s h.1)))
  have digitBound : ∀ d ∈ L, d<2 := by
    intro d hd
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hd
    obtain e|e := h.1 i (List.mem_range.mp hi) <;> simp [a,e]
  have small : x<2^s := by
    have q := (wordsBound _ _ _ h.1).2
    rw [h.2] at q
    exact_mod_cast q
  constructor
  · by_cases z : x=0
    · simp [binaryDigits,z];omega
    · simpa [binaryDigits,z] using (Nat.digits_length_le_iff (by decide) x).mpr small
  · intro i hi
    have field : (binaryDigits x).getD i 0 = x / 2^i % 2 := by
      by_cases z : x=0
      · rw [z]; cases i <;> simp [binaryDigits,List.getD]
      · simpa [binaryDigits,z] using Nat.getD_digits x i (by decide : 2≤2)
    have l : i<L.length := by simpa [L,naturalDigits] using hi
    have e : L[i]=(m (a+i)).toNat := by simp [L,naturalDigits]
    have dn : L[i]<2 := digitBound L[i] (List.getElem_mem ..)
    have div : x / 2^i = Nat.ofDigits 2 (L.drop i) := by
      rw [n,Nat.ofDigits_div_pow_eq_ofDigits_drop i (by decide : 0<2) L digitBound]
    rw [field,div,List.drop_eq_getElem_cons l,Nat.ofDigits]
    simp [Nat.add_mod,Nat.mod_eq_of_lt dn,e]
    have bv := h.1 i hi
    rcases bv with e'|e' <;> simp [a,e']

/-- From the first small remainder, the actual machine reaches the encoder
and writes the exact selected coordinates. Time includes all the idle rounds
and the complete canonical encoding up to HALT. -/
theorem threshold_to_output (r : Bool) (s p x y j n : ℕ) (m : Memory)
    (regs : registers s m) (spos : 0<s) (sx : Holds s m currR x) (sy : Holds s m currT y)
    (prod : Holds s m product (x*x)) (prime : Holds s m modulus p)
    (small : x < Nat.sqrt p+1) (search : m searching=1)
    (count : m iteration=(j:ℤ)) (limit : m roundLimit=(n:ℤ)) (active : j<n) :
    ∃ k final, k ≤ 71+47*s+4*(n-(j+1)) ∧
      run (machine r) ⟨loopHead r+58,m⟩ k=some final ∧
      final.pc=(if r then 857 else 848) ∧ (machine r).getD final.pc .halt=.halt ∧
      outputMatches final.memory (if r then [(x:ℤ),y] else [1,(x:ℤ),y]) := by
  have route := threshold_routes r s p x j n m regs prod.1 prime.1 prod.2 prime.2 search count limit active
  rw [if_pos small] at route
  obtain ⟨k,u,bu,exec,_,_,sw,high⟩ := route
  obtain ⟨xfit,xb⟩ := canonical_bank _ _ _ _ spos sx
  obtain ⟨yfit,yb⟩ := canonical_bank _ _ _ _ spos sy
  have baseOK (b : ℕ) (lo : 32≤b) (hi : b≤48) : u b=(addressOf s b:ℤ) :=
    (high b lo).trans (regs.2 b lo hi)
  have word (b i : ℕ) : u (addressOf s b+i)=m (addressOf s b+i) :=
    high _ (by have := bank_large s b;omega)
  have room : 2*s+8 ≤ addressOf s outputBase := by
    change 2*s+8≤300+17*s;omega
  obtain ⟨d,clock,f,enc,pc,halt,output⟩ :=
    OutputEncoding.encode_success_verified r s x y (addressOf s currR) (addressOf s currT)
      (addressOf s outputBase) u (baseOK _ (by decide) (by decide)) (baseOK _ (by decide) (by decide))
      (sw.trans regs.1) (baseOK _ (by decide) (by decide)) (bank_large ..) (bank_large ..)
      (intervals (by decide : 32≤currR) (by decide : currR<outputBase))
      (intervals (by decide : 32≤currT) (by decide : currT<outputBase)) room xfit yfit
      (fun i hi => (word currR i).trans (xb i hi)) (fun i hi => (word currT i).trans (yb i hi))
  have entry : (if r then 798 else 783) = loopHead r+238 := by cases r <;> rfl
  rw [entry] at enc
  exact ⟨_,f,by omega,run_join exec enc,pc,halt,output⟩

end TwoSquaresMachine.Reconstruction

namespace TwoSquaresMachine.Reconstruction
open ANTLocal.IntRAM Assembly Timing Multiplication

set_option maxRecDepth 50000 in
/-- From the selected source row at the actual randomized square comparator,
the probability of normal termination with its certified two-square output
is one. The random RAM clock includes the final HALT instruction. -/
theorem selected_root_halts (p : ℕ) (hp : p.Prime) (p4 : p%4=1)
    (root : ZMod p) (isRoot : root^2 = -1) (time s j n : ℕ) (m : Memory)
    (spos : 0<s) (regs : registers s m) (search : m searching=1)
    (count : m iteration=(j:ℤ)) (limit : m roundLimit=(n:ℤ)) (active : j<n) :
    let row := ThresholdEEA.reconstructIterations p (2*p.size+3) ⟨true,p,root.val,0,1⟩
    Holds s m currR row.currR → Holds s m currT row.currT →
    Holds s m product (row.currR*row.currR) → Holds s m modulus p →
    ∃ (k : ℕ) (final : State), k ≤ 72+47*s+4*(n-(j+1)) ∧
      (p:ℤ)=(row.currR:ℤ)^2+(row.currT:ℤ)^2 ∧
      outputMatches final.memory [(row.currR:ℤ),(row.currT:ℤ)] ∧
      RandomIntRAM.runSegment randomizedProgram ⟨⟨618,m⟩,.running,time⟩ k =
        PMF.pure ⟨final,.done,time+k⟩ := by
  intro row
  have sq : row.currR^2+row.currT^2=p := (ThresholdEEA.reconstructIterations_twoSquares p hp p4 root isRoot).2
  have small : row.currR<Nat.sqrt p+1 := (ThresholdEEA.reconstruct_guard p _).mpr (by nlinarith [sq])
  intro x y prod modP
  obtain ⟨k,f,cost,rr,pc,_,out⟩ := threshold_to_output true s p row.currR row.currT j n m
    regs spos x y prod modP small search count limit active
  change f.pc=857 at pc
  have fetch : randomizedProgram.getD f.pc (.deterministic .halt)=.deterministic .halt := by rw [pc];rfl
  change run (RandomIntRAM.deterministicCode randomizedProgram) ⟨618,m⟩ k=some f at rr
  have seg := Timing.runSegment_of_projection randomizedProgram _ _ time k rr
  refine ⟨k+1,f,by omega,by exact_mod_cast sq.symm,out,?_⟩
  rw [RandomIntRAM.runSegment,seg,PMF.pure_bind]
  unfold RandomIntRAM.step
  simp only [ne_eq,not_true_eq_false,if_false,fetch,Nat.add_assoc]

end TwoSquaresMachine.Reconstruction
namespace TwoSquaresMachine.ModularProduct
open ANTLocal.IntRAM Assembly Timing Multiplication

inductive PowerSite | accumulator | squareBase | squareResult

def operation : PowerSite → MultiplySite
  | .accumulator => .accumulator | .squareBase => .squareBase | .squareResult => .squareResult

def reduction : PowerSite → Division.ProductSite
  | .accumulator => .accumulator | .squareBase => .squareBase | .squareResult => .squareResult

def destination : PowerSite → ℕ
  | .accumulator => power | .squareBase => base | .squareResult => product

set_option maxRecDepth 30000 in
private theorem located_copy (random : Bool) (site : PowerSite) :
    Occurs (Division.physical random) (multiplyOffset random (operation site)+237)
      (copyWord residue (destination site)) := by
  cases random <;> cases site <;> unfold Occurs <;> decide

/-- The actual three calls to the same modular multiplication routine. The
last copy may overwrite either operand or the scratch product word. -/
theorem reduce_at (random : Bool) (site : PowerSite) (s : ℕ) (m : Memory) (regs : registers s m)
    (A : bits m (addressOf s (leftBank (operation site))) s)
    (B : bits m (addressOf s (rightBank (operation site))) s)
    (M : bits m (addressOf s modulus) s) (hpos : 0 < wordValue m (addressOf s modulus) s)
    (fits : wordValue m (addressOf s (leftBank (operation site))) s *
      wordValue m (addressOf s (rightBank (operation site))) s < 2^s) :
    let d := multiplyOffset random (operation site)
    ∃ t out, t ≤ 16+65*s+55*s^2 ∧ run
      (if random then RandomIntRAM.deterministicCode randomizedProgram else attemptProgram)
      ⟨d+122,m⟩ t=some ⟨d+245,out⟩ ∧ registers s out ∧ (∀ k<11,out k=m k) ∧
      (∀ b,32≤b → b≤48 → b≠accumulator → b≠term → b≠product → b≠quotient → b≠residue →
        b≠destination site → ∀ i<s,out (addressOf s b+i)=m (addressOf s b+i)) ∧
      bits out (addressOf s (destination site)) s ∧
      wordValue out (addressOf s (destination site)) s =
        (wordValue m (addressOf s (leftBank (operation site))) s *
         wordValue m (addressOf s (rightBank (operation site))) s) % wordValue m (addressOf s modulus) s := by
  let P := Division.physical random
  let d := multiplyOffset random (operation site)
  obtain ⟨t,x,ct,p1,rx,lowX,frameX,bitX,pv⟩ := multiply_at random (operation site) s m regs A B
  have hx (i : ℕ) (hi : i<s) := frameX modulus (by decide) (by decide) (by decide) (by decide) (by decide) i hi
  have modVal : val s x modulus = val s m modulus := valCongr hx
  have nonneg := mul_nonneg (wordsBound _ _ _ A).1 (wordsBound _ _ _ B).1
  rw [Int.emod_eq_of_lt nonneg fits] at pv
  have e : Division.needsEEA (reduction site)=false := by cases site <;> rfl
  have dEq : Division.divideOffset random (reduction site)=d := by cases random <;> cases site <;> rfl
  have dv := Division.divide_values_at random (reduction site) s x rx
  simp only [e,Division.numeratorBank,Division.divisorBank,Bool.false_eq_true,if_false,dEq] at dv
  obtain ⟨u,y,cu,p2,ry,_,_,_,bitsY,_,rem,frameY,lowY⟩ :=
    dv bitX (sameBits hx M) (by change 0 < val s x modulus; rw [modVal]; exact hpos)
  obtain ⟨out,copy,ro,f,vals⟩ := loadWord_run true P (d+237) s residue (destination site) y
    (by decide) (by cases site <;> decide) ry (located_copy random site)
  have copyEnd : d+237+8=d+245 := by omega
  change Path P ⟨d+237,y⟩ ⟨d+237+8,out⟩ (2+7*s) at copy
  rw [copyEnd] at copy
  obtain ⟨T,cost,path⟩ := path_trans (path_trans
    (show Path P ⟨d+122,m⟩ ⟨d+178,x⟩ _ from ⟨t,ct,p1⟩)
    (show Path P ⟨d+178,x⟩ ⟨d+237,y⟩ _ from ⟨u,cu,p2⟩)) copy
  refine ⟨T,out,?_,path,ro,fun k hk => (Division.outside_controls f hk).trans ((lowY k hk).trans (lowX k hk)),?_,
    sameBits vals bitsY,?_⟩
  · convert cost using 1 <;> ring
  · intro b lb ub ba bt bp bq br bd i hi
    exact (outside_limb f (by cases site <;> decide) ⟨lb,ub⟩ bd hi).trans
      ((frameY b lb ub br bq i hi).trans (frameX b lb ub ba bt bp i hi))
  · have copied : val s out (destination site)=val s y residue := valCongr vals
    change val s y residue = val s x product % val s x modulus at rem
    change val s x product = val s m (leftBank (operation site)) * val s m (rightBank (operation site)) at pv
    change val s out (destination site) = _ % val s m modulus
    rw [copied,rem,pv,modVal]

end TwoSquaresMachine.ModularProduct

namespace TwoSquaresMachine.PowerColumns
open ANTLocal.IntRAM Assembly Timing Multiplication
open ModularProduct (PowerSite)

abbrev wordAddress := Multiplication.addressOf
def Word (s : ℕ) (m : Memory) (bank n : ℕ) : Prop :=
  bits m (wordAddress s bank) s ∧ wordValue m (wordAddress s bank) s=(n:ℤ)

def physical (random : Bool) : Program :=
  if random then RandomIntRAM.deterministicCode randomizedProgram else attemptProgram

/-- The randomized wrapper places the exponentiation after its range checks. -/
def startOffset (random : Bool) := if random then 20 else 0

def Fixed (b : ℕ) : Prop := b=modulus ∨ b=generator ∨ b=pMinusOne ∨ b=unitWord

structure Frame (s : ℕ) (old new : Memory) : Prop where
  low : ∀ k<11, k≠exponentIndex → k≠accepted → new k=old k
  data : ∀ b,Fixed b → ∀ i<s,new (wordAddress s b+i)=old (wordAddress s b+i)

private theorem Frame.trans {s : ℕ} {u v w : Memory} (f : Frame s u v) (g : Frame s v w) :
    Frame s u w := ⟨fun k h n a => (g.low k h n a).trans (f.low k h n a),
      fun b h i hi => (g.data b h i hi).trans (f.data b h i hi)⟩

private theorem word_of_eq {s b n : ℕ} {u v : Memory} (h : Word s u b n)
    (same : ∀ i<s, v (wordAddress s b+i)=u (wordAddress s b+i)) : Word s v b n := by
  refine ⟨?_,(keep_word same).trans h.2⟩
  intro i hi
  rw [same i hi]
  exact h.1 i hi

private theorem fixedLegal {b : ℕ} (h : Fixed b) :
    32≤b ∧ b≤48 ∧ b≠Assembly.accumulator ∧ b≠term ∧ b≠product ∧ b≠quotient ∧ b≠residue :=
  by rcases h with rfl|rfl|rfl|rfl <;> decide

private theorem fixedOther {b : ℕ} (h : Fixed b) (site : PowerSite) : b≠ModularProduct.destination site := by
  cases site <;> rcases h with rfl|rfl|rfl|rfl <;> decide

private theorem reduce_word (random : Bool) (site : PowerSite) (p A B : ℕ) (hp : 0<p)
    (asmall : A<p) (bsmall : B<p) (m : Memory) :
    let s := 2*bitLength (p:ℤ)+2
    let d := ModularProduct.multiplyOffset random (ModularProduct.operation site)
    let a := ModularProduct.leftBank (ModularProduct.operation site)
    let b := ModularProduct.rightBank (ModularProduct.operation site)
    let dst := ModularProduct.destination site
    registers s m → Word s m a A → Word s m b B → Word s m modulus p →
    ∃ t out, Path (physical random) ⟨d+122,m⟩ ⟨d+245,out⟩ (16+65*s+55*s^2) ∧
      run (physical random) ⟨d+122,m⟩ t=some ⟨d+245,out⟩ ∧ t≤16+65*s+55*s^2 ∧
      registers s out ∧ Word s out dst (A*B%p) ∧
      (∀ k<11,out k=m k) ∧ Frame s m out ∧
      (∀ k, (k=power ∨ k=base) → k≠dst → ∀ i<s,out (wordAddress s k+i)=m (wordAddress s k+i)) := by
  let w := bitLength (p:ℤ)
  let s := 2*w+2
  dsimp only
  intro regs va vb vm
  have cap : p < 2^w := (Nat.lt_size_self p).trans_le (Nat.pow_le_pow_right (by decide)
    (show p.size≤w from le_max_right _ _))
  have fits : A*B < 2^s := by
    have h : A*B < 2^w*2^w := Nat.mul_lt_mul_of_lt_of_le (asmall.trans cap) (bsmall.trans cap).le (by positivity)
    have eq : 2^s=(2^w*2^w)*4 := by change 2^(2*w+2)=_; rw [two_mul,pow_add,pow_add]; norm_num
    rw [eq]; omega
  obtain ⟨t,out,ht,r,rr,low,frame,bitsO,v⟩ := ModularProduct.reduce_at random site s m regs va.1 vb.1 vm.1
    (by rw [vm.2]; exact_mod_cast hp) (by rw [va.2,vb.2]; exact_mod_cast fits)
  rw [va.2,vb.2,vm.2] at v
  refine ⟨t,out,⟨t,ht,r⟩,r,ht,rr,⟨bitsO,by exact_mod_cast v⟩,low,⟨fun k h _ _ => low k h,?_⟩,?_⟩
  · intro b h i hi
    obtain ⟨l,u,ba,bt,bp,bq,br⟩ := fixedLegal h
    exact frame b l u ba bt bp bq br (fixedOther h site) i hi
  · intro k choices kd i hi
    rcases choices with rfl|rfl <;> exact frame _ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) kd i hi

private theorem next_base (p g k : ℕ) :
    repeatedSquare p g k * repeatedSquare p g k % p = repeatedSquare p g (k+1) := by
  unfold repeatedSquare
  rw [Nat.mod_mul_mod,Nat.mul_mod_mod,←pow_add,pow_succ,Nat.mul_two]

set_option maxRecDepth 30000 in
/-- One complete exponent column on either RAM: read the actual modulus digit,
conditionally multiply the accumulator, and unconditionally square the base.
Both resulting words represent the next prefixes of binary modular powering. -/
theorem powering_column (random : Bool) (p g k : ℕ) (hp : 0<p) (m : Memory) :
    let s := 2*bitLength (p:ℤ)+2
    let h := startOffset random
    registers s m → k+2<s → m exponentIndex=((k+2:ℕ):ℤ) →
    Word s m modulus p → Word s m power (accumulator p g k) → Word s m base (repeatedSquare p g k) →
    ∃ t out, t≤35+130*s+110*s^2 ∧ run (physical random) ⟨h+119,m⟩ t=some ⟨h+368,out⟩ ∧
      registers s out ∧ (∀ l<11,out l=m l) ∧ Frame s m out ∧
      Word s out power (accumulator p g (k+1)) ∧ Word s out base (repeatedSquare p g (k+1)) := by
  let s := 2*bitLength (p:ℤ)+2
  let h := startOffset random
  dsimp only
  intro safe hk idx mP mA mB
  let a := wordAddress s modulus
  let z := updateGet m outerBit a (k+2)
  obtain ⟨tload,lb,load⟩ : Path (physical random) ⟨h+119,m⟩ ⟨h+121,z⟩ 2 :=
    get_pair (P:=physical random) (pc:=h+119) (bank:=modulus) (i:=exponentIndex) (dst:=outerBit)
      (by cases random <;> rfl) (by cases random <;> rfl) (safe.2 modulus (by decide) (by decide)) idx
      (by dsimp [a,wordAddress,addressOf]; omega)
  have digits := digit_of_word m a s (k+2) p hk mP.1 mP.2
  have db : p / 2^(k+2) = p/4/2^k := by rw [Nat.div_div_eq_div_mul,pow_add]; congr 1 <;> ring
  have tag : z outerBit = ((p/4/2^k%2:ℕ):ℤ) := by simp [z,updateGet,digits,db]
  obtain ⟨rz,keep⟩ := get_keeps safe (k+2)
  have records (b n : ℕ) (ww : Word s m b n) : Word s z b n :=
    word_of_eq ww (fun i _ => keep b i)
  have lowZ (k : ℕ) (low : k<11) : z k=m k := by
    simp (disch := omega) [z,updateGet,ptr,outerBit,Function.update_apply]
  have Fz : Frame s m z := ⟨fun k hk _ _ => lowZ k hk,fun b _ i _ => keep b i⟩
  have dispatch : step (physical random) ⟨h+121,z⟩ =
      some ⟨if p/4/2^k%2=0 then h+245 else h+122,z⟩ := by
    unfold step
    rw [show (physical random).getD (h+121) .halt = .branch .eq (reg outerBit) (imm 0) (h+245)
      from by cases random <;> rfl]
    by_cases e : p/4/2^k%2=0
    · rw [e] at tag; simp [IntRAM.read,comparison,tag,e]
    · have one : p/4/2^k%2=1 := by omega
      rw [one] at tag; simp [IntRAM.read,comparison,tag,e]
  have accStep : ∃ n, Path (physical random) ⟨h+119,m⟩ ⟨h+245,n⟩ (19+65*s+55*s^2) ∧
      registers s n ∧ Word s n power (accumulator p g (k+1)) ∧ Word s n base (repeatedSquare p g k) ∧
      Word s n modulus p ∧ (∀ l<11,n l=m l) ∧ Frame s m n := by
    have loaded : Path (physical random) ⟨h+119,m⟩ ⟨h+121,z⟩ 2 := ⟨tload,lb,load⟩
    by_cases miss : p/4/2^k%2=0
    · have skip := path1 (by simpa [miss] using dispatch)
      refine ⟨z,bound_mono (path_trans loaded skip) (by omega),rz,?_,records _ _ mB,
        records _ _ mP,lowZ,Fz⟩
      rw [←select_step p g k,if_pos miss]
      exact records _ _ mA
    · have enter := path1 (by simpa [miss] using dispatch)
      obtain ⟨t,u,path,_,_,ru,wu,low,fr,keepBank⟩ := reduce_word random .accumulator p _ _ hp
        (Nat.mod_lt _ hp) (Nat.mod_lt _ hp) z rz (records _ _ mA) (records _ _ mB) (records _ _ mP)
      have offset : ModularProduct.multiplyOffset random (ModularProduct.operation .accumulator)=h := by
        cases random <;> rfl
      rw [offset] at path
      refine ⟨u,bound_mono (path_trans (path_trans loaded enter) path) (by dsimp [s]; omega),ru,?_,
        word_of_eq (records _ _ mB) (keepBank base (.inr rfl) (by decide)),
        word_of_eq (records _ _ mP) (fr.data modulus (.inl rfl)),fun l hl => (low l hl).trans (lowZ l hl),
        Fz.trans fr⟩
      rw [←select_step p g k,if_neg miss]
      exact wu
  obtain ⟨n,r,rn,wa,wb,wp,ctrl,F⟩ := accStep
  obtain ⟨t,q,step',_,_,rq,wq,low,fr,unchanged⟩ := reduce_word random .squareBase p _ _ hp
    (Nat.mod_lt _ hp) (Nat.mod_lt _ hp) n rn wb wb wp
  have frm : ModularProduct.multiplyOffset random (ModularProduct.operation .squareBase)+122=h+245 := by
    cases random <;> rfl
  have endpoint : ModularProduct.multiplyOffset random (ModularProduct.operation .squareBase)+245=h+368 := by
    cases random <;> rfl
  rw [frm,endpoint] at step'
  obtain ⟨cost,ht,path⟩ := path_trans r step'
  refine ⟨cost,q,?_,path,rq,fun l hl => (low l hl).trans (ctrl l hl),F.trans fr,
    word_of_eq wa (unchanged power (.inl rfl) (by decide)),?_⟩
  · convert ht using 1 <;> dsimp only [s] <;> ring
  · rw [←next_base p g k]; exact wq

end TwoSquaresMachine.PowerColumns

namespace TwoSquaresMachine.PowerColumns
open ANTLocal.IntRAM Assembly Timing Multiplication

private theorem frame_copy {s b : ℕ} {m n : Memory} (h : Outside s b m n)
    (hb : legal b) (other : ∀ k, Fixed k → k ≠ b) : Frame s m n :=
  ⟨fun _ hk _ _ => Division.outside_controls h hk, fun k hk _ hi =>
    outside_limb h hb ⟨(fixedLegal hk).1,(fixedLegal hk).2.1⟩ (other k hk) hi⟩

private theorem frame_index (s : ℕ) (m : Memory) (n : ℕ) :
    Frame s m (Function.update m exponentIndex (n:ℤ)) :=
  ⟨fun k _ h _ => Function.update_of_ne h _ _, fun b _ i _ =>
    Function.update_of_ne (by dsimp [wordAddress,addressOf,exponentIndex]; omega) _ _⟩

private theorem index_regs {s : ℕ} {m : Memory} (regs : registers s m) (n : ℕ) :
    registers s (Function.update m exponentIndex (n:ℤ)) := by
  refine ⟨(Function.update_of_ne (by decide) _ _).trans regs.1, fun b lb hb => ?_⟩
  rw [Function.update_of_ne (by dsimp [exponentIndex]; omega)]
  exact regs.2 b lb hb

private theorem index_word {s b n : ℕ} {m : Memory} (h : Word s m b n) (j : ℕ) :
    Word s (Function.update m exponentIndex (j:ℤ)) b n :=
  word_of_eq h (fun _ _ => Function.update_of_ne (by dsimp [wordAddress,addressOf,exponentIndex]; omega) _ _)

private structure ExponentInv (s p g k : ℕ) (orig m : Memory) : Prop where
  regs : registers s m
  index : m exponentIndex=((k+2:ℕ):ℤ)
  frame : Frame s orig m
  powerVal : Word s m power (accumulator p g k)
  baseVal : Word s m base (repeatedSquare p g k)

set_option maxRecDepth 30000 in
private theorem power_init (random : Bool) (p g : ℕ) (hp : 1<p) (hg : g<p)
    (m : Memory) (s := 2*bitLength (p:ℤ)+2) (regs : registers s m)
    (G : Word s m generator g) (I : Word s m unitWord 1) :
    let h := startOffset random
    ∃ n, Path (physical random) ⟨h+101,m⟩ ⟨h+118,n⟩ (5+14*s) ∧ ExponentInv s p g 0 m n := by
  let h := startOffset random
  obtain ⟨a,pre,ra,fa,va⟩ := loadWord_run true (physical random) (h+101) s generator base m
    (by decide) (by decide) regs (by cases random <;> unfold Occurs <;> decide)
  obtain ⟨b,next,rb,fb,vb⟩ := loadWord_run true (physical random) (h+109) s unitWord power a
    (by decide) (by decide) ra (by cases random <;> unfold Occurs <;> decide)
  have aa : Frame s m a := frame_copy fa (by decide) (fun k hk => fixedOther hk .squareBase)
  have bb : Frame s a b := frame_copy fb (by decide) (fun k hk => fixedOther hk .accumulator)
  have readI := word_of_eq I (aa.data unitWord (.inr (.inr (.inr rfl))))
  have baseA : Word s a base g := ⟨sameBits va G.1,(valCongr va).trans G.2⟩
  have baseB := word_of_eq baseA (fun i hi => outside_limb fb (by decide) (by decide) (by decide) hi)
  have powerB : Word s b power 1 := ⟨sameBits vb readI.1,(valCongr vb).trans readI.2⟩
  let n := Function.update b exponentIndex (2:ℤ)
  have index : Path (physical random) ⟨h+117,b⟩ ⟨h+118,n⟩ 1 := by
    apply path1; unfold step
    rw [show (physical random).getD (h+117) .halt = .arithmetic .add (imm 2) (imm 0) (.direct exponentIndex)
      from by cases random <;> rfl]
    simp [n,IntRAM.read,arithmetic,address]
  refine ⟨n,bound_mono (path_trans (path_trans pre next) index) (by simp only [↓reduceIte]; omega),
    index_regs rb 2,Function.update_self ..,(aa.trans bb).trans (frame_index s b 2),?_,?_⟩
  · simpa [accumulator,Nat.mod_one,Nat.mod_eq_of_lt hp,n] using index_word powerB 2
  · simpa [repeatedSquare,Nat.mod_eq_of_lt hg] using index_word baseB 2

set_option maxRecDepth 30000 in
/-- The concrete trial code computes gamma^((p-1)/4) modulo p and then
its reduced square. The generator, modulus and reconstruction controls survive
the whole deterministic segment, including in the randomized wrapper. -/
theorem candidate_power (random : Bool) (p g : ℕ) (hp : 1<p) (cong : p%4=1) (hg : g<p)
    (m : Memory) :
    let w := bitLength (p:ℤ)
    let s := 2*w+2
    let h := startOffset random
    let root := g^((p-1)/4)%p
    registers s m → m width=(w:ℤ) → Word s m modulus p → Word s m generator g → Word s m unitWord 1 →
    ∃ out, Path (physical random) ⟨h+101,m⟩ ⟨h+493,out⟩
      (22+79*s+55*s^2+(w-2)*(38+130*s+110*s^2)) ∧
      registers s out ∧ Frame s m out ∧ Word s out power root ∧ Word s out product (root^2%p) := by
  let w := bitLength (p:ℤ)
  let s := 2*w+2
  let h := startOffset random
  dsimp only
  intro regs wid mP mG mI
  have pos : 0<p := by omega
  have cap : p < 2^w := (Nat.lt_size_self p).trans_le (Nat.pow_le_pow_right (by decide)
    (show p.size≤w from le_max_right _ _))
  have ww : 2≤w := by
    by_contra! contra
    have := Nat.pow_le_pow_right (n:=2) (by decide) (show w≤1 by omega)
    norm_num at this
    omega
  let C := 38+130*s+110*s^2
  have routes (k : ℕ) (hk : k≤w-2) : ∃ u, Path (physical random) ⟨h+101,m⟩ ⟨h+118,u⟩
      (5+14*s + k*C) ∧ ExponentInv s p g k m u := by
    induction k with
    | zero =>
      obtain ⟨n,path,inv⟩ := power_init random p g hp hg m s regs mG mI
      exact ⟨n,by simpa using path,inv⟩
    | succ k ih =>
      obtain ⟨n,path,inv⟩ := ih (by omega)
      have wN : n width = (w:ℤ) := (inv.frame.low width (by decide) (by decide) (by decide)).trans wid
      have small : k+2<w := by omega
      have before : Path (physical random) ⟨h+118,n⟩ ⟨h+119,n⟩ 1 := by
        apply path1; unfold step
        rw [show (physical random).getD (h+118) .halt = .branch .ge (reg exponentIndex) (reg width) (h+370)
          from by cases random <;> rfl]
        have neg : ¬(w:ℤ) ≤ ((k+2:ℕ):ℤ) := by exact_mod_cast Nat.not_le.mpr small
        simp [IntRAM.read,comparison,inv.index,wN,neg] <;> omega
      obtain ⟨t,z,bt,run,rz,low,f,powerZ,baseZ⟩ := powering_column random p g k pos n inv.regs
        (by change k+2<2*w+2; omega) inv.index (word_of_eq mP (inv.frame.data modulus (.inl rfl)))
        inv.powerVal inv.baseVal
      have stage : Path (physical random) ⟨h+119,n⟩ ⟨h+368,z⟩ (35+130*s+110*s^2) := ⟨t,bt,run⟩
      let v := Function.update z exponentIndex (((k+2+1:ℕ)):ℤ)
      have stepI : Path (physical random) ⟨h+368,z⟩ ⟨h+369,v⟩ 1 :=
        incr_step (P:=physical random) (pc:=h+368) (by cases random <;> rfl)
          ((low exponentIndex (by decide)).trans inv.index)
      have back : Path (physical random) ⟨h+369,v⟩ ⟨h+118,v⟩ 1 := by
        apply path1; unfold step
        rw [show (physical random).getD (h+369) .halt = .branch .eq (imm 0) (imm 0) (h+118)
          from by cases random <;> rfl]
        simp [IntRAM.read,comparison]
      refine ⟨v,bound_mono (path_trans (path_trans (path_trans (path_trans path before) stage) stepI) back)
          (by dsimp only [C,s,w]; rw [Nat.succ_mul]; ring_nf; omega),index_regs rz _,?_,
        (inv.frame.trans f).trans (frame_index s z _),index_word powerZ _,index_word baseZ _⟩
      simp [v] <;> omega
  obtain ⟨z,loop,inv⟩ := routes (w-2) le_rfl
  have wZ : z width=(w:ℤ) := (inv.frame.low width (by decide) (by decide) (by decide)).trans wid
  have idx : z exponentIndex=(w:ℤ) := by rw [inv.index,Nat.sub_add_cancel ww]
  have done : Path (physical random) ⟨h+118,z⟩ ⟨h+370,z⟩ 1 := by
    apply path1; unfold step
    rw [show (physical random).getD (h+118) .halt = .branch .ge (reg exponentIndex) (reg width) (h+370)
      from by cases random <;> rfl]
    simp [IntRAM.read,comparison,idx,wZ]
  have qsmall : p/4 < 2^(w-2) := by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0<4)).mpr
    rw [←Nat.sub_add_cancel ww,pow_add] at cap
    simpa using cap
  have expo : accumulator p g (w-2) = g^((p-1)/4)%p := by
    unfold accumulator
    rw [Nat.mod_eq_of_lt qsmall,show p/4=(p-1)/4 by omega]
  have wordZ := inv.powerVal
  rw [expo] at wordZ
  obtain ⟨t,u,finish,_,_,ru,wordU,_,fr,keep⟩ := reduce_word random .squareResult p _ _ pos
    (Nat.mod_lt _ pos) (Nat.mod_lt _ pos) z inv.regs wordZ wordZ (word_of_eq mP (inv.frame.data modulus (.inl rfl)))
  rw [show ModularProduct.multiplyOffset random (ModularProduct.operation .squareResult)+122=h+370
          from by cases random <;> rfl,
      show ModularProduct.multiplyOffset random (ModularProduct.operation .squareResult)+245=h+493
          from by cases random <;> rfl] at finish
  refine ⟨u,bound_mono (path_trans (path_trans loop done) finish) ?_,ru,inv.frame.trans fr,
    word_of_eq wordZ (keep power (.inl rfl) (by decide)),by rw [pow_two]; exact wordU⟩
  dsimp only [s,C,w]
  omega

end TwoSquaresMachine.PowerColumns

namespace TwoSquaresMachine.PowerColumns
open ANTLocal.IntRAM Assembly Timing Multiplication
private abbrev rangeCode := RandomIntRAM.deterministicCode randomizedProgram
private def cmpPC (one : Bool) := if one then 109 else 97
private def compared (one : Bool) := if one then unitWord else modulus

set_option maxRecDepth 20000 in
private theorem range_cmp_fetch (one : Bool) :
    Occurs rangeCode (cmpPC one) (compareWords generator (compared one)) := by
  intro i
  change Fin 11 at i
  cases one <;> fin_cases i <;> rfl

private def rangeSegment (one : Bool) := Division.mask rangeCode (cmpPC one) (cmpPC one+11)

private theorem range_cmp_loc (one : Bool) :
    Occurs (rangeSegment one) (cmpPC one) (compareWords generator (compared one)) := by
  intro i
  rw [rangeSegment,Division.mask_fetch,if_pos (by have hi : i.val<11 := i.isLt;omega)]
  exact range_cmp_fetch one i

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem range_cmp_frame (one : Bool) (k : ℕ) (hk : k<11) :
    (rangeSegment one).all (Division.protects k)=true := by
  cases one <;> interval_cases k <;> decide

private theorem range_cmp (one : Bool) (a b s : ℕ) (m : Memory) (regs : registers s m)
    (A : Word s m generator a) (B : Word s m (compared one) b) :
    ∃ u, Path rangeCode ⟨cmpPC one,m⟩ ⟨cmpPC one+11,u⟩ (3+9*s) ∧
      (u ord<0 ↔ a<b) ∧ (∀ i<11,u i=m i) ∧ (∀ i, 32 ≤ i → u i=m i) := by
  obtain ⟨u,r,o,fr,c⟩ := compareWords_run (rangeSegment one) (cmpPC one) generator (compared one)
    (wordAddress s generator) (wordAddress s (compared one)) s m (range_cmp_loc one)
    (by decide) (by cases one <;> decide) (by dsimp [wordAddress,addressOf]; omega)
    (by dsimp [wordAddress,addressOf]; omega) (regs.2 generator (by decide) (by decide))
    (regs.2 (compared one) (by cases one <;> decide) (by cases one <;> decide)) regs.1
  refine ⟨u,⟨_,c,Division.lift_run r⟩,?_,fun i hi => Division.stable_run (range_cmp_frame one i hi) r,fr⟩
  rw [o,(highestDifference_spec _ _ _ _ A.1 B.1).1,A.2,B.2]
  exact_mod_cast Iff.rfl

private theorem range_regs {s : ℕ} {m u : Memory} (h : registers s m)
    (low : ∀ i<11,u i=m i) (high : ∀ i, 32 ≤ i → u i=m i) : registers s u :=
  ⟨(low _ (by decide)).trans h.1,fun b l t => (high b l).trans (h.2 b l t)⟩

private theorem range_word {s b n : ℕ} {m u : Memory} (h : Word s m b n)
    (high : ∀ i, 32 ≤ i → u i=m i) : Word s u b n :=
  word_of_eq h (fun i _ => high _ (by dsimp [wordAddress,addressOf];omega))

set_option maxRecDepth 30000 in
/-- The two real post-draw range comparisons send exactly the nonzero words
below the modulus to exponentiation. All input words and scalar controls
are preserved on both the exponentiation and retry exits. -/
theorem range_dispatch (p g s time : ℕ) (m : Memory) (regs : registers s m)
    (mp : Word s m modulus p) (gg : Word s m generator g) (one : Word s m unitWord 1)
    (flag : m accepted=0) :
    ∃ k u, k≤10+18*s ∧ RandomIntRAM.runSegment randomizedProgram ⟨⟨97,m⟩,.running,time⟩ k =
      PMF.pure ⟨⟨if 0<g ∧ g<p then 121 else 91,u⟩,.running,time+k⟩ ∧
      (∀ i<11,u i=m i) ∧ (∀ i, 32 ≤ i → u i=m i) := by
  obtain ⟨a,hA,tagA,loA,hiA⟩ := range_cmp false g p s m regs gg mp
  change Path rangeCode ⟨97,m⟩ ⟨108,a⟩ (3+9*s) at hA
  have upper : step rangeCode ⟨108,a⟩=some ⟨if g<p then 109 else 527,a⟩ := by
    unfold step
    rw [show rangeCode.getD 108 .halt = .branch .ge (reg ord) (imm 0) 527 from rfl]
    by_cases inside : g<p
    · simp [IntRAM.read,comparison,inside,not_le_of_gt (tagA.mpr inside)]
    · simp [IntRAM.read,comparison,inside,le_of_not_gt (tagA.not.mpr inside)]
  have retry (u : Memory) (reset : u accepted=0) : Path rangeCode ⟨527,u⟩ ⟨91,u⟩ 2 := by
    have a : Path rangeCode ⟨527,u⟩ ⟨90,u⟩ 1 := path1 (by rfl)
    have b : Path rangeCode ⟨90,u⟩ ⟨91,u⟩ 1 := by
      apply path1;unfold step
      rw [show rangeCode.getD 90 .halt = .branch .ne (reg accepted) (imm 0) 528 from rfl]
      simp [IntRAM.read,comparison,reset]
    exact path_trans a b
  by_cases small : g<p
  · have entered := path_trans hA (path1 (by simpa [small] using upper))
    obtain ⟨b,hB,tagB,loB,hiB⟩ := range_cmp true g 1 s a (range_regs regs loA hiA)
      (range_word gg hiA) (range_word one hiA)
    change Path rangeCode ⟨109,a⟩ ⟨120,b⟩ (3+9*s) at hB
    have low (i : ℕ) (hi : i<11) := (loB i hi).trans (loA i hi)
    have high (i : ℕ) (hi : 32 ≤ i) := (hiB i hi).trans (hiA i hi)
    have lowBranch : step rangeCode ⟨120,b⟩=some ⟨if 0<g then 121 else 527,b⟩ := by
      unfold step
      rw [show rangeCode.getD 120 .halt = .branch .lt (reg ord) (imm 0) 527 from rfl]
      by_cases positive : 0<g
      · simp [IntRAM.read,comparison,positive,tagB.not.mpr (show ¬g<1 by omega)]
      · simp [IntRAM.read,comparison,positive,tagB.mpr (show g<1 by omega)]
    by_cases positive : 0<g
    · obtain ⟨k,c,r⟩ := path_trans (path_trans entered hB) (path1 (by simpa [positive] using lowBranch))
      exact ⟨k,b,by omega,by simpa [positive,small] using runSegment_of_projection _ _ _ time k r,low,high⟩
    · obtain ⟨k,c,r⟩ := path_trans (path_trans (path_trans entered hB)
        (path1 (by simpa [positive] using lowBranch))) (retry b ((low accepted (by decide)).trans flag))
      exact ⟨k,b,by omega,by simpa [positive] using runSegment_of_projection _ _ _ time k r,low,high⟩
  · obtain ⟨k,c,r⟩ := path_trans (path_trans hA (path1 (by simpa [small] using upper)))
      (retry a ((loA accepted (by decide)).trans flag))
    exact ⟨k,a,by omega,by simpa [small] using runSegment_of_projection _ _ _ time k r,loA,hiA⟩

end TwoSquaresMachine.PowerColumns

namespace TwoSquaresMachine.Timing
open ANTLocal.RandomIntRAM
open scoped ENNReal

private theorem mean_sample {α : Type*} (μ : PMF α) (f : α → RandomIntRAM.State)
    (test : RandomIntRAM.State → ℝ≥0∞) :
    runMean (μ.map f) test = ∑' x, μ x * test (f x) := by
  classical
  unfold runMean
  simp_rw [PMF.map_apply,← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro x
  simpa only [ite_mul,zero_mul] using tsum_ite_eq (f x) (fun s => μ x * test s)

private theorem bounded_spending (P : RandomIntRAM.Program) (no : NoOracle P) (s : RandomIntRAM.State) (n : ℕ) :
    runMean (runSegment P s n) spent ≤ ((s.time+n:ℕ):ℝ≥0∞) := by
  rw [← mean_const (runSegment P s n) ((s.time+n:ℕ):ℝ≥0∞)]
  apply mean_mono
  intro v hv
  change (v.time:ℝ≥0∞) ≤ ((s.time+n:ℕ):ℝ≥0∞)
  exact_mod_cast segment_clock_le P no s n v hv

/-- A bounded trial with success probability at least one quarter and
history-independent resampling has expected total duration at most four
trial budgets. Trials may have word-dependent lengths. This argument applies
directly to each finite horizon of the instruction-level RAM semantics. -/
theorem segment_mean_of_trials {α : Type*} (P : RandomIntRAM.Program) (no : NoOracle P)
    (Ready : RandomIntRAM.State → Prop) (μ : PMF α) (good : α → Prop) [DecidablePred good]
    (d B : ℕ) (draw_pos : 0<d)
    (miss : (∑' x, μ x * (if good x then 0 else 1)) ≤ (3:ℝ≥0∞)/4)
    (trial : ∀ s, Ready s → ∃ f : α → RandomIntRAM.State,
      runSegment P s d=μ.map f ∧ ∀ x, ∃ k u, d+k≤B ∧
        runSegment P (f x) k=PMF.pure u ∧ u.time≤s.time+B ∧ (if good x then u.status≠.running else Ready u)) :
    ∀ n s, Ready s → runMean (runSegment P s n) spent ≤ (s.time:ℝ≥0∞)+4*(B:ℝ≥0∞) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s ready
    by_cases short : n≤B
    · calc
        _ ≤ ((s.time+n:ℕ):ℝ≥0∞) := bounded_spending P no s n
        _ ≤ (s.time:ℝ≥0∞)+4*(B:ℝ≥0∞) := by
          push_cast
          gcongr
          calc (n:ℝ≥0∞) ≤ B := by exact_mod_cast short
               _ ≤ 4*(B:ℝ≥0∞) := by convert mul_le_mul_left (show (1:ℝ≥0∞)≤4 by norm_num) (B:ℝ≥0∞) using 1; simp
    · obtain ⟨f,draw,laws⟩ := trial s ready
      have point (x : α) : runMean (runSegment P (f x) (n-d)) spent ≤
          ((s.time:ℝ≥0∞)+B) + (if good x then 0 else 1)*(4*(B:ℝ≥0∞)) := by
        obtain ⟨k,u,allCost,series,clock,branch⟩ := laws x
        have h₀ : n-d=k+((n-d)-k) := by omega
        rw [h₀,Acceptance.split_segment,series,PMF.pure_bind]
        have ht : (u.time:ℝ≥0∞)≤(s.time:ℝ≥0∞)+B := by exact_mod_cast clock
        by_cases accepted : good x
        · rw [if_pos accepted] at branch ⊢
          simpa [segment_absorbed P u branch,mean_pure,spent] using ht
        · rw [if_neg accepted] at branch ⊢
          simp only [one_mul]
          exact (ih (n-d-k) (by omega) u branch).trans (add_le_add_left ht _)
      have gap : d≤n := by
        obtain ⟨x⟩ := μ.support_nonempty
        obtain ⟨k,u,h,_⟩ := laws x
        omega
      have split : runSegment P s n=(μ.map f).bind (fun u => runSegment P u (n-d)) := by
        conv_lhs => rw [show n=d+(n-d) by omega]
        rw [Acceptance.split_segment,draw]
      rw [split,mean_bind,mean_sample]
      calc
        _ ≤ ∑' x, μ x * (((s.time:ℝ≥0∞)+B) + (if good x then 0 else 1)*(4*(B:ℝ≥0∞))) :=
          ENNReal.tsum_le_tsum (fun x => mul_le_mul_right (point x) _)
        _ = ((s.time:ℝ≥0∞)+B) + (∑' x,μ x * (if good x then 0 else 1))*(4*(B:ℝ≥0∞)) := by
          simp only [mul_add,←mul_assoc,ENNReal.tsum_add,ENNReal.tsum_mul_right,μ.tsum_coe,one_mul]
        _ ≤ ((s.time:ℝ≥0∞)+B) + ((3:ℝ≥0∞)/4)*(4*(B:ℝ≥0∞)) := by gcongr
        _ = (s.time:ℝ≥0∞)+4*(B:ℝ≥0∞) := by
          rw [←mul_assoc,ENNReal.div_mul_cancel (by norm_num) (by norm_num),add_assoc]
          congr 1
          rw [show (4:ℝ≥0∞)=1+3 by norm_num,add_mul,one_mul]

/-- Prefix initialization followed by such trials bounds the program's
canonical supremum of expected elapsed instruction time. -/
theorem expectedTime_of_ready_prefix (P : RandomIntRAM.Program) (no : NoOracle P) (input : List ℤ)
    (n₀ B : ℕ) (s : RandomIntRAM.State) (init : run P noOracles input n₀=PMF.pure s)
    (clock : s.time≤n₀)
    (tail : ∀ n, runMean (runSegment P s n) spent ≤ (s.time:ℝ≥0∞)+4*(B:ℝ≥0∞)) :
    expectedTime P noOracles input ≤ (n₀:ℝ≥0∞)+4*(B:ℝ≥0∞) := by
  change (⨆ n,runMean (run P noOracles input n) spent) ≤ _
  apply iSup_le
  intro n
  have more := clock_mono P no input (show n≤n₀+n by omega)
  dsimp only at more
  rw [run_add_segment,init,PMF.pure_bind] at more
  exact more.trans ((tail n).trans (add_le_add_left (by exact_mod_cast clock) _))

end TwoSquaresMachine.Timing

namespace TwoSquaresMachine.Reconstruction
open ANTLocal.IntRAM Assembly Timing Multiplication
open ThresholdEEA (readPairs pairs nextRow)

/-- At the common head of each padded execution, the four binary banks
represent adjacent signed source rows, using magnitudes for the two coefficients. -/
structure RowInvariant (s p n j : ℕ) (m : Memory) (prev cur : ANTLocal.Euclid.Row) : Prop where
  regs : registers s m
  modWord : Holds s m modulus p
  rp : Holds s m prevR prev.r
  rc : Holds s m currR cur.r
  tp : Holds s m prevT prev.t.natAbs
  tc : Holds s m currT cur.t.natAbs
  limit : m roundLimit=(n:ℤ)
  count : m iteration=(j:ℤ)
  looking : m searching=1

private theorem enter_row {r : Bool} {s p n j : ℕ} {m : Memory} {prev cur : ANTLocal.Euclid.Row}
    (H : RowInvariant s p n j m prev cur) (hj : j<n) :
    run (machine r) ⟨loopHead r,m⟩ 2=some ⟨loopHead r+2,m⟩ := by
  let P := machine r
  let pc := loopHead r
  have code := idleCode r
  have lt : ¬ (n:ℤ) ≤ j := by exact_mod_cast hj.not_ge
  have e1 : step P ⟨pc,m⟩ = some ⟨pc+1,m⟩ := by
    unfold step;rw [code.test];simp [IntRAM.read,comparison,H.count,H.limit,lt]
  have e2 : step P ⟨pc+1,m⟩ = some ⟨pc+2,m⟩ := by
    unfold step;rw [code.skip];simp [IntRAM.read,comparison,H.looking]
  change run P ⟨pc,m⟩ 2 = some ⟨pc+2,m⟩
  simp only [run,Option.bind_some,e1,e2]

private theorem advance_row {r : Bool} {s p n j : ℕ} {m : Memory} {prev cur : ANTLocal.Euclid.Row}
    (H : RowInvariant s p n j m prev cur) :
    let u := Function.update m iteration ((j+1:ℕ):ℤ)
    run (machine r) ⟨loopHead r+236,m⟩ 2=some ⟨loopHead r,u⟩ ∧
      RowInvariant s p n (j+1) u prev cur := by
  let P := machine r
  let pc := loopHead r
  let u := Function.update m iteration ((j+1:ℕ):ℤ)
  have code := idleCode r
  have a : step P ⟨pc+236,m⟩=some ⟨pc+237,u⟩ := by
    unfold step;rw [code.bump];simp [IntRAM.read,arithmetic,address,u,H.count]
  have b : step P ⟨pc+237,u⟩=some ⟨pc,u⟩ := by
    unfold step;rw [code.jump];simp [IntRAM.read,comparison,pc]
  have rr : run P ⟨pc+236,m⟩ 2=some ⟨pc,u⟩ := by simp only [run,Option.bind_some,a,b]
  refine ⟨rr,low_reg _ (by decide) (by decide) H.regs,
    write_low _ (by decide) H.modWord,write_low _ (by decide) H.rp,write_low _ (by decide) H.rc,
    write_low _ (by decide) H.tp,write_low _ (by decide) H.tc,?_,Function.update_self ..,?_⟩
  · exact (Function.update_of_ne (by decide : roundLimit≠iteration) ..).trans H.limit
  · exact (Function.update_of_ne (by decide : searching≠iteration) ..).trans H.looking

/-- An entry-to-square certificate includes the banks and control registers
that the following comparison and the next Euclidean row need to read. -/
private def SquareKernel (r : Bool) (s : ℕ) : Prop :=
  ∀ p n j m prev cur, RowInvariant s p n j m prev cur → cur.r*cur.r < 2^s →
    ∃ t u, t ≤ 8+31*s+23*s^2 ∧
      run (machine r) ⟨loopHead r+2,m⟩ t=some ⟨loopHead r+58,u⟩ ∧
      RowInvariant s p n j u prev cur ∧ Holds s u product (cur.r*cur.r)

private def StepKernel (r : Bool) (s : ℕ) : Prop :=
  ∀ p n j m prev cur, RowInvariant s p n j m prev cur → 0<cur.r →
    ThresholdEEA.OppositeCoefficients prev cur →
    prev.t.natAbs + prev.r / cur.r * cur.t.natAbs < 2^s →
    ∃ t u, t ≤ 30+130*s+70*s^2 ∧
      run (machine r) ⟨loopHead r+72,m⟩ t=some ⟨loopHead r+236,u⟩ ∧
      RowInvariant s p n j u cur (nextRow prev cur)

private theorem high_held {s B X : ℕ} {m n : Memory}
    (f : ∀ i : ℕ, 32 ≤ i → n i=m i) (h : Holds s m B X) : Holds s n B X := by
  apply taken (m:=m) _ h
  intro i _
  exact f _ (by have := bank_large s B;omega)

private theorem high_regs {s : ℕ} {m n : Memory}
    (f : ∀ i : ℕ, 32 ≤ i → n i=m i) (spanOK : n span=m span) (re : registers s m) :
    registers s n :=
  ⟨spanOK.trans re.1,fun b lo hi => (f b lo).trans (re.2 b lo hi)⟩

private theorem row_before_division {r : Bool} {s p n j : ℕ} {m : Memory}
    {prev cur : ANTLocal.Euclid.Row} (H : RowInvariant s p n j m prev cur)
    (square : Holds s m product (cur.r*cur.r)) (large : ¬cur.r < Nat.sqrt p+1) :
    ∃ t u, t≤5+9*s ∧ run (machine r) ⟨loopHead r+58,m⟩ t=some ⟨loopHead r+72,u⟩ ∧
      RowInvariant s p n j u prev cur := by
  obtain ⟨k,u,hk,runC,check,frame,ws,iter,lim,srch⟩ := threshold_compare r s p cur.r m
    H.regs square.1 H.modWord.1 square.2 H.modWord.2
  have pos : 0<u ord := lt_of_not_ge (fun h => large (check.mp h))
  have gate := divideGate (machine r) (loopHead r) u (gateCode r) pos (srch.trans H.looking)
  exact ⟨_,u,by omega,run_join runC gate,high_regs frame ws H.regs,high_held frame H.modWord,
    high_held frame H.rp,high_held frame H.rc,high_held frame H.tp,high_held frame H.tc,
    lim.trans H.limit,iter.trans H.count,srch.trans H.looking⟩

private theorem reach_selected (r : Bool) (p b : ℕ) (hp : 0<p) (hb : b≤p)
    (squareCode : SquareKernel r (2*p.size+2)) (stepCode : StepKernel r (2*p.size+2))
    (n : ℕ) (prev cur : ANTLocal.Euclid.Row) (j : ℕ) (m : Memory)
    (H : RowInvariant (2*p.size+2) p n j m prev cur)
    (rows : ∀ z ∈ readPairs (Nat.sqrt p+1) prev cur, z ∈ pairs p b (Nat.sqrt p+1))
    (fuel : j+(readPairs (Nat.sqrt p+1) prev cur).length+1 ≤ n) :
    let s := 2*p.size+2
    let selected := ThresholdEEA.read (Nat.sqrt p+1) prev cur
    ∃ t u, t ≤ 300*(s+1)^2*((readPairs (Nat.sqrt p+1) prev cur).length+1)+4*(n-j) ∧
      run (machine r) ⟨loopHead r,m⟩ t=some ⟨loopHead r+238,u⟩ ∧
      registers s u ∧ Holds s u currR selected.r ∧ Holds s u currT selected.t.natAbs := by
  let s := 2*p.size+2
  let k := Nat.sqrt p+1
  have room : j<n := by omega
  have first := enter_row (r:=r) H room
  by_cases small : cur.r < k
  · have can : p < 2^s :=
      (Nat.lt_size_self p).trans_le (Nat.pow_le_pow_right (by decide) (show p.size≤s by dsimp [s];omega))
    have fit := ((ThresholdEEA.reconstruct_guard p cur.r).mp small).trans_lt can
    obtain ⟨a,v,ca,sa,sv,prod⟩ := squareCode _ _ _ _ _ _ H fit
    have path := threshold_routes r s p cur.r j n v sv.regs prod.1 sv.modWord.1 prod.2 sv.modWord.2
      sv.looking sv.count sv.limit room
    rw [if_pos small] at path
    obtain ⟨d,u,cd,sd,_,_,sp,fr⟩ := path
    have stop : cur.r=0 ∨ cur.r<k := Or.inr small
    change ∃ t u, t ≤ 300*(s+1)^2*((readPairs k prev cur).length+1)+4*(n-j) ∧ _
    rw [readPairs,dif_pos stop]
    change ∃ t u, t ≤ 300*(s+1)^2*(0+1)+4*(n-j) ∧ _ ∧
      registers s u ∧ Holds s u currR (ThresholdEEA.read k prev cur).r ∧
      Holds s u currT (ThresholdEEA.read k prev cur).t.natAbs
    rw [ThresholdEEA.read,dif_pos stop]
    refine ⟨_,u,?_,run_join (run_join first sa) sd,high_regs fr sp sv.regs,
      high_held fr sv.rc,high_held fr sv.tc⟩
    have pad : n-(j+1) ≤ n-j := by omega
    change a ≤ 8+31*s+23*s^2 at ca
    have bb : 2+(8+31*s+23*s^2)+(9+9*s) ≤ 300*(s+1)^2 := by nlinarith
    omega
  · have cont : ¬(cur.r=0 ∨ cur.r<k) := by
      intro he; rcases he with zero|short
      · exact small (zero ▸ Nat.zero_lt_succ _)
      · exact small short
    have listEq : readPairs k prev cur=(prev,cur)::readPairs k cur (nextRow prev cur) := by
      rw [readPairs,dif_neg cont]
    have mem : (prev,cur) ∈ pairs p b k := rows _ (listEq ▸ List.mem_cons_self)
    have source := ThresholdEEA.reconstruct_active_bounds p b hp hb _ mem
    rcases source with ⟨_,_,_,pos,_,fit,_,_,_,_,sumFit,_,decr⟩
    obtain ⟨sign,_,_⟩ := ThresholdEEA.pairs_invariant p b k _ mem
    obtain ⟨a,v,ca,sa,sv,prod⟩ := squareCode _ _ _ _ _ _ H fit
    obtain ⟨d,u,cd,sd,su⟩ := row_before_division (r:=r) sv prod small
    obtain ⟨e,y,ce,se,sy⟩ := stepCode _ _ _ _ _ _ su pos sign sumFit
    obtain ⟨endRun,after⟩ := advance_row (r:=r) sy
    have sub (z) (hz : z ∈ readPairs k cur (nextRow prev cur)) : z ∈ pairs p b k :=
      rows _ (listEq ▸ List.mem_cons_of_mem _ hz)
    change j+(readPairs k prev cur).length+1≤n at fuel
    rw [listEq,List.length_cons] at fuel
    obtain ⟨t,out,ct,st,co,ro,tOut⟩ := reach_selected r p b hp hb squareCode stepCode n
      cur (nextRow prev cur) (j+1) _ after sub (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using fuel)
    change ∃ t u, t ≤ 300*(s+1)^2*((readPairs k prev cur).length+1)+4*(n-j) ∧ _ ∧
      registers s u ∧ Holds s u currR (ThresholdEEA.read k prev cur).r ∧
      Holds s u currT (ThresholdEEA.read k prev cur).t.natAbs
    rw [listEq,List.length_cons,ThresholdEEA.read,dif_neg cont]
    refine ⟨_,out,?_,run_join (run_join (run_join (run_join (run_join first sa) sd) se) endRun) st,co,ro,tOut⟩
    change a≤8+31*s+23*s^2 at ca
    change e≤30+130*s+70*s^2 at ce
    change t≤300*(s+1)^2*((readPairs k cur (nextRow prev cur)).length+1)+4*(n-(j+1)) at ct
    have per : 2+(8+31*s+23*s^2)+(5+9*s)+(30+130*s+70*s^2)+2 ≤ 300*(s+1)^2 := by nlinarith
    have divs := (readPairs k cur (nextRow prev cur)).length
    rw [Nat.mul_succ]
    omega
termination_by cur.r
decreasing_by exact Nat.mod_lt _ pos

end TwoSquaresMachine.Reconstruction

namespace TwoSquaresMachine.Reconstruction
open ANTLocal.IntRAM Assembly Timing Multiplication

private def LowerFrame (a b : Memory) := ∀ k<11,b k=a k
private def MulAt (r : Bool) (s off l h : ℕ) : Prop :=
  ∀ (a b : ℕ) (m : Memory), registers s m → Holds s m l a → Holds s m h b → a*b<2^s →
    ∃ k u, k≤8+31*s+23*s^2 ∧
      run (machine r) ⟨loopHead r+off,m⟩ k=some ⟨loopHead r+(off+56),u⟩ ∧
      registers s u ∧ Holds s u product (a*b) ∧
      (∀ v, legal v → v≠product → v≠term → v≠accumulator → ∀ i<s,limb s u v i=limb s m v i) ∧
      LowerFrame m u
private def DivAt (r : Bool) (s : ℕ) : Prop :=
  ∀ (a b : ℕ) (m : Memory), registers s m → Holds s m prevR a → Holds s m currR b → 0<b →
    ∃ k u, k≤6+27*s+32*s^2 ∧
      run (machine r) ⟨loopHead r+72,m⟩ k=some ⟨loopHead r+131,u⟩ ∧
      registers s u ∧ Holds s u quotient (a/b) ∧ Holds s u residue (a%b) ∧
      (∀ v, legal v → v≠quotient → v≠residue → ∀ i<s,limb s u v i=limb s m v i) ∧
      LowerFrame m u

private theorem square_kernel_of_mul (r : Bool) (s : ℕ) (sq : MulAt r s 2 currR currR) :
    SquareKernel r s := by
  intro p n j m prev cur row cap
  obtain ⟨k,u,cost,path,regs,square,fr,low⟩ := sq _ _ m row.regs row.rc row.rc cap
  have keep {bank x} (v : legal bank) (h : bank≠product) (h' : bank≠term) (h'' : bank≠accumulator)
      (vold : Holds s m bank x) : Holds s u bank x := taken (fr _ v h h' h'') vold
  exact ⟨k,u,cost,path,⟨regs,keep (by decide) (by decide) (by decide) (by decide) row.modWord,
    keep (by decide) (by decide) (by decide) (by decide) row.rp,
    keep (by decide) (by decide) (by decide) (by decide) row.rc,
    keep (by decide) (by decide) (by decide) (by decide) row.tp,
    keep (by decide) (by decide) (by decide) (by decide) row.tc,
    (low _ (by decide)).trans row.limit,(low _ (by decide)).trans row.count,
    (low _ (by decide)).trans row.looking⟩,square⟩

private theorem step_kernel_of_arithmetic (r : Bool) (s : ℕ) (divide : DivAt r s)
    (multiply : MulAt r s 147 quotient currT) : StepKernel r s := by
  intro p n j m prev cur row positive signs cap
  obtain ⟨a,u,ca,pa,ra,quot,rem,fa,la⟩ := divide _ _ _ row.regs row.rp row.rc positive
  have dk {bank X} (h : legal bank) (hn : bank≠quotient) (hr : bank≠residue)
      (inword : Holds s m bank X) : Holds s u bank X := taken (fa _ h hn hr) inword
  obtain ⟨b,v,cb,pb,rb,pr,cr,qv,vp,vc,ib,sb,lb,mb⟩ := active_remainder_writeback r s prev cur u
    ra (dk (by decide) (by decide) (by decide) row.rc) rem quot (dk (by decide) (by decide) (by decide) row.tp)
    (dk (by decide) (by decide) (by decide) row.tc)
  obtain ⟨c,z,cc,pc,rc,qT,fc,lc⟩ := multiply _ _ _ rb qv vc (by omega)
  have mk {bank x} (h : legal bank) (h1 : bank≠product) (h2 : bank≠term) (h3 : bank≠accumulator)
      (inword : Holds s v bank x) : Holds s z bank x := taken (fc _ h h1 h2 h3) inword
  obtain ⟨d,out,cd,pd,rd,orr,orc,otp,otc,id,sd,ld,md⟩ := active_row_writeback r s prev cur z rc signs
    (mk (by decide) (by decide) (by decide) (by decide) vp)
    (mk (by decide) (by decide) (by decide) (by decide) vc) qT
    (mk (by decide) (by decide) (by decide) (by decide) pr)
    (mk (by decide) (by decide) (by decide) (by decide) cr) cap
  have modulusV := taken mb (dk (by decide) (by decide) (by decide) row.modWord)
  have modulusZ := mk (by decide) (by decide) (by decide) (by decide) modulusV
  refine ⟨_,out,?_,run_join (run_join (run_join pa pb) pc) pd,
    rd,taken md modulusZ,orr,orc,otp,otc,?_,?_,?_⟩
  · nlinarith
  · exact ld.trans ((lc _ (by decide)).trans (lb.trans ((la _ (by decide)).trans row.limit)))
  · exact id.trans ((lc _ (by decide)).trans (ib.trans ((la _ (by decide)).trans row.count)))
  · exact sd.trans ((lc _ (by decide)).trans (sb.trans ((la _ (by decide)).trans row.looking)))

private theorem reconstruct_with_kernels (r : Bool) (p b : ℕ) (hp : 0<p) (hb : b≤p)
    (s : ℕ) (width : s=2*p.size+2) (m : Memory)
    (regs : registers s m) (modulusOK : Holds s m modulus p) (rootOK : Holds s m power b)
    (one : Holds s m unitWord 1) (limit : m roundLimit=((s+1:ℕ):ℤ))
    (square : MulAt r s 2 currR currR) (divide : DivAt r s) (multiply : MulAt r s 147 quotient currT) :
    let selected := ThresholdEEA.run p b (Nat.sqrt p+1)
    ∃ k out, k ≤ 320*(s+1)^3 ∧
      run (machine r) ⟨rowStart r,m⟩ k=some ⟨loopHead r+238,out⟩ ∧
      registers s out ∧ Holds s out currR selected.r ∧ Holds s out currT selected.t.natAbs := by
  obtain ⟨a,u,ca,pa,ra,la,sa,ia,mod0,p0,b0,z0,o0⟩ :=
    real_seed r s p b m regs modulusOK rootOK one
  have ini : RowInvariant s p (s+1) 0 u ⟨p,1,0⟩ ⟨b,0,1⟩ :=
    ⟨ra,mod0,p0,b0,z0,o0,la.trans limit,ia,sa⟩
  have count := ThresholdEEA.reconstruct_rounds p b hb
  have sq := square_kernel_of_mul r s square
  have active := step_kernel_of_arithmetic r s divide multiply
  let rows := (ThresholdEEA.pairs p b (Nat.sqrt p+1)).length
  have sz : rows+1≤s+1 := by dsimp [rows];omega
  have exec := reach_selected r p b hp hb (width ▸ sq) (width ▸ active) (s+1)
    ⟨p,1,0⟩ ⟨b,0,1⟩ 0 u (width ▸ ini) (fun _ h => h) (by simpa [rows,ThresholdEEA.pairs] using sz)
  obtain ⟨k,out,cost,run,ro,rw',tw⟩ := exec
  refine ⟨_,out,?_,run_join pa run,?_,?_,?_⟩
  · change k≤300*(2*p.size+2+1)^2*(rows+1)+4*(s+1-0) at cost
    rw [←width,Nat.sub_zero] at cost
    have product := Nat.mul_le_mul_left (300*(s+1)^2) sz
    nlinarith
  · exact width.symm ▸ ro
  · exact width.symm ▸ rw'
  · exact width.symm ▸ tw

end TwoSquaresMachine.Reconstruction

namespace TwoSquaresMachine.Reconstruction
open ANTLocal.IntRAM Assembly Timing Multiplication Division ModularProduct

private theorem div_at (r : Bool) (s : ℕ) : DivAt r s := by
  intro a b m regs A B positive
  have pos : 0<wordValue m (addressOf s currR) s := by rw [B.2];exact_mod_cast positive
  obtain ⟨k,u,cost,path,rs,_,_,qb,rb,qv,rv,fr,low⟩ :=
    divide_values_at r .reconstruction s m regs A.1 B.1 pos
  change wordValue u _ s=wordValue m (addressOf s prevR) s/wordValue m (addressOf s currR) s at qv
  change wordValue u _ s=wordValue m (addressOf s prevR) s%wordValue m (addressOf s currR) s at rv
  rw [A.2,B.2] at qv rv
  have first : divideOffset r .reconstruction+178=loopHead r+72 := by cases r <;> rfl
  have last : divideOffset r .reconstruction+237=loopHead r+131 := by cases r <;> rfl
  rw [first,last] at path
  exact ⟨k,u,cost,path,rs,⟨qb,by exact_mod_cast qv⟩,⟨rb,by exact_mod_cast rv⟩,
    fun v legal q d => fr v legal.1 legal.2 d q,low⟩

private theorem mul_at (r : Bool) (site : MultiplySite) (s off : ℕ)
    (first : multiplyOffset r site+122=loopHead r+off)
    (last : multiplyOffset r site+178=loopHead r+(off+56)) :
    MulAt r s off (leftBank site) (rightBank site) := by
  intro a b m regs A B fit
  obtain ⟨k,u,cost,path,rs,low,fr,bitsOut,value⟩ := multiply_at r site s m regs A.1 B.1
  rw [first,last] at path
  rw [A.2,B.2] at value
  have inBound : (a:ℤ)*(b:ℤ)<2^s := by exact_mod_cast fit
  rw [Int.emod_eq_of_lt (by positivity) inBound] at value
  exact ⟨k,u,cost,path,rs,⟨bitsOut,by exact_mod_cast value⟩,fun v hv hp ht ha =>
    fr v hv.1 hv.2 ha ht hp,low⟩

/-- The complete reconstruction code returns the row selected by the book's
threshold EEA. This is an actual run from its first copy to its encoder,
for both the deterministic code and the deterministic part of the random RAM. -/
theorem reconstruct_value_and_time (r : Bool) (p b : ℕ) (hp : 0<p) (hb : b≤p)
    (s : ℕ) (width : s=2*p.size+2) (m : Memory) (regs : registers s m)
    (modulusOK : Holds s m modulus p) (rootOK : Holds s m power b)
    (one : Holds s m unitWord 1) (limit : m roundLimit=((s+1:ℕ):ℤ)) :
    let selected := ThresholdEEA.run p b (Nat.sqrt p+1)
    ∃ k u, k≤320*(s+1)^3 ∧ run (machine r) ⟨rowStart r,m⟩ k=some ⟨loopHead r+238,u⟩ ∧
      registers s u ∧ Holds s u currR selected.r ∧ Holds s u currT selected.t.natAbs := by
  exact reconstruct_with_kernels r p b hp hb s width m regs modulusOK rootOK one limit
    (mul_at r .squareR s 2 (by cases r <;> rfl) (by cases r <;> rfl)) (div_at r s)
    (mul_at r .coefficient s 147 (by cases r <;> rfl) (by cases r <;> rfl))

end TwoSquaresMachine.Reconstruction

namespace TwoSquaresMachine.Reconstruction
open ANTLocal.IntRAM Assembly Timing Multiplication

/-- At the first instruction of reconstruction a certified root of minus one
suffices: the entire EEA and canonical output then run to HALT and the
returned pair has the prime as its sum of two squares. -/
theorem certified_root_output (r : Bool) (p : ℕ) (hp : p.Prime) (p4 : p%4=1)
    (root : ZMod p) (hroot : root^2 = -1) (s : ℕ) (w : s=2*p.size+2) (m : Memory)
    (regs : registers s m) (mp : Holds s m modulus p) (bp : Holds s m power root.val)
    (one : Holds s m unitWord 1) (lim : m roundLimit=((s+1:ℕ):ℤ)) :
    ∃ (k x y : ℕ) (f : State), k ≤ 400*(s+1)^3 ∧ (p:ℤ)=(x:ℤ)^2+(y:ℤ)^2 ∧
      run (machine r) ⟨rowStart r,m⟩ k=some f ∧ f.pc=(if r then 857 else 848) ∧
      (machine r).getD f.pc .halt=.halt ∧ outputMatches f.memory (if r then [(x:ℤ),y] else [1,(x:ℤ),y]) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  let row := ThresholdEEA.run p root.val (Nat.sqrt p+1)
  obtain ⟨k,u,cost,path,rs,R,T⟩ := reconstruct_value_and_time r p root.val hp.pos (ZMod.val_lt root).le
    s w m regs mp bp one lim
  have sq : row.r^2+row.t.natAbs^2=p := by
    obtain ⟨_,hr,ht⟩ := ThresholdEEA.reconstructIterations_spec p root.val (ZMod.val_lt root).le
    have h := (ThresholdEEA.reconstructIterations_twoSquares p hp p4 root hroot).2
    rw [hr,ht] at h
    exact h
  have pos : 0<s := by omega
  obtain ⟨rf,rb⟩ := canonical_bank _ _ _ _ pos R
  obtain ⟨tf,tb⟩ := canonical_bank _ _ _ _ pos T
  have room : 2*s+8 ≤ addressOf s outputBase := by change 2*s+8≤300+17*s;omega
  obtain ⟨d,clock,f,enc,pc,halt,out⟩ :=
    OutputEncoding.encode_success_verified r s row.r row.t.natAbs (addressOf s currR) (addressOf s currT)
      (addressOf s outputBase) u (rs.2 _ (by decide) (by decide)) (rs.2 _ (by decide) (by decide))
      rs.1 (rs.2 _ (by decide) (by decide)) (bank_large ..) (bank_large ..)
      (intervals (by decide : 32≤currR) (by decide : currR<outputBase))
      (intervals (by decide : 32≤currT) (by decide : currT<outputBase)) room rf tf rb tb
  have entry : (if r then 798 else 783) = loopHead r+238 := by cases r <;> rfl
  rw [entry] at enc
  have extra : 38*s+62 ≤ 80*(s+1)^3 := by
    calc 38*s+62 ≤ 80*(s+1) := by omega
         _ ≤ 80*(s+1)^3 := by gcongr <;> nlinarith [Nat.zero_le (s*s), Nat.zero_le (s*s*s)]
  exact ⟨_,row.r,row.t.natAbs,f,by omega,by exact_mod_cast sq.symm,run_join path enc,pc,halt,out⟩

set_option maxRecDepth 50000 in
/-- In the randomized executable, after the actual square test has supplied
an encoded root and reached reconstruction, the whole remaining execution
is a point mass at a correct completed output, including its physical clock. -/
theorem randomized_reconstruction_halts (p : ℕ) (hp : p.Prime) (p4 : p%4=1)
    (root : ZMod p) (hroot : root^2=-1) (time s : ℕ) (w : s=2*p.size+2) (m : Memory)
    (regs : registers s m) (mp : Holds s m modulus p) (bp : Holds s m power root.val)
    (one : Holds s m unitWord 1) (lim : m roundLimit=((s+1:ℕ):ℤ)) :
    ∃ (k x y : ℕ) (f : State), k≤400*(s+1)^3+1 ∧ (p:ℤ)=(x:ℤ)^2+(y:ℤ)^2 ∧
      outputMatches f.memory [(x:ℤ),y] ∧
      RandomIntRAM.runSegment randomizedProgram ⟨⟨528,m⟩,.running,time⟩ k =
        PMF.pure ⟨f,.done,time+k⟩ := by
  obtain ⟨k,x,y,f,cost,xy,rr,pc,_,out⟩ := certified_root_output true p hp p4 root hroot s w m
    regs mp bp one lim
  change f.pc=857 at pc
  have fetch : randomizedProgram.getD f.pc (.deterministic .halt)=.deterministic .halt := by rw [pc];rfl
  change run (RandomIntRAM.deterministicCode randomizedProgram) ⟨528,m⟩ k=some f at rr
  have seg := Timing.runSegment_of_projection randomizedProgram _ _ time k rr
  refine ⟨k+1,x,y,f,by omega,xy,out,?_⟩
  rw [RandomIntRAM.runSegment,seg,PMF.pure_bind]
  unfold RandomIntRAM.step
  simp only [ne_eq,not_true_eq_false,if_false,fetch,Nat.add_assoc]

end TwoSquaresMachine.Reconstruction

namespace TwoSquaresMachine.Reconstruction
open ANTLocal.IntRAM Assembly Timing Multiplication Division Acceptance

def testStart (r : Bool) := if r then 513 else 493
private abbrev isolatedTest (r : Bool) := mask (machine r) (testStart r) (testStart r+14)

set_option maxRecDepth 50000 in
private theorem actualTest (r : Bool) : TestAt (isolatedTest r) (testStart r) := by
  constructor
  · intro i
    change Fin 11 at i
    rw [show (isolatedTest r).getD _ .halt = _ from mask_fetch _ _ _ _]
    rw [if_pos (by have h := i.isLt;omega)]
    cases r <;> fin_cases i <;> rfl
  all_goals
    rw [show (isolatedTest r).getD _ .halt = _ from mask_fetch _ _ _ _]
    rw [if_pos (by omega)]
    cases r <;> rfl

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private theorem testProtects (r : Bool) (k : ℕ) (hk : k<11) (hd : k≠accepted) :
    (isolatedTest r).all (protects k)=true := by
  rw [List.all_eq_true]
  intro ins hin
  change ins ∈ List.ofFn _ at hin
  obtain ⟨v,hv⟩ := List.mem_ofFn.mp hin
  dsimp at hv
  split at hv
  · rename_i inside
    obtain ⟨lo,up⟩ := inside
    let j := v.val-testStart r
    have hj : j<14 := by dsimp [j];omega
    have ij : v.val=testStart r+j := by dsimp [j];omega
    have atj : (machine r)[v.val]=(machine r).getD (testStart r+j) .halt := by
      rw [←ij,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem v.isLt];rfl
    rw [←hv,atj]
    have all (i : Fin 14) : protects k ((machine r).getD (testStart r+i.val) .halt)=true := by
      have h6 : k≠6 := hd
      have n6 : (k != (6:ℕ))=true := by simp only [bne_iff_ne];omega
      have n13 : (k != (13:ℕ))=true := by simp only [bne_iff_ne];omega
      have n14 : (k != (14:ℕ))=true := by simp only [bne_iff_ne];omega
      have n15 : (k != (15:ℕ))=true := by simp only [bne_iff_ne];omega
      have n16 : (k != (16:ℕ))=true := by simp only [bne_iff_ne];omega
      have n19 : (k != (19:ℕ))=true := by simp only [bne_iff_ne];omega
      cases r <;> fin_cases i <;> first | rfl | exact n6 | exact n13 | exact n14 | exact n15 | exact n16 | exact n19
    exact all ⟨j,hj⟩
  · rw [←hv];rfl

/-- The last square comparator sets the actual acceptance flag precisely when
the witness satisfies the book's residue test. Its output preserves the
binary word banks, their metadata and every low control except the flag. -/
theorem final_square_decides (r : Bool) (p b s : ℕ) (m : Memory)
    (regs : registers s m) (square : Holds s m product (b^2%p))
    (minus : Holds s m pMinusOne (p-1)) :
    ∃ k u, k≤6+9*s ∧ run (machine r) ⟨testStart r,m⟩ k=some ⟨testStart r+14,u⟩ ∧
      u accepted=(if b^2%p=p-1 then 1 else 0) ∧ registers s u ∧
      (∀ h<11, h≠accepted → u h=m h) ∧ (∀ h,32≤h → u h=m h) := by
  obtain ⟨k,u,cap,path,flag,hi⟩ := run_test _ (testStart r) _ _ s m (actualTest r)
    (by have := bank_large s product;omega) (by have := bank_large s pMinusOne;omega)
    (regs.2 _ (by decide) (by decide)) (regs.2 _ (by decide) (by decide)) regs.1 square.1 minus.1
  rw [square.2,minus.2] at flag
  have low (h : ℕ) (hh : h<11) (ne : h≠accepted) : u h=m h := stable_run (testProtects r h hh ne) path
  exact ⟨k,u,cap,lift_run path,by simpa only [Int.natCast_inj] using flag,⟨(low _ (by decide) (by decide)).trans regs.1,
    fun b hb ht => (hi _ hb).trans (regs.2 _ hb ht)⟩,low,hi⟩

private theorem keepHighWord {b s a : ℕ} {m n : Memory} (hi : ∀ h,32≤h → n h=m h)
    (H : Holds s m b a) : Holds s n b a := taken (fun i _ => hi _ (by have := bank_large s b;omega)) H

end TwoSquaresMachine.Reconstruction

namespace TwoSquaresMachine.Reconstruction
open ANTLocal.IntRAM Assembly Timing Multiplication

set_option maxRecDepth 50000 in
/-- Starting at the final square test, a deterministic trial runs all the way
to its canonical answer. Rejected trials return [0]; accepted trials return
two square summands with their leading success flag. -/
theorem tested_attempt_halts (p b s : ℕ) (hp : p.Prime) (p4 : p%4=1) (small : b<p)
    (widthOK : s=2*p.size+2) (m : Memory) (regs : registers s m)
    (square : Holds s m product (b^2%p)) (minus : Holds s m pMinusOne (p-1))
    (mp : Holds s m modulus p) (bp : Holds s m power b) (one : Holds s m unitWord 1)
    (lim : m roundLimit=((s+1:ℕ):ℤ)) :
    ∃ k f, k≤420*(s+1)^3 ∧ run attemptProgram ⟨493,m⟩ k=some f ∧
      attemptProgram.getD f.pc .halt=.halt ∧
      (if b^2%p=p-1 then ∃ x y : ℕ, (p:ℤ)=(x:ℤ)^2+(y:ℤ)^2 ∧ outputMatches f.memory [1,(x:ℤ),y]
       else outputMatches f.memory [0]) := by
  obtain ⟨a,u,cost,path,flag,rr,low,hi⟩ := final_square_decides false p b s m regs square minus
  change run attemptProgram ⟨493,m⟩ a=some ⟨507,u⟩ at path
  by_cases h : b^2%p=p-1
  · have yes : u accepted=1 := by simpa [h] using flag
    have jump : run attemptProgram ⟨507,u⟩ 1=some ⟨513,u⟩ := by
      apply Acceptance.tick
      unfold step
      rw [show attemptProgram.getD 507 .halt=.branch .ne (reg accepted) (imm 0) 513 from rfl]
      simp [IntRAM.read,comparison,yes]
    have root : (b:ZMod p)^2=-1 := (TwoSquaresComputation.rootTest_iff p b hp.pos).mp h
    obtain ⟨d,x,y,f,cap,pair,steps,pc,halt,out⟩ := certified_root_output false p hp p4 (b:ZMod p) root s widthOK u rr
      (keepHighWord hi mp) (by rw [ZMod.val_natCast_of_lt small]; exact keepHighWord hi bp)
      (keepHighWord hi one) ((low _ (by decide) (by decide)).trans lim)
    have gap : 6+9*s+1 ≤ 20*(s+1)^3 := by
      calc 6+9*s+1 ≤ 20*(s+1) := by omega
           _ ≤ 20*(s+1)^3 := by gcongr <;> nlinarith [Nat.zero_le (s*s),Nat.zero_le (s*s*s)]
    exact ⟨_,f,by omega,run_join (run_join path jump) steps,halt,by simpa [h] using
      (show ∃ x y : ℕ, (p:ℤ)=(x:ℤ)^2+(y:ℤ)^2 ∧ outputMatches f.memory [1,(x:ℤ),y] from ⟨x,y,pair,out⟩)⟩
  · have no : u accepted=0 := by simpa [h] using flag
    obtain ⟨f,steps,halt,out⟩ := Output.reject_verified u no
    have bound : 6+9*s+5 ≤ 420*(s+1)^3 := by
      calc 6+9*s+5 ≤ 420*(s+1) := by omega
           _ ≤ 420*(s+1)^3 := by gcongr <;> nlinarith [Nat.zero_le (s*s),Nat.zero_le (s*s*s)]
    exact ⟨_,f,by omega,run_join path steps,halt,by simpa [h] using out⟩

set_option maxRecDepth 50000 in
/-- An actual accepted modular-power word reaches a correct two-square output
with probability one from the square test. A rejected word returns to the
first draw with all word banks and retry metadata preserved. -/
theorem tested_random_attempt (p b s time : ℕ) (hp : p.Prime) (p4 : p%4=1) (small : b<p)
    (widthOK : s=2*p.size+2) (m : Memory) (regs : registers s m)
    (square : Holds s m product (b^2%p)) (minus : Holds s m pMinusOne (p-1))
    (mp : Holds s m modulus p) (bp : Holds s m power b) (one : Holds s m unitWord 1)
    (lim : m roundLimit=((s+1:ℕ):ℤ)) :
    if b^2%p=p-1 then
      ∃ (k x y : ℕ) (f : State), k≤420*(s+1)^3 ∧ (p:ℤ)=(x:ℤ)^2+(y:ℤ)^2 ∧
        outputMatches f.memory [(x:ℤ),y] ∧
        RandomIntRAM.runSegment randomizedProgram ⟨⟨513,m⟩,.running,time⟩ k=PMF.pure ⟨f,.done,time+k⟩
    else ∃ k u, k≤8+9*s ∧ registers s u ∧ (∀ h<11,h≠accepted → u h=m h) ∧
        (∀ h,32≤h → u h=m h) ∧ u accepted=0 ∧
        RandomIntRAM.runSegment randomizedProgram ⟨⟨513,m⟩,.running,time⟩ k=PMF.pure ⟨⟨91,u⟩,.running,time+k⟩ := by
  obtain ⟨a,u,cost,path,flag,rr,low,hi⟩ := final_square_decides true p b s m regs square minus
  change run (RandomIntRAM.deterministicCode randomizedProgram) ⟨513,m⟩ a=some ⟨527,u⟩ at path
  have seg := Timing.runSegment_of_projection _ _ _ time a path
  have rt := Acceptance.retry_transition u (time+a)
  by_cases h : b^2%p=p-1
  · rw [if_pos h]
    have yes : u accepted=1 := by simpa [h] using flag
    simp only [yes,one_ne_zero,if_false] at rt
    have root : (b:ZMod p)^2=-1 := (TwoSquaresComputation.rootTest_iff p b hp.pos).mp h
    obtain ⟨d,x,y,f,cap,pair,out,steps⟩ := randomized_reconstruction_halts p hp p4 (b:ZMod p) root (time+a+2)
      s widthOK u rr (keepHighWord hi mp) (by rw [ZMod.val_natCast_of_lt small]; exact keepHighWord hi bp)
      (keepHighWord hi one) ((low _ (by decide) (by decide)).trans lim)
    have gap : 6+9*s+2+1 ≤ 20*(s+1)^3 := by
      calc 6+9*s+2+1 ≤ 20*(s+1) := by omega
           _ ≤ 20*(s+1)^3 := by gcongr <;> nlinarith [Nat.zero_le (s*s),Nat.zero_le (s*s*s)]
    refine ⟨a+(2+d),x,y,f,by omega,pair,out,?_⟩
    rw [Acceptance.split_segment,seg,PMF.pure_bind,Acceptance.split_segment,rt,PMF.pure_bind,steps]
    simp only [Nat.add_assoc]
  · rw [if_neg h]
    have no : u accepted=0 := by simpa [h] using flag
    simp only [no,if_true] at rt
    refine ⟨a+2,u,by omega,rr,low,hi,no,?_⟩
    rw [Acceptance.split_segment,seg,PMF.pure_bind,rt,Nat.add_assoc]

end TwoSquaresMachine.Reconstruction

namespace TwoSquaresMachine.Reconstruction
open ANTLocal.IntRAM Assembly Timing Multiplication

private theorem cube_power_clock (w s : ℕ) (h : w≤s) :
    22+79*s+55*s^2+(w-2)*(38+130*s+110*s^2) ≤ 400*(s+1)^3 := by
  have mult := Nat.mul_le_mul_right (38+130*s+110*s^2) (show w-2≤s by omega)
  nlinarith [Nat.zero_le (s*s),Nat.zero_le (s*s*s)]

private theorem prepared_trial (r : Bool) (p g : ℕ) (hp : p.Prime) (p4 : p%4=1) (glt : g<p)
    (m : Memory) :
    let s := 2*p.size+2
    let b := g^((p-1)/4)%p
    registers s m → m width=(p.size:ℤ) → m roundLimit=((s+1:ℕ):ℤ) →
    Holds s m modulus p → Holds s m generator g → Holds s m unitWord 1 → Holds s m pMinusOne (p-1) →
    ∃ a u, a≤400*(s+1)^3 ∧ run (machine r) ⟨PowerColumns.startOffset r+101,m⟩ a=some ⟨testStart r,u⟩ ∧
      registers s u ∧ Holds s u power b ∧ Holds s u product (b^2%p) ∧
      Holds s u modulus p ∧ Holds s u unitWord 1 ∧ Holds s u pMinusOne (p-1) ∧
      (∀ h<11,h≠exponentIndex → h≠accepted → u h=m h) ∧
      (∀ i<s, u (addressOf s generator+i)=m (addressOf s generator+i)) := by
  dsimp only
  intro regs wid lim mp gen one minus
  have usize : bitLength (p:ℤ)=p.size := max_eq_right (Nat.size_pos.mpr hp.pos)
  obtain ⟨u,⟨a,cap,path⟩,rr,fr,b,sq⟩ := PowerColumns.candidate_power r p g hp.one_lt p4 glt m
    (by rw [usize];exact regs) (by rw [usize];exact wid) (by rw [usize];exact mp)
    (by rw [usize];exact gen) (by rw [usize];exact one)
  rw [usize] at cap rr fr b sq
  have pc : PowerColumns.startOffset r+493=testStart r := by cases r <;> rfl
  rw [pc] at path
  have preserve {k x : ℕ} (h : PowerColumns.Fixed k) (hx : Holds _ m k x) : Holds _ u k x :=
    taken (fr.data k h) hx
  exact ⟨a,u,cap.trans (cube_power_clock _ _ (by omega)),path,rr,b,sq,
    preserve (Or.inl rfl) mp,preserve (Or.inr (Or.inr (Or.inr rfl))) one,
    preserve (Or.inr (Or.inr (Or.inl rfl))) minus,fr.low,fr.data _ (Or.inr (Or.inl rfl))⟩

/-- The complete physical trial, beginning at the first modular-power
instruction, branches on the original modular-exponent test and returns the
complete encoded answer, all within a cubic instruction bound. -/
theorem physical_attempt (p g : ℕ) (hp : p.Prime) (p4 : p%4=1) (glt : g<p)
    (m : Memory) :
    let s := 2*p.size+2
    registers s m → m width=(p.size:ℤ) → m roundLimit=((s+1:ℕ):ℤ) →
    Holds s m modulus p → Holds s m generator g → Holds s m unitWord 1 → Holds s m pMinusOne (p-1) →
    ∃ k f, k≤820*(s+1)^3 ∧ run attemptProgram ⟨101,m⟩ k=some f ∧
      attemptProgram.getD f.pc .halt=.halt ∧
      (if (g^((p-1)/4)%p)^2%p=p-1 then ∃ x y : ℕ, (p:ℤ)=(x:ℤ)^2+(y:ℤ)^2 ∧ outputMatches f.memory [1,(x:ℤ),y]
       else outputMatches f.memory [0]) := by
  let s := 2*p.size+2
  dsimp only
  intro regs wid lim mp gen one minus
  obtain ⟨a,u,cap,path,rr,b,sq,m2,o2,z2,fr,_⟩ := prepared_trial false p g hp p4 glt m regs wid lim mp gen one minus
  obtain ⟨d,f,cost,doRun,halt,answer⟩ := tested_attempt_halts p _ s hp p4 (Nat.mod_lt _ hp.pos) rfl u
    rr sq z2 m2 b o2 ((fr _ (by decide) (by decide) (by decide)).trans lim)
  exact ⟨_,f,by dsimp [s] at *;omega,run_join path doRun,halt,answer⟩

/-- A valid sampled word executes the true modular-power, test, and Euclidean
code. A rejected word returns to the draw with all persistent inputs intact. -/
theorem physical_random_trial (p g time : ℕ) (hp : p.Prime) (p4 : p%4=1) (glt : g<p)
    (m : Memory) :
    let s := 2*p.size+2
    registers s m → m width=(p.size:ℤ) → m roundLimit=((s+1:ℕ):ℤ) →
    Holds s m modulus p → Holds s m generator g → Holds s m unitWord 1 → Holds s m pMinusOne (p-1) →
    if (g^((p-1)/4)%p)^2%p=p-1 then
      ∃ (k x y : ℕ) (f : State), k≤820*(s+1)^3 ∧ (p:ℤ)=(x:ℤ)^2+(y:ℤ)^2 ∧
        outputMatches f.memory [(x:ℤ),y] ∧
        RandomIntRAM.runSegment randomizedProgram ⟨⟨121,m⟩,.running,time⟩ k=PMF.pure ⟨f,.done,time+k⟩
    else ∃ k u, k≤820*(s+1)^3 ∧ registers s u ∧ Holds s u modulus p ∧ Holds s u unitWord 1 ∧
      Holds s u pMinusOne (p-1) ∧ u width=m width ∧ u roundLimit=m roundLimit ∧ u accepted=0 ∧
      (∀ i<s,u (addressOf s generator+i)=m (addressOf s generator+i)) ∧
      RandomIntRAM.runSegment randomizedProgram ⟨⟨121,m⟩,.running,time⟩ k=PMF.pure ⟨⟨91,u⟩,.running,time+k⟩ := by
  let s := 2*p.size+2
  let b := g^((p-1)/4)%p
  dsimp only
  intro regs wid lim mp gen one minus
  obtain ⟨a,u,cap,path,rr,root,sq,m2,o2,z2,fr,gen2⟩ := prepared_trial true p g hp p4 glt m regs wid lim mp gen one minus
  change run (RandomIntRAM.deterministicCode randomizedProgram) ⟨121,m⟩ a=some ⟨513,u⟩ at path
  have seg := Timing.runSegment_of_projection _ _ _ time a path
  have endpoint := tested_random_attempt p b s (time+a) hp p4 (Nat.mod_lt _ hp.pos) rfl u rr sq z2 m2 root o2
    ((fr _ (by decide) (by decide) (by decide)).trans lim)
  by_cases h : b^2%p=p-1
  · rw [if_pos h] at endpoint ⊢
    obtain ⟨d,x,y,f,cost,pair,out,tailRun⟩ := endpoint
    refine ⟨a+d,x,y,f,by dsimp [s] at *;omega,pair,out,?_⟩
    rw [Acceptance.split_segment,seg,PMF.pure_bind,tailRun,Nat.add_assoc]
  · rw [if_neg h] at endpoint ⊢
    obtain ⟨d,z,cost,rz,lz,fz,no,tailRun⟩ := endpoint
    have gap : 8+9*s ≤ 420*(s+1)^3 := by
      calc 8+9*s ≤ 420*(s+1) := by omega
           _ ≤ 420*(s+1)^3 := by gcongr <;> nlinarith [Nat.zero_le (s*s),Nat.zero_le (s*s*s)]
    refine ⟨a+d,z,by dsimp [s] at *;omega,rz,keepHighWord fz m2,keepHighWord fz o2,keepHighWord fz z2,
      (lz _ (by decide) (by decide)).trans (fr _ (by decide) (by decide) (by decide)),
      (lz _ (by decide) (by decide)).trans (fr _ (by decide) (by decide) (by decide)),no,?_,?_⟩
    · intro i hi
      exact (fz (addressOf s generator+i) (by have := bank_large s generator;omega)).trans (gen2 i hi)
    · rw [Acceptance.split_segment,seg,PMF.pure_bind,tailRun,Nat.add_assoc]

end TwoSquaresMachine.Reconstruction

namespace TwoSquaresMachine.Reconstruction
open ANTLocal.IntRAM Assembly Timing Multiplication BankLayout

/-- The finite deterministic program runs from the serialized textbook input
to its actual halt. Its acceptance bit agrees with the unit-group test, its
serialized success result gives the square summands, and its full instruction
count (including the halt) is cubic in the input prime's binary length. -/
theorem canonical_unit_trial (p : ℕ) (hp : p.Prime) (cong : p%4=1) (g : (ZMod p)ˣ) :
    ∃ (k : ℕ) (f : State), k+1≤105000*(bitLength (p:ℤ))^3 ∧
      run attemptProgram ⟨0,inputMemory [(p:ℤ),((g:ZMod p).val:ℤ)]⟩ k=some f ∧
      attemptProgram.getD f.pc .halt=.halt ∧
      (if (g^((p-1)/4))^2=-1 then
        ∃ x y : ℕ, (p:ℤ)=(x:ℤ)^2+(y:ℤ)^2 ∧ outputMatches f.memory [1,(x:ℤ),y]
       else outputMatches f.memory [0]) := by
  letI : Fact p.Prime := ⟨hp⟩
  let G := (g:ZMod p).val
  let w := p.size
  let s := 2*w+2
  have gp : 0<G := ZMod.val_pos.mpr g.ne_zero
  have gl : G<p := ZMod.val_lt _
  have pw : 1≤w := Nat.size_pos.mpr hp.pos
  have wt : bitLength (p:ℤ)=w := max_eq_right pw
  have hw : (binaryDigits p).length=w := by
    simp [binaryDigits,hp.ne_zero,Nat.digits_two_eq_bits,Nat.size_eq_bits_len,w]
  have gw : (binaryDigits G).length≤w := (serialized_width_mono gl.le).trans_eq hw
  have len : (serialize [(p:ℤ),(G:ℤ)]).length=5+w+(binaryDigits G).length := by
    simp [serialize,serializeInteger,hw];omega
  obtain ⟨a,m,cost,path,rr,wid,lim,mp,gen,one,minus⟩ := SetupWords.attempt_setup_values p G hp.pos gl.le
  rw [hw] at cost rr wid lim mp gen one minus
  rw [len] at cost
  obtain ⟨d,f,cap,steps,halt,ans⟩ := physical_attempt p G hp cong gl m rr wid lim mp gen one
    ⟨minus.1,by rw [minus.2];exact_mod_cast (Nat.cast_pred hp.pos : ((p-1:ℕ):ℤ)=(p:ℤ)-1).symm⟩
  have reserve : a+1≤1000*w^3 := by
    have t : w≤w^3 := by simpa using (Nat.pow_le_pow_right (show 0<w by omega) (show 1≤3 by decide))
    omega
  have cube : (2*w+2+1)^3 ≤ (5*w)^3 :=
    Nat.pow_le_pow_left (show 2*w+2+1≤5*w by omega) 3
  have budget : a+d+1≤105000*w^3 := by
    rw [Nat.mul_pow] at cube
    norm_num at cube
    change d≤820*(2*w+2+1)^3 at cap
    omega
  have cond : ((G^((p-1)/4)%p)^2%p=p-1) ↔ (g^((p-1)/4))^2=-1 := by
    have h := TwoSquaresComputation.unit_good p g
    change (0<G ∧ G<p ∧ (G^((p-1)/4)%p)^2%p=p-1) ↔ (g^((p-1)/4))^2=-1 at h
    simpa only [and_iff_right gp,and_iff_right gl] using h
  rw [wt]
  refine ⟨a+d,f,budget,run_join path steps,halt,?_⟩
  simpa only [cond] using ans

end TwoSquaresMachine.Reconstruction

end ANT.Ch4

namespace ANT.Ch4
namespace TwoSquaresMachine.CellBound

open ANTLocal.IntRAM

theorem input_cells (xs : List ℤ) (i : ℕ) :
    ((inputMemory xs) i).natAbs ≤ (serialize xs).length := by
  have each (z v : ℤ) (h : v ∈ serializeInteger z) :
      v.natAbs ≤ max 1 (binaryDigits z.natAbs).length := by
    simp only [serializeInteger, List.mem_cons] at h
    rcases h with rfl | rfl | digit
    · split <;> simp
    · simp
    · obtain ⟨a, am, rfl⟩ := List.mem_map.mp digit
      by_cases zz : z.natAbs = 0
      · simp [binaryDigits, zz] at am
        simp [am]
      · have a2 := Nat.digits_lt_base (by decide : 1 < 2)
          (show a ∈ Nat.digits 2 z.natAbs by
            simpa [binaryDigits, zz] using am)
        change a ≤ max 1 (binaryDigits z.natAbs).length
        omega
  have bounds (ys : List ℤ) :
      ys.length ≤ (ys.flatMap serializeInteger).length ∧
      ∀ v ∈ ys.flatMap serializeInteger,
        v.natAbs ≤ (ys.flatMap serializeInteger).length := by
    induction ys with
    | nil => simp
    | cons z zs ih =>
        have len :
            ((z :: zs).flatMap serializeInteger).length =
              2 + (binaryDigits z.natAbs).length +
                (zs.flatMap serializeInteger).length := by
          simp [serializeInteger]
          <;> omega
        constructor
        · simp only [List.length_cons]
          have := ih.1
          omega
        · intro v hv
          simp only [List.flatMap_cons, List.mem_append] at hv
          rcases hv with hv | hv
          · have := each z v hv
            omega
          · have := ih.2 v hv
            omega
  by_cases inRange : i < (serialize xs).length
  · have gj := List.getElem_mem (l := serialize xs) inRange
    change ((serialize xs).getD i 0).natAbs ≤ (serialize xs).length
    rw [← List.getElem_eq_getD (h := inRange)]
    generalize (serialize xs)[i] = v at gj ⊢
    change v ∈ (xs.length : ℤ) :: xs.flatMap serializeInteger at gj
    rcases List.mem_cons.mp gj with rfl | hv
    · simpa [serialize] using Nat.le_succ_of_le (bounds xs).1
    · have h := (bounds xs).2 v hv
      simpa only [serialize, List.length_cons] using Nat.le_succ_of_le h
  · simp [inputMemory, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (Nat.le_of_not_gt inRange)]

end TwoSquaresMachine.CellBound
end ANT.Ch4
open scoped ENNReal NNReal
namespace ANT.Ch4
namespace TwoSquaresMachine.Acceptance

open MeasureTheory ANTLocal.IntRAM ANTLocal.RandomIntRAM
open Assembly Draw
open scoped NNReal ENNReal

theorem draw_good_probability_bounds
    (m : Memory) (base p time : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1)
    (hb : 48 < base) (hm : m generator = (base : ℤ))
    (hw : m width = (bitLength (p : ℤ) : ℤ)) :
    let w := bitLength (p : ℤ)
    let μ := ((runSegment randomizedProgram ⟨⟨91, m⟩, .running, time⟩
      (2 + 5 * w)).map
        (fun s => decodedWord w (fun i => s.core.memory (base + i.val)))).toMeasure
    (1 : ℝ≥0∞) / 4 ≤ μ {a | TwoSquaresComputation.good p a} ∧
      μ ({a | TwoSquaresComputation.good p a}ᶜ) ≤ (3 : ℝ≥0∞) / 4 := by
  classical
  let w := bitLength (p : ℤ)
  let n := (p - 1) / 2
  let μ := ((runSegment randomizedProgram ⟨⟨91, m⟩, .running, time⟩
    (2 + 5 * w)).map
      (fun s => decodedWord w (fun i => s.core.memory (base + i.val)))).toMeasure
  change (1 : ℝ≥0∞) / 4 ≤ μ {a | TwoSquaresComputation.good p a} ∧
    μ ({a | TwoSquaresComputation.good p a}ᶜ) ≤ (3 : ℝ≥0∞) / 4
  have hmass :
      μ {a | TwoSquaresComputation.good p a} =
        (n : ℝ≥0∞) / ((2 ^ w : ℕ) : ℝ≥0∞) :=
    Draw.qualifying_word_mass m base p time hp4 hb hm hw
  have hcap : (2 ^ w : ℕ) ≤ 4 * n :=
    TwoSquaresComputation.capacity_le_four_hits p (Fact.out : p.Prime) hp4
  have hn0 : n ≠ 0 := by
    have hpos : 0 < (2 : ℕ) ^ w := pow_pos (by decide) _
    omega
  have hn : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn0
  have hgood : (1 : ℝ≥0∞) / 4 ≤ μ {a | TwoSquaresComputation.good p a} := by
    rw [hmass]
    calc
      (1 : ℝ≥0∞) / 4 =
          (n : ℝ≥0∞) / (4 * (n : ℝ≥0∞)) := by
        have h : (1 : ℝ≥0) / 4 = (n : ℝ≥0) / (4 * (n : ℝ≥0)) := by
          field_simp [hn] <;> ring
        simpa [ENNReal.coe_div, hn, hn0] using
          congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) h
      _ ≤ (n : ℝ≥0∞) / ((2 ^ w : ℕ) : ℝ≥0∞) :=
        ENNReal.div_le_div le_rfl (by exact_mod_cast hcap)
  refine ⟨hgood, ?_⟩
  rw [measure_compl (Set.to_countable _).measurableSet (measure_ne_top _ _),
    measure_univ]
  calc
    (1 : ℝ≥0∞) - μ {a | TwoSquaresComputation.good p a} ≤
        1 - (1 : ℝ≥0∞) / 4 := tsub_le_tsub_left hgood _
    _ = (3 : ℝ≥0∞) / 4 := by
      apply (ENNReal.toReal_eq_toReal_iff' _ _).mp <;> (first | (solve | norm_num [ENNReal.toReal_sub_of_le]) | finiteness)

end TwoSquaresMachine.Acceptance
end ANT.Ch4
namespace ANT.Ch4
open ANTLocal
namespace TwoSquaresMachine.Draw
open ANTLocal.IntRAM Assembly Multiplication
open ANTLocal.RandomIntRAM (runSegment noOracles)

/-- The whole machine memory after drawing the binary expansion of q into the
actual generator buffer. -/
def sampledCells (m : Memory) (base : ℕ) :
    (n : ℕ) → (Fin n → Fin 2) → Memory
  | 0, _ => Function.update m lane 0
  | n+1, b => insertBit (sampledCells m base n (Fin.init b)) base n (b (Fin.last n))

private theorem filled_eq (m : Memory) (base n : ℕ) (b : Fin n → Fin 2) :
    sampledCells m base n b = filled m base n b := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sampledCells,filled,ih]

noncomputable def sampleMemory (m : Memory) (base w : ℕ) (q : Fin (2^w)) : Memory :=
  sampledCells m base w (finFunctionFinEquiv.symm q)

private theorem raw_draw (m : Memory) (base w time : ℕ) (hb : 48<base)
    (hm : m generator=(base:ℤ)) (hw : m width=(w:ℤ)) :
    runSegment randomizedProgram ⟨⟨91,m⟩,.running,time⟩ (2+5*w) =
      (PMF.uniformOfFintype (Fin w → Fin 2)).map
        (fun b => rs 97 (filled m base w b) (time+(2+5*w))) := by
  let start := rs 91 m time
  have loop (n : ℕ) (hn : n ≤ w) :
      runSegment randomizedProgram start (1+5*n) =
        (PMF.uniformOfFintype (Fin n → Fin 2)).map
          (fun b => rs 92 (filled m base n b) (time+(1+5*n))) := by
    induction n with
    | zero =>
      have first : RandomIntRAM.step randomizedProgram noOracles start =
          PMF.pure (rs 92 (Function.update m lane 0) (time+1)) := by
        apply deterministicStep
        simp only [IntRAM.step,f91]
        simp [IntRAM.read,address,arithmetic]
      change _ = (PMF.uniformOfFintype (Fin 0 → Fin 2)).map
        (Function.const _ (rs 92 (Function.update m lane 0) (time+1)))
      rw [PMF.map_const]
      simpa [runSegment] using first
    | succ n ih =>
      rw [show 1+5*(n+1) = (1+5*n)+5 by omega, segment_add, ih (by omega), PMF.bind_map]
      calc
        _ = (PMF.uniformOfFintype (Fin n → Fin 2)).bind (fun u =>
              (PMF.uniformOfFintype (Fin 2)).map (fun b =>
                rs 92 (filled m base (n+1) (Fin.snoc u b)) (time+(1+5*(n+1))))) := by
          congr 1
          funext u
          have st := filled_layout m base hb n u
          have step := cycle base w n (time+(1+5*n)) (filled m base n u) hb (st.2.1.trans hm)
            (st.1.trans hw) st.2.2.1 (by omega)
          simpa [filled, Fin.init_snoc,Fin.snoc_last,show time+(1+5*n)+5 = time+(1+5*(n+1)) by omega] using step
        _ = _ := by
          simpa only [show 1+5*n+5 = 1+5*(n+1) by omega] using
            snoc_uniform n (fun b => rs 92 (filled m base (n+1) b) (time+(1+5*(n+1))))
  have finish (b : Fin w → Fin 2) :
      RandomIntRAM.step randomizedProgram noOracles (rs 92 (filled m base w b) (time+(1+5*w))) =
        PMF.pure (rs 97 (filled m base w b) (time+(2+5*w))) := by
    rw [show time+(2+5*w) = (time+(1+5*w))+1 by omega]
    apply deterministicStep
    have inv := filled_layout m base hb w b
    simp only [IntRAM.step,f92]
    simp [IntRAM.read,comparison,inv.2.2.1,inv.1,hw]
  rw [show 2+5*w = (1+5*w)+1 by omega,runSegment,loop w le_rfl,PMF.bind_map]
  simp only [Function.comp_def,finish,show 1+5*w+1=2+5*w by omega]
  rfl

/-- The distribution of *entire* machine states after drawing a word. This
retains the data needed to validate both retry and success, in addition to
the uniform law for the sampled integer. -/
theorem uniform_draw_state (m : Memory) (base w time : ℕ) (hb : 48<base)
    (hm : m generator=(base:ℤ)) (hw : m width=(w:ℤ)) :
    runSegment randomizedProgram ⟨⟨91,m⟩,.running,time⟩ (2+5*w) =
      (PMF.uniformOfFintype (Fin (2^w))).map
        (fun q => ⟨⟨97,sampleMemory m base w q⟩,.running,time+(2+5*w)⟩) := by
  rw [raw_draw m base w time hb hm hw]
  rw [← RandomIntRAM.uniform_transport (finFunctionFinEquiv (n:=w) (m:=2)),PMF.map_comp]
  simp [sampleMemory,filled_eq,Function.comp_def]

private theorem filled_frame (m : Memory) (base n : ℕ) (bits : Fin n → Fin 2)
    (k : ℕ) (laneFree : k≠lane) (ptrFree : k≠ptr) (outside : k<base ∨ base+n≤k) :
    filled m base n bits k=m k := by
  induction n with
  | zero => exact Function.update_of_ne laneFree ..
  | succ n ih =>
    simp only [filled,insertBit,Function.update_of_ne laneFree,
      Function.update_of_ne (show k≠base+n by omega),Function.update_of_ne ptrFree]
    exact ih (Fin.init bits) (by omega)

private theorem read_padded {m : Memory} {base s w : ℕ} (hw : w≤s)
    (hi : ∀ i, w ≤ i → i < s → m (base+i)=0) : Timing.wordValue m base s=Timing.wordValue m base w := by
  induction s with
  | zero => rw [Nat.eq_zero_of_le_zero hw]
  | succ s ih =>
    by_cases h : w≤s
    · rw [Timing.wordValue,hi s h (by omega),mul_zero,add_zero,ih h (fun i lo upper => hi i lo (by omega))]
    · obtain rfl : w=s+1 := by omega
      rfl

private theorem value_of_columns (m : Memory) (base w : ℕ) :
    Timing.wordValue m base w=∑ i : Fin w, m (base+i.val)*2^i.val := by
  induction w with
  | zero => simp [Timing.wordValue]
  | succ w ih => rw [Timing.wordValue,ih,Fin.sum_univ_castSucc];simp [mul_comm]

end TwoSquaresMachine.Draw

namespace TwoSquaresMachine.Reconstruction
open ANTLocal.IntRAM Assembly Multiplication

/-- Persistent machine data at the first instruction of each sampling round.
Padded generator bits must remain zero above the actual draw width, including
after any preceding rejected word. -/
structure RetryReady (p : ℕ) (m : Memory) : Prop where
  regs : registers (2*p.size+2) m
  widthOK : m width=(p.size:ℤ)
  limit : m roundLimit=((2*p.size+2+1:ℕ):ℤ)
  pWord : Holds (2*p.size+2) m modulus p
  one : Holds (2*p.size+2) m unitWord 1
  minus : Holds (2*p.size+2) m pMinusOne (p-1)
  padding : ∀ i, p.size ≤ i → i < 2*p.size+2 → m (addressOf (2*p.size+2) generator+i)=0
  flag : m accepted=0

/-- Each possible value in the fair draw has a definite full state. It
represents the sampled number without truncation and preserves the fixed
words, control registers and high zero padding needed by later retries. -/
theorem sample_data (p : ℕ) (m : Memory) (ready : RetryReady p m) (q : Fin (2^p.size)) :
    let s := 2*p.size+2
    let base := addressOf s generator
    let n := Draw.sampleMemory m base p.size q
    RetryReady p n ∧ Holds s n generator q.val := by
  let w := p.size
  let s := 2*w+2
  let base := addressOf s generator
  let digits : Fin w → Fin 2 := finFunctionFinEquiv.symm q
  let n := Draw.sampleMemory m base w q
  have represent : n=Draw.filled m base w digits := Draw.filled_eq m base w digits
  have big : 64 ≤ base := bank_large s generator
  have lower (i : ℕ) (l : i<11) : n i=m i :=
    represent.symm ▸ Draw.filled_frame m base w digits i (by change i ≠ 13;omega) (by change i ≠ 19;omega) (Or.inl (by omega))
  have desc (i : ℕ) (lo : 32 ≤ i) (up : i ≤ 48) : n i=m i :=
    represent.symm ▸ Draw.filled_frame m base w digits i (by change i ≠ 13;omega) (by change i ≠ 19;omega) (Or.inl (by omega))
  have fixed {b x : ℕ} (lb : legal b) (diff : b ≠ generator) (H : Holds s m b x) : Holds s n b x := by
    apply taken (b:=b) (d:=b) _ H
    intro i hi
    have l : 64 ≤ addressOf s b+i := by have := bank_large s b;omega
    simp only [limb,represent]
    apply Draw.filled_frame m base w digits _ (by change _ ≠ 13;omega) (by change _ ≠ 19;omega)
    rcases lt_or_gt_of_ne diff with h|h
    · left
      have ab := intervals (w:=s) lb.1 h
      change addressOf s b+i<addressOf s generator
      omega
    · right
      have ba := intervals (w:=s) (by decide : 32 ≤ generator) h
      change addressOf s generator+w ≤ addressOf s b+i
      dsimp [s] at ba ⊢
      omega
  have padding (i : ℕ) (lo : w ≤ i) (up : i<s) : n (base+i)=0 := by
    rw [represent]
    rw [Draw.filled_frame m base w digits _ (by change _ ≠ 13;omega) (by change _ ≠ 19;omega) (Or.inr (by omega))]
    exact ready.padding i lo up
  have drawn (i : Fin w) : n (base+i.val)=((digits i).val:ℤ) :=
    represent.symm ▸ (Draw.filled_layout m base (by omega) w digits).2.2.2 i
  have reg : registers s n :=
    ⟨(lower _ (by decide)).trans ready.regs.1,fun b lb ub => (desc _ lb ub).trans (ready.regs.2 _ lb ub)⟩
  refine ⟨⟨reg,(lower _ (by decide)).trans ready.widthOK,(lower _ (by decide)).trans ready.limit,
    fixed (by decide) (by decide) ready.pWord,fixed (by decide) (by decide) ready.one,
    fixed (by decide) (by decide) ready.minus,padding,(lower _ (by decide)).trans ready.flag⟩,?_,?_⟩
  · intro i hi
    by_cases short : i<w
    · have eq := drawn ⟨i,short⟩
      have v := (digits ⟨i,short⟩).isLt
      change n (base+i)=0 ∨ n (base+i)=1
      change n (base+i)=((digits ⟨i,short⟩).val:ℤ) at eq
      rw [eq]
      omega
    · exact Or.inl (padding i (by omega) hi)
  · change Timing.wordValue n base s=(q.val:ℤ)
    rw [Draw.read_padded (w:=w) (by dsimp [s];omega) padding,Draw.value_of_columns]
    have d (i : Fin w) := drawn i
    simp only [d]
    have numerical : (∑ i : Fin w, (digits i).val * 2^i.val)=q.val := by
      change (finFunctionFinEquiv digits).val=q.val
      simp [digits]
    exact_mod_cast numerical

set_option maxRecDepth 50000 in
/-- From the canonical input, the actual initialization enters the first
fair-bit draw with the same persistent invariant used on later retries. -/
theorem enters_first_trial (p : ℕ) (hp : 0<p) :
    ∃ k m, k ≤ 1000*(p.size+1) ∧ RetryReady p m ∧
      RandomIntRAM.runSegment randomizedProgram (RandomIntRAM.initial [(p:ℤ)]) k =
        PMF.pure ⟨⟨91,m⟩,.running,k⟩ := by
  let s := 2*p.size+2
  have hw : (binaryDigits p).length=p.size := by
    simp [binaryDigits,Nat.ne_of_gt hp,Nat.digits_two_eq_bits,Nat.size_eq_bits_len]
  obtain ⟨t,u,cost,path,regs,wid,lim,mp,zeros,one,minus⟩ := SetupWords.randomized_setup_values p hp
  rw [hw] at cost regs wid lim mp zeros one minus
  have len : (serialize [(p:ℤ)]).length=3+p.size := by simp [serialize,serializeInteger,hw];omega
  rw [len] at cost
  let z := Function.update u accepted 0
  let P := RandomIntRAM.deterministicCode randomizedProgram
  have a : step P ⟨89,u⟩=some ⟨90,z⟩ := by
    unfold step
    rw [show P.getD 89 .halt = .arithmetic .add (imm 0) (imm 0) (.direct accepted) from rfl]
    simp [IntRAM.read,arithmetic,address,z]
  have b : step P ⟨90,z⟩=some ⟨91,z⟩ := by
    unfold step
    rw [show P.getD 90 .halt = .branch .ne (reg accepted) (imm 0) 528 from rfl]
    simp [IntRAM.read,comparison,z]
  have exec := run_join (Acceptance.tick a) (Acceptance.tick b)
  have ext := Timing.runSegment_of_projection _ _ _ t 2 exec
  have make := fun (k : ℕ) (h : 32 ≤ k) =>
    (Function.update_of_ne (show k ≠ accepted by change k ≠ 6;omega) (0:ℤ) u)
  have ready : RetryReady p z := by
    refine ⟨low_reg 0 (by decide) (by decide) regs,(Function.update_of_ne (by decide) ..).trans wid,
      (Function.update_of_ne (by decide) ..).trans lim,keepHighWord make mp,keepHighWord make one,
      keepHighWord make ⟨minus.1,by rw [minus.2];exact_mod_cast (Nat.cast_pred hp : ((p-1:ℕ):ℤ)=(p:ℤ)-1).symm⟩,?_,by simp [z]⟩
    intro i _ hi
    exact (make _ (by have := bank_large (2*p.size+2) generator;omega)).trans (zeros _ hi)
  refine ⟨t+2,z,by omega,ready,?_⟩
  change RandomIntRAM.runSegment randomizedProgram _ t=PMF.pure ⟨⟨89,u⟩,.running,t⟩ at path
  rw [Acceptance.split_segment,path,PMF.pure_bind]
  exact ext

end TwoSquaresMachine.Reconstruction

namespace TwoSquaresMachine.Reconstruction
open ANTLocal.IntRAM Assembly Timing Multiplication
attribute [local instance] Classical.propDecidable

def readyState (p : ℕ) (v : RandomIntRAM.State) : Prop :=
  v.status=.running ∧ v.core.pc=91 ∧ RetryReady p v.core.memory

def drawClock (p : ℕ) := 2+5*p.size
def window (p : ℕ) := 900*(2*p.size+3)^3
noncomputable def sampledState (p time : ℕ) (m : Memory) (q : Fin (2^p.size)) : RandomIntRAM.State :=
  ⟨⟨97,Draw.sampleMemory m (addressOf (2*p.size+2) generator) p.size q⟩,.running,time+drawClock p⟩

private theorem ready_of_frame {p : ℕ} {m u : Memory} (old : RetryReady p m)
    (low : ∀ i<11,u i=m i) (hi : ∀ i, 32 ≤ i → u i=m i) : RetryReady p u := by
  refine ⟨⟨(low _ (by decide)).trans old.regs.1,fun b hb ht => (hi _ hb).trans (old.regs.2 _ hb ht)⟩,
    (low _ (by decide)).trans old.widthOK,(low _ (by decide)).trans old.limit,
    keepHighWord hi old.pWord,keepHighWord hi old.one,keepHighWord hi old.minus,
    fun i hl ht => (hi _ (by have := bank_large (2*p.size+2) generator;omega)).trans (old.padding i hl ht),
    (low _ (by decide)).trans old.flag⟩

/-- For every complete fair draw, the ensuing path of the actual RAM has
only one outcome. The draw and all subsequent instructions fit one cubic
budget. Good words finish with the textbook answer and all other words
restore the full invariant for the next independent draw. -/
theorem sampled_round (p time : ℕ) (hp : p.Prime) (p4 : p%4=1) (m : Memory) (ready : RetryReady p m)
    (q : Fin (2^p.size)) :
    ∃ k u, drawClock p+k ≤ window p ∧
      RandomIntRAM.runSegment randomizedProgram (sampledState p time m q) k=PMF.pure u ∧
      u.time=time+drawClock p+k ∧
      (if TwoSquaresComputation.good p q.val then
        u.status=.done ∧ ∃ x y : ℕ, (p:ℤ)=(x:ℤ)^2+(y:ℤ)^2 ∧ outputMatches u.core.memory [(x:ℤ),y]
       else readyState p u) := by
  let s := 2*p.size+2
  let T := time+drawClock p
  let M := Draw.sampleMemory m (addressOf s generator) p.size q
  obtain ⟨start,drawn⟩ := sample_data p m ready q
  obtain ⟨a,v,ac,ar,lo,hi⟩ := PowerColumns.range_dispatch p q.val s T M start.regs start.pWord drawn start.one start.flag
  have fresh := ready_of_frame start lo hi
  have g : Holds s v generator q.val := keepHighWord hi drawn
  have dFit : drawClock p+(10+18*s) ≤ 80*(s+1)^3 := by
    calc drawClock p+(10+18*s) ≤ 80*(s+1) := by dsimp [s,drawClock];omega
         _ ≤ 80*(s+1)^3 := by gcongr <;> nlinarith [Nat.zero_le (s*s),Nat.zero_le (s*s*s)]
  have bud {z : ℕ} (h : z ≤ 820*(s+1)^3) : drawClock p+(a+z) ≤ window p := by
    change drawClock p+(a+z) ≤ 900*(s+1)^3
    omega
  by_cases valid : 0<q.val ∧ q.val<p
  · rw [if_pos valid] at ar
    have tailResult := physical_random_trial p q.val (T+a) hp p4 valid.2 v
      fresh.regs fresh.widthOK fresh.limit fresh.pWord g fresh.one fresh.minus
    have test : TwoSquaresComputation.good p q.val ↔ (q.val^((p-1)/4)%p)^2%p=p-1 :=
      and_iff_right valid.1 |>.trans (and_iff_right valid.2)
    by_cases yes : TwoSquaresComputation.good p q.val
    · rw [if_pos (test.mp yes)] at tailResult
      obtain ⟨b,x,y,f,bcap,squares,out,seg⟩ := tailResult
      refine ⟨a+b,⟨f,.done,T+a+b⟩,bud bcap,?_,by dsimp [T];omega,?_⟩
      · change RandomIntRAM.runSegment randomizedProgram ⟨⟨97,M⟩,.running,T⟩ (a+b)=_
        rw [Acceptance.split_segment,ar,PMF.pure_bind,seg]
      · rw [if_pos yes];exact ⟨rfl,x,y,squares,out⟩
    · rw [if_neg (fun xx => yes (test.mpr xx))] at tailResult
      obtain ⟨b,n,bcap,rg,pp,oo,mm,wid,lim,no,gen,seg⟩ := tailResult
      have back : RetryReady p n :=
        ⟨rg,wid.trans fresh.widthOK,lim.trans fresh.limit,pp,oo,mm,
          fun i h1 h2 => (gen _ h2).trans (fresh.padding i h1 h2),no⟩
      refine ⟨a+b,⟨⟨91,n⟩,.running,T+a+b⟩,bud bcap,?_,by dsimp [T];omega,?_⟩
      · change RandomIntRAM.runSegment randomizedProgram ⟨⟨97,M⟩,.running,T⟩ (a+b)=_
        rw [Acceptance.split_segment,ar,PMF.pure_bind,seg]
      · rw [if_neg yes];exact ⟨rfl,rfl,back⟩
  · rw [if_neg valid] at ar
    have no : ¬TwoSquaresComputation.good p q.val := fun h => valid ⟨h.1,h.2.1⟩
    refine ⟨a,⟨⟨91,v⟩,.running,T+a⟩,by simpa using (bud (z:=0) (Nat.zero_le _)),ar,rfl,?_⟩
    rw [if_neg no];exact ⟨rfl,rfl,fresh⟩

end TwoSquaresMachine.Reconstruction

namespace TwoSquaresMachine.Reconstruction
open ANTLocal.IntRAM

/-- All arithmetic, decision, output and timing requirements of the textbook
deterministic contract are discharged by the canonical instruction run.
This final conversion adds a storage bound for reachable cells. -/
theorem attempt_contract_of_storage (C d : ℕ) (pos : 0 < C)
    (storage : ∀ (p : ℕ), p.Prime → p%4=1 → ∀ (g : (ZMod p)ˣ) (e : ℕ) (u : State),
      run attemptProgram ⟨0,inputMemory [(p:ℤ),((g:ZMod p).val:ℤ)]⟩ e=some u → ∀ i,
      (u.memory i).natAbs ≤ C*((serialize [(p:ℤ),((g:ZMod p).val:ℤ)]).length+e+1)^d) :
    ∃ program : Program, ∃ K : ℝ, 0 < K ∧ ∃ C d : ℕ, 0 < C ∧
      ∀ p : ℕ, ∀ hp : Nat.Prime p, p%4=1 →
      (Nat.card {g : (ZMod p)ˣ // (g^((p-1)/4))^2=-1}=(p-1)/2) ∧
      (∀ g : (ZMod p)ˣ, if (g^((p-1)/4))^2=-1 then
        ∃ r t : ℤ, (p:ℤ)=r^2+t^2 ∧ ComputesWithin program [(p:ℤ),((g:ZMod p).val:ℤ)] [1,r,t]
          (K*(bitLength p:ℝ)^3) C d
       else ComputesWithin program [(p:ℤ),((g:ZMod p).val:ℤ)] [0] (K*(bitLength p:ℝ)^3) C d) := by
  refine ⟨attemptProgram,105000,by norm_num,C,d,pos,?_⟩
  intro p hp p4
  letI : Fact p.Prime := ⟨hp⟩
  refine ⟨rootTrial_success_card p4,?_⟩
  intro g
  let inputs : List ℤ := [(p:ℤ),((g:ZMod p).val:ℤ)]
  obtain ⟨k,f,clock,path,halt,answer⟩ := canonical_unit_trial p hp p4 g
  have whenever (xs : List ℤ) (out : outputMatches f.memory xs) :
      ComputesWithin attemptProgram inputs xs (105000*(bitLength p:ℝ)^3) C d :=
    ⟨k+1,by exact_mod_cast clock, k,f,rfl,path,halt,out,fun e _ u run => storage p hp p4 g e u run⟩
  by_cases good : (g^((p-1)/4))^2=-1
  · rw [if_pos good] at answer ⊢
    obtain ⟨x,y,sq,out⟩ := answer
    exact ⟨x,y,sq,whenever _ out⟩
  · rw [if_neg good] at answer ⊢
    exact whenever _ answer

end TwoSquaresMachine.Reconstruction

namespace TwoSquaresMachine.Timing
open ANTLocal.RandomIntRAM
open scoped ENNReal NNReal
open Filter Topology

private noncomputable def badWeight (spec : List ℤ → Prop) (s : RandomIntRAM.State) : ℝ≥0∞ := by
  classical
  exact if s.status=.done ∧ ∃ out, IntRAM.outputMatches s.core.memory out ∧ spec out then 0 else 1

/-- In any horizon long enough for n complete trials, the probability of
still missing a correct answer is bounded by (3/4)^n. No synchronization
of the physical post-draw branch times is required. -/
theorem success_probability_of_trials {α : Type*} (P : RandomIntRAM.Program) (input : List ℤ)
    (spec : List ℤ → Prop) (Ready : RandomIntRAM.State → Prop) (μ : PMF α)
    (good : α → Prop) [DecidablePred good] (d B start : ℕ)
    (initial : RandomIntRAM.State) (boot : run P noOracles input start=PMF.pure initial) (ready : Ready initial)
    (miss : (∑' x, μ x * (if good x then 0 else 1)) ≤ (3:ℝ≥0∞)/4)
    (trial : ∀ s, Ready s → ∃ f : α → RandomIntRAM.State, runSegment P s d=μ.map f ∧
      ∀ x, ∃ k u, d+k≤B ∧ runSegment P (f x) k=PMF.pure u ∧
        (if good x then u.status=.done ∧ ∃ out, IntRAM.outputMatches u.core.memory out ∧ spec out else Ready u)) :
    outcomeProbability P noOracles input spec=1 := by
  classical
  let q := (3:ℝ≥0∞)/4
  have failure (n : ℕ) (N : ℕ) (large : B*n≤N) (s : RandomIntRAM.State) (valid : Ready s) :
      runMean (runSegment P s N) (badWeight spec) ≤ q^n := by
    induction n generalizing s N with
    | zero =>
      rw [pow_zero,←mean_const (runSegment P s N) 1]
      exact mean_mono _ (fun x _ => by unfold badWeight; split <;> simp)
    | succ n ih =>
      obtain ⟨f,draw,laws⟩ := trial s valid
      have point (x : α) : runMean (runSegment P (f x) (N-d)) (badWeight spec) ≤
          (if good x then 0 else 1)*q^n := by
        obtain ⟨k,u,cost,series,branch⟩ := laws x
        rw [Nat.mul_succ] at large
        have pad : N-d=k+((N-d)-k) := by omega
        rw [pad,Acceptance.split_segment,series,PMF.pure_bind]
        by_cases hit : good x
        · rw [if_pos hit] at branch ⊢
          have hd := branch.1
          simp [segment_absorbed P u (by rw [hd];decide),mean_pure,badWeight,branch]
        · rw [if_neg hit] at branch ⊢
          simpa using ih (N-d-k) (by omega) u branch
      have gap : d≤N := by
        obtain ⟨x⟩ := μ.support_nonempty
        obtain ⟨k,u,h,_⟩ := laws x
        rw [Nat.mul_succ] at large
        omega
      have split : runSegment P s N=(μ.map f).bind (fun u => runSegment P u (N-d)) := by
        conv_lhs => rw [show N=d+(N-d) by omega]
        rw [Acceptance.split_segment,draw]
      rw [split,mean_bind,mean_sample,pow_succ']
      calc
        _ ≤ ∑' x, μ x * ((if good x then 0 else 1)*q^n) :=
          ENNReal.tsum_le_tsum (fun x => mul_le_mul_right (point x) _)
        _ = (∑' x, μ x * (if good x then 0 else 1))*q^n := by simp only [←mul_assoc,ENNReal.tsum_mul_right]
        _ ≤ _ := mul_le_mul_left miss _
  have sum (v : PMF RandomIntRAM.State) : runMean v (outputWeight spec)+runMean v (badWeight spec)=1 := by
    rw [←mean_add,←mean_const v 1]
    apply mean_congr
    intro s _
    unfold outputWeight badWeight
    split <;> simp_all
  apply le_antisymm
  · rw [outcome_as_mean]
    exact iSup_le (fun n => (le_self_add).trans (sum _).le)
  · let v := outcomeProbability P noOracles input spec
    have bound (n : ℕ) : (1:ℝ≥0∞) ≤ v+q^n := by
      let ρ := run P noOracles input (start+B*n)
      have br : ρ = runSegment P initial (B*n) := by
        dsimp only [ρ]; rw [run_add_segment,boot,PMF.pure_bind]
      calc 1 = runMean ρ (outputWeight spec)+runMean ρ (badWeight spec) := (sum ρ).symm
           _ ≤ v+q^n := by
             apply add_le_add
             · change runMean (run P noOracles input (start+B*n)) (outputWeight spec) ≤ outcomeProbability P noOracles input spec
               rw [outcome_as_mean];exact le_iSup (fun j : ℕ => runMean (run P noOracles input j) (outputWeight spec)) (start+B*n)
             · rw [br];exact failure n _ le_rfl initial ready
    have tends : Tendsto (fun n : ℕ => v+q^n) atTop (𝓝 (v+0)) :=
      tendsto_const_nhds.add (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
        (by dsimp [q]; rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num))
    simpa only [add_zero] using le_of_tendsto_of_tendsto' tendsto_const_nhds tends bound

end TwoSquaresMachine.Timing

namespace TwoSquaresMachine.Acceptance
open MeasureTheory ANTLocal.IntRAM ANTLocal.RandomIntRAM
open Assembly Draw
open scoped ENNReal
attribute [local instance] Classical.propDecidable

/-- Express the rejection probability for any state at a genuine draw
as the weighted sum over its uniformly sampled binary words. -/
theorem uniform_miss_sum (p : ℕ) [Fact p.Prime] (p4 : p%4=1) (m : Memory) (base time : ℕ)
    (hi : 48<base) (gen : m generator=(base:ℤ)) (wid : m width=(bitLength (p:ℤ):ℤ)) :
    let μ := PMF.uniformOfFintype (Fin (2^p.size))
    (∑' x, μ x * (if TwoSquaresComputation.good p x.val then 0 else 1)) ≤ (3:ℝ≥0∞)/4 := by
  classical
  obtain ⟨_,bound⟩ := draw_good_probability_bounds m base p time p4 hi gen wid
  dsimp only at bound ⊢
  rw [Draw.uniform_word m base (bitLength (p:ℤ)) time hi gen wid] at bound
  have size_eq : bitLength (p:ℤ)=p.size := max_eq_right (Nat.size_pos.mpr (Fact.out : p.Prime).pos)
  rw [size_eq,PMF.toMeasure_map_apply _ _ _ (measurable_of_countable _) (Set.to_countable _).measurableSet,
    PMF.toMeasure_apply _ (Set.to_countable _).measurableSet] at bound
  refine le_trans (le_of_eq (tsum_congr (fun x => ?_))) bound
  by_cases h : TwoSquaresComputation.good p x.val <;> simp [Set.indicator,h]
end TwoSquaresMachine.Acceptance

namespace TwoSquaresMachine.Reconstruction
open ANTLocal.IntRAM Assembly Timing Multiplication
open scoped ENNReal
attribute [local instance] Classical.propDecidable

/-- On the original random RAM with its canonical input, the two-squares
algorithm returns a correct serialized answer with probability one and has a
cubic expected total instruction count, including all rejected draws. -/
theorem randomized_outcome_and_expected_time (p : ℕ) (hp : p.Prime) (p4 : p%4=1) :
    RandomIntRAM.outcomeProbability randomizedProgram RandomIntRAM.noOracles [(p:ℤ)]
      (fun out => ∃ r t : ℤ, out=[r,t] ∧ (p:ℤ)=r^2+t^2) = 1 ∧
    RandomIntRAM.expectedTime randomizedProgram RandomIntRAM.noOracles [(p:ℤ)] ≤
      ENNReal.ofReal (500000*(bitLength (p:ℤ):ℝ)^3) := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let μ := PMF.uniformOfFintype (Fin (2^p.size))
  let pred := fun q : Fin (2^p.size) => TwoSquaresComputation.good p q.val
  let spec := fun out : List ℤ => ∃ r t : ℤ, out=[r,t] ∧ (p:ℤ)=r^2+t^2
  let s := 2*p.size+2
  have width_eq : bitLength (p:ℤ)=p.size := max_eq_right (Nat.size_pos.mpr hp.pos)
  obtain ⟨t₀,m,setup,entry,r⟩ := enters_first_trial p hp.pos
  let start : RandomIntRAM.State := ⟨⟨91,m⟩,.running,t₀⟩
  have stateReady : readyState p start := ⟨rfl,rfl,entry⟩
  have boot : RandomIntRAM.run randomizedProgram RandomIntRAM.noOracles [(p:ℤ)] t₀=PMF.pure start := by
    have init := RandomIntRAM.run_add_segment randomizedProgram [(p:ℤ)] 0 t₀
    simpa [RandomIntRAM.run,r,start] using init
  have small : (∑' q, μ q * (if pred q then 0 else 1)) ≤ (3:ℝ≥0∞)/4 :=
    Acceptance.uniform_miss_sum p p4 m (addressOf s generator) t₀
      (by have := bank_large s generator; omega) (entry.regs.2 generator (by decide) (by decide))
      (by rw [width_eq]; exact entry.widthOK)
  have single (v : RandomIntRAM.State) (ready : readyState p v) :
      ∃ f : Fin (2^p.size) → RandomIntRAM.State, RandomIntRAM.runSegment randomizedProgram v (drawClock p)=μ.map f ∧
        ∀ q, ∃ k u, drawClock p+k≤window p ∧ RandomIntRAM.runSegment randomizedProgram (f q) k=PMF.pure u ∧
          u.time≤v.time+window p ∧
          (if pred q then u.status=.done ∧ ∃ out,outputMatches u.core.memory out ∧ spec out else readyState p u) := by
    obtain ⟨⟨pc,mem⟩,status,time⟩ := v
    rcases ready with ⟨rfl,rfl,R⟩
    refine ⟨sampledState p time mem,Draw.uniform_draw_state mem (addressOf s generator) p.size time
      (by have := bank_large s generator; omega) (R.regs.2 generator (by decide) (by decide)) R.widthOK,?_⟩
    intro q
    obtain ⟨k,u,limit,route,clock,result⟩ := sampled_round p time hp p4 mem R q
    refine ⟨k,u,limit,route,by dsimp; omega,?_⟩
    by_cases h : pred q
    · rw [if_pos h] at result ⊢
      obtain ⟨done,x,y,val,answer⟩ := result
      exact ⟨done,_,answer,x,y,rfl,val⟩
    · rwa [if_neg h] at result ⊢
  constructor
  · apply Timing.success_probability_of_trials randomizedProgram [(p:ℤ)] spec (readyState p) μ pred
        (drawClock p) (window p) t₀ start boot stateReady small
    intro v hv
    obtain ⟨f,draw,laws⟩ := single v hv
    refine ⟨f,draw,fun q => ?_⟩
    obtain ⟨k,u,a,b,_,c⟩ := laws q
    exact ⟨k,u,a,b,c⟩
  · have tails := Timing.segment_mean_of_trials randomizedProgram randomizedProgram_noOracle (readyState p) μ pred
        (drawClock p) (window p) (by dsimp [drawClock];omega) small (by
        intro v hv
        obtain ⟨f,draw,laws⟩ := single v hv
        refine ⟨f,draw,fun q => ?_⟩
        obtain ⟨k,u,a,b,c,tail⟩ := laws q
        refine ⟨k,u,a,b,c,?_⟩
        by_cases e : pred q
        · rw [if_pos e] at tail ⊢
          rw [tail.1]; decide
        · rwa [if_neg e] at tail ⊢)
    have bound := Timing.expectedTime_of_ready_prefix randomizedProgram randomizedProgram_noOracle [(p:ℤ)] t₀
      (window p) start boot le_rfl (fun n => tails n start stateReady)
    apply bound.trans
    have wpos : 1≤p.size := Nat.size_pos.mpr hp.pos
    have boundNat : t₀ + 4*window p ≤ 500000*p.size^3 := by
      have C : 2*p.size+3 ≤ 5*p.size := by omega
      have cube : (2*p.size+3)^3 ≤ (5*p.size)^3 := Nat.pow_le_pow_left C 3
      have linear : p.size ≤ p.size^3 := by simpa using
        (Nat.pow_le_pow_right wpos (by decide : 1≤3))
      dsimp [window]
      nlinarith
    rw [width_eq]
    have co : (((500000*p.size^3:ℕ)):ℝ) = 500000*(p.size:ℝ)^3 := by push_cast; rfl
    rw [←co,ENNReal.ofReal_natCast]
    exact_mod_cast boundNat

end TwoSquaresMachine.Reconstruction

namespace TwoSquaresMachine.Reconstruction
open ANTLocal.IntRAM
open scoped ENNReal

/-- Conversion from the fully instantiated random-trial semantics to the
source's expected-within specification when the uniform storage certificate
is supplied. -/
theorem random_contract_of_storage (C d : ℕ) (pos : 0<C)
    (bound : ∀ (p : ℕ), p.Prime → p%4=1 →
      RandomIntRAM.StoreBound randomizedProgram RandomIntRAM.noOracles [(p:ℤ)] C d) :
    ∃ program : ANTLocal.RandomIntRAM.Program, ∃ K : ℝ, 0 < K ∧ ∃ C d : ℕ, 0 < C ∧
      ∀ p : ℕ, Nat.Prime p → p%4=1 →
        ANTLocal.RandomIntRAM.ExpectedWithin program [(p:ℤ)]
          (fun out => ∃ r t : ℤ, out=[r,t] ∧ (p:ℤ)=r^2+t^2)
          (ENNReal.ofReal (K*(bitLength p:ℝ)^3)) C d := by
  refine ⟨randomizedProgram,500000,by norm_num,C,d,pos,?_⟩
  intro p hp p4
  obtain ⟨correct,clock⟩ := randomized_outcome_and_expected_time p hp p4
  exact ⟨Assembly.randomizedProgram_noOracle,correct,clock,bound p hp p4⟩

end TwoSquaresMachine.Reconstruction

namespace TwoSquaresMachine.SetupWords
open ANTLocal.IntRAM Assembly Timing
open ANTLocal.RandomIntRAM (deterministicCode)

private def tailCode (pc : ℕ) : Program := [
    .arithmetic .sub (reg 21) (reg 48) (.direct 2),
    .arithmetic .add (reg 48) (imm 3) (.direct 0),
    .arithmetic .add (imm 3) (imm 0) (.direct 1),
    .branch .ge (reg 1) (reg 2) (pc+8),
    .arithmetic .add (ind 0) (imm 0) (.indirect 1),
    .arithmetic .add (reg 0) (imm 1) (.direct 0),
    .arithmetic .add (reg 1) (imm 1) (.direct 1),
    .branch .eq (imm 0) (imm 0) (pc+3),
    .arithmetic .sub (reg 0) (reg 2) (.direct 0),
    .arithmetic .add (reg 0) (imm 1) (.direct 1),
    .arithmetic .add (reg 0) (imm 2) (.direct 2),
    .arithmetic .add (ind 1) (imm 0) (.direct 1),
    .arithmetic .add (ind 2) (imm 0) (.direct 2),
    .arithmetic .add (ind 0) (imm 0) (.direct 0),
    .halt]

private def tailFactor (i : ℕ) := if i=0 then 1 else if i≤8 then 2 else 4
private def tailOK (pc M t : ℕ) (u : State) := ∃ i≤14, u.pc=pc+i ∧ bounded (tailFactor i*(M+3*t+3)) u.memory

private theorem tail_step {pc M t : ℕ} {u v : State} {P : Program}
    (fetch : ∀ i : Fin 15, P.getD (pc+i.val) .halt=(tailCode pc).getD i.val .halt)
    (good : tailOK pc M t u) (run : step P u=some v) : tailOK pc M (t+1) v := by
  obtain ⟨k,m⟩:=u
  obtain ⟨i,hi,atPC,old⟩:=good
  change k=pc+i at atPC;subst k
  change bounded (tailFactor i*(M+3*t+3)) m at old
  interval_cases i
  · have f : P.getD (pc+0) .halt=.arithmetic .sub (reg 21) (reg 48) (.direct 2) := fetch 0
    simp only [step,f] at run
    change bounded (1*(M+3*t+3)) m at old
    simp [IntRAM.read,arithmetic,address] at run
    subst v
    refine ⟨1,by decide,rfl,?_⟩
    change bounded (2*(M+3*(t+1)+3)) (Function.update m _ _)
    apply cappedUpdate old (by omega)
    exact (Int.natAbs_sub_le ..).trans (by have := old 21;have := old 48;omega)
  · have f : P.getD (pc+1) .halt=.arithmetic .add (reg 48) (imm 3) (.direct 0) := fetch 1
    simp only [step,f] at run
    change bounded (2*(M+3*t+3)) m at old
    simp [IntRAM.read,arithmetic,address] at run
    subst v
    refine ⟨2,by decide,rfl,?_⟩
    change bounded (2*(M+3*(t+1)+3)) (Function.update m _ _)
    apply cappedUpdate old (by omega)
    exact (Int.natAbs_add_le ..).trans (by have := old 48;norm_num;omega)
  · have f : P.getD (pc+2) .halt=.arithmetic .add (imm 3) (imm 0) (.direct 1) := fetch 2
    simp only [step,f] at run
    change bounded (2*(M+3*t+3)) m at old
    simp [IntRAM.read,arithmetic,address] at run
    subst v
    refine ⟨3,by decide,rfl,?_⟩
    change bounded (2*(M+3*(t+1)+3)) (Function.update m _ _)
    apply cappedUpdate old (by omega)
    norm_num;omega
  · have f : P.getD (pc+3) .halt=.branch .ge (reg 1) (reg 2) (pc+8) := fetch 3
    simp only [step,f] at run
    change bounded (2*(M+3*t+3)) m at old
    simp [IntRAM.read,comparison] at run;subst v
    split
    · exact ⟨8,by decide,rfl,fun k => (old k).trans (by norm_num [tailFactor] <;> omega)⟩
    · exact ⟨4,by decide,rfl,fun k => (old k).trans (by norm_num [tailFactor] <;> omega)⟩
  · have f : P.getD (pc+4) .halt=.arithmetic .add (ind 0) (imm 0) (.indirect 1) := fetch 4
    simp only [step,f] at run
    change bounded (2*(M+3*t+3)) m at old
    by_cases h0 : 0≤m 0 <;> by_cases h1 : 0≤m 1 <;> simp [IntRAM.read,arithmetic,address, h0, h1] at run
    subst v
    refine ⟨5,by decide,rfl,?_⟩
    change bounded (2*(M+3*(t+1)+3)) (Function.update m _ _)
    apply cappedUpdate old (by omega)
    exact (old (m 0).toNat).trans (by omega)
  · have f : P.getD (pc+5) .halt=.arithmetic .add (reg 0) (imm 1) (.direct 0) := fetch 5
    simp only [step,f] at run
    change bounded (2*(M+3*t+3)) m at old
    simp [IntRAM.read,arithmetic,address] at run
    subst v
    refine ⟨6,by decide,rfl,?_⟩
    change bounded (2*(M+3*(t+1)+3)) (Function.update m _ _)
    apply cappedUpdate old (by omega)
    exact (Int.natAbs_add_le ..).trans (by have := old 0;norm_num;omega)
  · have f : P.getD (pc+6) .halt=.arithmetic .add (reg 1) (imm 1) (.direct 1) := fetch 6
    simp only [step,f] at run
    change bounded (2*(M+3*t+3)) m at old
    simp [IntRAM.read,arithmetic,address] at run
    subst v
    refine ⟨7,by decide,rfl,?_⟩
    change bounded (2*(M+3*(t+1)+3)) (Function.update m _ _)
    apply cappedUpdate old (by omega)
    exact (Int.natAbs_add_le ..).trans (by have := old 1;norm_num;omega)
  · have f : P.getD (pc+7) .halt=.branch .eq (imm 0) (imm 0) (pc+3) := fetch 7
    simp only [step,f] at run
    change bounded (2*(M+3*t+3)) m at old
    simp [IntRAM.read,comparison] at run;subst v
    exact ⟨3,by decide,rfl,fun k => (old k).trans (by norm_num [tailFactor] <;> omega)⟩
  · have f : P.getD (pc+8) .halt=.arithmetic .sub (reg 0) (reg 2) (.direct 0) := fetch 8
    simp only [step,f] at run
    change bounded (2*(M+3*t+3)) m at old
    simp [IntRAM.read,arithmetic,address] at run
    subst v
    refine ⟨9,by decide,rfl,?_⟩
    change bounded (4*(M+3*(t+1)+3)) (Function.update m _ _)
    apply cappedUpdate old (by omega)
    exact (Int.natAbs_sub_le ..).trans (by have := old 0;have := old 2;omega)
  · have f : P.getD (pc+9) .halt=.arithmetic .add (reg 0) (imm 1) (.direct 1) := fetch 9
    simp only [step,f] at run
    change bounded (4*(M+3*t+3)) m at old
    simp [IntRAM.read,arithmetic,address] at run
    subst v
    refine ⟨10,by decide,rfl,?_⟩
    change bounded (4*(M+3*(t+1)+3)) (Function.update m _ _)
    apply cappedUpdate old (by omega)
    exact (Int.natAbs_add_le ..).trans (by have := old 0;norm_num;omega)
  · have f : P.getD (pc+10) .halt=.arithmetic .add (reg 0) (imm 2) (.direct 2) := fetch 10
    simp only [step,f] at run
    change bounded (4*(M+3*t+3)) m at old
    simp [IntRAM.read,arithmetic,address] at run
    subst v
    refine ⟨11,by decide,rfl,?_⟩
    change bounded (4*(M+3*(t+1)+3)) (Function.update m _ _)
    apply cappedUpdate old (by omega)
    exact (Int.natAbs_add_le ..).trans (by have := old 0;norm_num;omega)
  · have f : P.getD (pc+11) .halt=.arithmetic .add (ind 1) (imm 0) (.direct 1) := fetch 11
    simp only [step,f] at run
    change bounded (4*(M+3*t+3)) m at old
    by_cases h1 : 0≤m 1 <;> simp [IntRAM.read,arithmetic,address, h1] at run
    subst v
    refine ⟨12,by decide,rfl,?_⟩
    change bounded (4*(M+3*(t+1)+3)) (Function.update m _ _)
    apply cappedUpdate old (by omega)
    exact (old (m 1).toNat).trans (by omega)
  · have f : P.getD (pc+12) .halt=.arithmetic .add (ind 2) (imm 0) (.direct 2) := fetch 12
    simp only [step,f] at run
    change bounded (4*(M+3*t+3)) m at old
    by_cases h2 : 0≤m 2 <;> simp [IntRAM.read,arithmetic,address, h2] at run
    subst v
    refine ⟨13,by decide,rfl,?_⟩
    change bounded (4*(M+3*(t+1)+3)) (Function.update m _ _)
    apply cappedUpdate old (by omega)
    exact (old (m 2).toNat).trans (by omega)
  · have f : P.getD (pc+13) .halt=.arithmetic .add (ind 0) (imm 0) (.direct 0) := fetch 13
    simp only [step,f] at run
    change bounded (4*(M+3*t+3)) m at old
    by_cases h0 : 0≤m 0 <;> simp [IntRAM.read,arithmetic,address, h0] at run
    subst v
    refine ⟨14,by decide,rfl,?_⟩
    change bounded (4*(M+3*(t+1)+3)) (Function.update m _ _)
    apply cappedUpdate old (by omega)
    exact (old (m 0).toNat).trans (by omega)
  · have f : P.getD (pc+14) .halt=.halt := fetch 14
    simp only [step,f] at run
    cases run

set_option maxRecDepth 50000 in
/-- Every machine cell stays linearly bounded during the entire output relocation,
including the reverse-offset corrections, indirect writes and final dereferences. -/
theorem output_relocation_store_bound (random : Bool) (M : ℕ) (m : Memory) (start : ∀ k, (m k).natAbs≤M) :
    let P := if random then deterministicCode randomizedProgram else attemptProgram
    let pc := if random then 843 else 834
    ∀ e v, run P ⟨pc,m⟩ e=some v → ∀ k, (v.memory k).natAbs≤4*(M+3*e+3) := by
  let P := if random then deterministicCode randomizedProgram else attemptProgram
  let pc := if random then 843 else 834
  have fetch (i : Fin 15) : P.getD (pc+i.val) .halt=(tailCode pc).getD i.val .halt := by
    cases random <;> fin_cases i <;> rfl
  have loop (t : ℕ) : ∀ v, run P ⟨pc,m⟩ t=some v → tailOK pc M t v := by
    induction t with
    | zero => intro v r;cases r;exact ⟨0,by decide,rfl,fun k => (start k).trans (by simp [tailFactor])⟩
    | succ t ih =>
      intro v r;rw [run] at r
      cases a : run P ⟨pc,m⟩ t with
      | none => simp [a] at r
      | some x => rw [a] at r;exact tail_step fetch (ih x a) r
  dsimp only
  intro t v r k
  obtain ⟨i,_,_,bound⟩ := loop t v r
  exact (bound k).trans (by unfold tailFactor;split <;> first | omega | split <;> omega)

end TwoSquaresMachine.SetupWords

namespace TwoSquaresMachine.SetupWords
open ANTLocal.IntRAM Assembly Timing
open ANTLocal.RandomIntRAM (deterministicCode)

private structure EncodingCells (M t : ℕ) (m : Memory) : Prop where
  all : bounded (3*(M+t+4)) m
  bank : ∀ k, k=39 ∨ k=41 → (m k).natAbs≤M
  lane : (m 13).natAbs≤M+t
  high : 64≤m 21

private theorem encoding_next {M t : ℕ} {m : Memory} (s : EncodingCells M t m) : EncodingCells M (t+1) m :=
  ⟨fun k => (s.all k).trans (by omega),s.bank,s.lane.trans (by omega),s.high⟩

private theorem encoding_update {M t : ℕ} {m : Memory} (s : EncodingCells M t m) (k : ℕ) (z : ℤ)
    (ok : z.natAbs≤3*(M+(t+1)+4)) (fixed : k≠39 ∧ k≠41)
    (l : k=13 → z.natAbs≤M+(t+1)) (h : k=21 → 64≤z) :
    EncodingCells M (t+1) (Function.update m k z) := by
  refine ⟨cappedUpdate s.all (by omega) _ _ ok,?_,?_,?_⟩
  · intro j jj
    rw [Function.update_of_ne (show j≠k by omega)]
    exact s.bank j jj
  · by_cases c : 13=k
    · simpa [c] using l c.symm
    · rw [Function.update_of_ne c];exact s.lane.trans (by omega)
  · by_cases c : 21=k
    · simpa [c] using h c.symm
    · rw [Function.update_of_ne c];exact s.high

private def admissible : Operand → Prop
  | .constant v => v.natAbs≤3
  | _ => True
private theorem bounded_operand {M t} {m : Memory} (h : EncodingCells M t m)
    {a : Operand} {v : ℤ} (ok : admissible a) (r : IntRAM.read m a=some v) :
    v.natAbs≤3*(M+t+4) := by
  cases a with
  | constant z => simp [IntRAM.read] at r;subst v;change z.natAbs≤3 at ok;omega
  | direct j => simp [IntRAM.read] at r;exact r ▸ h.all j
  | indirect j =>
    by_cases pos : 0≤m j
    · simp [IntRAM.read,pos] at r;exact r ▸ h.all _
    · simp [IntRAM.read,pos] at r

private def sideDest : Destination → Prop
  | .direct k => k≠39 ∧ k≠41 ∧ k≠13 ∧ k≠21
  | .indirect k => k=21

private theorem side_address {M t m} (s : EncodingCells M t m) {d : Destination} {k : ℕ}
    (hd : sideDest d) (rk : address m d=some k) : k≠39 ∧ k≠41 ∧ k≠13 ∧ k≠21 := by
  cases d with
  | direct j => simp [address] at rk;exact rk ▸ hd
  | indirect j =>
    change j=21 at hd;subst j
    have high:=s.high
    simp [address,show 0≤m 21 by omega] at rk
    omega

private theorem add_write {P : Program} {pc : ℕ} {m : Memory} {v : State} {a b d}
    (fetch : P.getD pc .halt=.arithmetic .add a b d) (hr : step P ⟨pc,m⟩=some v) :
    ∃ x y k, IntRAM.read m a=some x ∧ IntRAM.read m b=some y ∧ address m d=some k ∧
      v=⟨pc+1,Function.update m k (x+y)⟩ := by
  simp only [step,fetch] at hr
  cases ha : IntRAM.read m a with
  | none => simp [ha] at hr
  | some x =>
    cases hb : IntRAM.read m b with
    | none => simp [ha,hb] at hr
    | some y =>
      cases hd : address m d with
      | none => simp [ha,hb,arithmetic,hd] at hr
      | some k =>
        simp [ha,hb,arithmetic,hd] at hr
        exact ⟨x,y,k,rfl,rfl,rfl,hr.symm⟩

private inductive EncodingRow (lo hi : ℕ) : Instruction → Prop
  | simple {a b d} : admissible a → b.natAbs≤1 → sideDest d →
      EncodingRow lo hi (.arithmetic .add a (imm b) d)
  | zeroLane : EncodingRow lo hi (.arithmetic .add (imm 0) (imm 0) (.direct 13))
  | advanceLane : EncodingRow lo hi (.arithmetic .add (reg 13) (imm 1) (.direct 13))
  | advanceOutput : EncodingRow lo hi (.arithmetic .add (reg 21) (imm 1) (.direct 21))
  | pointer {b} : (b=39 ∨ b=41) → EncodingRow lo hi (.arithmetic .add (reg b) (reg 13) (.direct 19))
  | branch {op a b dst} : lo≤dst → dst≤hi → EncodingRow lo hi (.branch op a b dst)

private theorem early_step {P : Program} {pc lo hi M t : ℕ} {m : Memory} {v : State}
    (row : EncodingRow lo hi (P.getD pc .halt)) (inside : lo≤pc ∧ pc<hi)
    (s : EncodingCells M t m) (hr : step P ⟨pc,m⟩=some v) :
    lo≤v.pc ∧ v.pc≤hi ∧ EncodingCells M (t+1) v.memory := by
  generalize hf : P.getD pc .halt=ins at row
  have next {m' : Memory} (e : v=⟨pc+1,m'⟩) (body : EncodingCells M (t+1) m') :
      lo≤v.pc ∧ v.pc≤hi ∧ EncodingCells M (t+1) v.memory := by
    subst v;exact ⟨by change lo≤pc+1;omega,by change pc+1≤hi;omega,body⟩
  cases row with
  | @simple a b d small bsize dest =>
    obtain ⟨x,y,k,ax,by',dk,rv⟩ := add_write hf hr
    simp [IntRAM.read,imm] at by';subst y
    obtain ⟨k1,k2,k3,k4⟩:=side_address s dest dk
    apply next rv
    apply encoding_update s _ _ _ ⟨k1,k2⟩ (fun e => (k3 e).elim) (fun e => (k4 e).elim)
    exact (Int.natAbs_add_le ..).trans (by have := bounded_operand s small ax;omega)
  | zeroLane =>
    obtain ⟨x,y,k,ax,by',dk,rv⟩ := add_write hf hr
    simp [IntRAM.read,imm,address] at ax by' dk;subst x;subst y;subst k
    exact next rv (encoding_update s _ _ (by simp) (by decide) (by simp) (by intro h;omega))
  | advanceLane =>
    obtain ⟨x,y,k,ax,by',dk,rv⟩ := add_write hf hr
    simp [IntRAM.read,reg,imm,address] at ax by' dk;subst x;subst y;subst k
    have l : (m 13+1).natAbs≤M+(t+1) := (Int.natAbs_add_le ..).trans (by have := s.lane;norm_num;omega)
    exact next rv (encoding_update s _ _ (l.trans (by omega)) (by decide) (fun _=>l) (by intro h;omega))
  | advanceOutput =>
    obtain ⟨x,y,k,ax,by',dk,rv⟩ := add_write hf hr
    simp [IntRAM.read,reg,imm,address] at ax by' dk;subst x;subst y;subst k
    have c : (m 21+1).natAbs≤3*(M+(t+1)+4) := (Int.natAbs_add_le ..).trans (by have := s.all 21;norm_num;omega)
    exact next rv (encoding_update s _ _ c (by decide) (by intro h;omega) (by have := s.high;omega))
  | @pointer b bank =>
    obtain ⟨x,y,k,ax,by',dk,rv⟩ := add_write hf hr
    simp [IntRAM.read,reg,address] at ax by' dk;subst x;subst y;subst k
    apply next rv
    apply encoding_update s _ _ _ (by decide) (by intro h;omega) (by intro h;omega)
    exact (Int.natAbs_add_le ..).trans (by have := s.lane;have:=s.bank b bank;omega)
  | @branch op a b dst left right =>
    simp only [step,hf] at hr
    cases ha : IntRAM.read m a with
    | none => simp [ha] at hr
    | some x =>
      cases hb : IntRAM.read m b with
      | none => simp [ha,hb] at hr
      | some y =>
        cases k : comparison op x y <;> simp [ha,hb,k] at hr <;> subst v
        · exact ⟨by change lo≤pc+1;omega,by change pc+1≤hi;omega,encoding_next s⟩
        · exact ⟨left,right,encoding_next s⟩

end TwoSquaresMachine.SetupWords

namespace TwoSquaresMachine.SetupWords
open ANTLocal.IntRAM Assembly Timing
open ANTLocal.RandomIntRAM (deterministicCode)
private def eCode (r : Bool) := if r then deterministicCode randomizedProgram else attemptProgram
private def eStart (r : Bool) := if r then 798 else 783
private def eMid (r : Bool) := if r then 843 else 834

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2500000 in
private theorem rows_false (i : Fin 50) : EncodingRow 784 834 ((eCode false).getD (784+i.val) .halt) := by
  fin_cases i
  · exact EncodingRow.simple (by dsimp [admissible,imm,ind,reg] <;> decide) (by decide) (by dsimp [sideDest,outputPtr,significant,xDigit] <;> decide)
  · exact EncodingRow.advanceOutput
  · exact EncodingRow.simple (by dsimp [admissible,imm,ind,reg] <;> decide) (by decide) (by dsimp [sideDest,outputPtr,significant,xDigit] <;> decide)
  · exact EncodingRow.advanceOutput
  · exact EncodingRow.simple (by dsimp [admissible,imm,ind,reg] <;> decide) (by decide) (by dsimp [sideDest,outputPtr,significant,xDigit] <;> decide)
  · exact EncodingRow.advanceOutput
  · exact EncodingRow.simple (by dsimp [admissible,imm,ind,reg] <;> decide) (by decide) (by dsimp [sideDest,outputPtr,significant,xDigit] <;> decide)
  · exact EncodingRow.advanceOutput
  · exact EncodingRow.simple (by dsimp [admissible,imm,ind,reg] <;> decide) (by decide) (by dsimp [sideDest,outputPtr,significant,xDigit] <;> decide)
  · exact EncodingRow.zeroLane
  · exact EncodingRow.branch (by decide) (by decide)
  · exact EncodingRow.pointer (by decide)
  · exact EncodingRow.simple (by dsimp [admissible,imm,ind,reg] <;> decide) (by decide) (by dsimp [sideDest,outputPtr,significant,xDigit] <;> decide)
  · exact EncodingRow.branch (by decide) (by decide)
  · exact EncodingRow.simple (by dsimp [admissible,imm,ind,reg] <;> decide) (by decide) (by dsimp [sideDest,outputPtr,significant,xDigit] <;> decide)
  · exact EncodingRow.advanceLane
  · exact EncodingRow.branch (by decide) (by decide)
  · exact EncodingRow.simple (by dsimp [admissible,imm,ind,reg] <;> decide) (by decide) (by dsimp [sideDest,outputPtr,significant,xDigit] <;> decide)
  · exact EncodingRow.advanceOutput
  · exact EncodingRow.simple (by dsimp [admissible,imm,ind,reg] <;> decide) (by decide) (by dsimp [sideDest,outputPtr,significant,xDigit] <;> decide)
  · exact EncodingRow.advanceOutput
  · exact EncodingRow.zeroLane
  · exact EncodingRow.branch (by decide) (by decide)
  · exact EncodingRow.pointer (by decide)
  · exact EncodingRow.simple (by dsimp [admissible,imm,ind,reg] <;> decide) (by decide) (by dsimp [sideDest,outputPtr,significant,xDigit] <;> decide)
  · exact EncodingRow.simple (by dsimp [admissible,imm,ind,reg] <;> decide) (by decide) (by dsimp [sideDest,outputPtr,significant,xDigit] <;> decide)
  · exact EncodingRow.advanceOutput
  · exact EncodingRow.advanceLane
  · exact EncodingRow.branch (by decide) (by decide)
  · exact EncodingRow.simple (by dsimp [admissible,imm,ind,reg] <;> decide) (by decide) (by dsimp [sideDest,outputPtr,significant,xDigit] <;> decide)
  · exact EncodingRow.zeroLane
  · exact EncodingRow.branch (by decide) (by decide)
  · exact EncodingRow.pointer (by decide)
  · exact EncodingRow.simple (by dsimp [admissible,imm,ind,reg] <;> decide) (by decide) (by dsimp [sideDest,outputPtr,significant,xDigit] <;> decide)
  · exact EncodingRow.branch (by decide) (by decide)
  · exact EncodingRow.simple (by dsimp [admissible,imm,ind,reg] <;> decide) (by decide) (by dsimp [sideDest,outputPtr,significant,xDigit] <;> decide)
  · exact EncodingRow.advanceLane
  · exact EncodingRow.branch (by decide) (by decide)
  · exact EncodingRow.simple (by dsimp [admissible,imm,ind,reg] <;> decide) (by decide) (by dsimp [sideDest,outputPtr,significant,xDigit] <;> decide)
  · exact EncodingRow.advanceOutput
  · exact EncodingRow.simple (by dsimp [admissible,imm,ind,reg] <;> decide) (by decide) (by dsimp [sideDest,outputPtr,significant,xDigit] <;> decide)
  · exact EncodingRow.advanceOutput
  · exact EncodingRow.zeroLane
  · exact EncodingRow.branch (by decide) (by decide)
  · exact EncodingRow.pointer (by decide)
  · exact EncodingRow.simple (by dsimp [admissible,imm,ind,reg] <;> decide) (by decide) (by dsimp [sideDest,outputPtr,significant,xDigit] <;> decide)
  · exact EncodingRow.simple (by dsimp [admissible,imm,ind,reg] <;> decide) (by decide) (by dsimp [sideDest,outputPtr,significant,xDigit] <;> decide)
  · exact EncodingRow.advanceOutput
  · exact EncodingRow.advanceLane
  · exact EncodingRow.branch (by decide) (by decide)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2500000 in
private theorem rows_true (i : Fin 44) : EncodingRow 799 843 ((eCode true).getD (799+i.val) .halt) := by
  fin_cases i
  · exact EncodingRow.simple (by dsimp [admissible,imm,ind,reg] <;> decide) (by decide) (by dsimp [sideDest,outputPtr,significant,xDigit] <;> decide)
  · exact EncodingRow.advanceOutput
  · exact EncodingRow.simple (by dsimp [admissible,imm,ind,reg] <;> decide) (by decide) (by dsimp [sideDest,outputPtr,significant,xDigit] <;> decide)
  · exact EncodingRow.zeroLane
  · exact EncodingRow.branch (by decide) (by decide)
  · exact EncodingRow.pointer (by decide)
  · exact EncodingRow.simple (by dsimp [admissible,imm,ind,reg] <;> decide) (by decide) (by dsimp [sideDest,outputPtr,significant,xDigit] <;> decide)
  · exact EncodingRow.branch (by decide) (by decide)
  · exact EncodingRow.simple (by dsimp [admissible,imm,ind,reg] <;> decide) (by decide) (by dsimp [sideDest,outputPtr,significant,xDigit] <;> decide)
  · exact EncodingRow.advanceLane
  · exact EncodingRow.branch (by decide) (by decide)
  · exact EncodingRow.simple (by dsimp [admissible,imm,ind,reg] <;> decide) (by decide) (by dsimp [sideDest,outputPtr,significant,xDigit] <;> decide)
  · exact EncodingRow.advanceOutput
  · exact EncodingRow.simple (by dsimp [admissible,imm,ind,reg] <;> decide) (by decide) (by dsimp [sideDest,outputPtr,significant,xDigit] <;> decide)
  · exact EncodingRow.advanceOutput
  · exact EncodingRow.zeroLane
  · exact EncodingRow.branch (by decide) (by decide)
  · exact EncodingRow.pointer (by decide)
  · exact EncodingRow.simple (by dsimp [admissible,imm,ind,reg] <;> decide) (by decide) (by dsimp [sideDest,outputPtr,significant,xDigit] <;> decide)
  · exact EncodingRow.simple (by dsimp [admissible,imm,ind,reg] <;> decide) (by decide) (by dsimp [sideDest,outputPtr,significant,xDigit] <;> decide)
  · exact EncodingRow.advanceOutput
  · exact EncodingRow.advanceLane
  · exact EncodingRow.branch (by decide) (by decide)
  · exact EncodingRow.simple (by dsimp [admissible,imm,ind,reg] <;> decide) (by decide) (by dsimp [sideDest,outputPtr,significant,xDigit] <;> decide)
  · exact EncodingRow.zeroLane
  · exact EncodingRow.branch (by decide) (by decide)
  · exact EncodingRow.pointer (by decide)
  · exact EncodingRow.simple (by dsimp [admissible,imm,ind,reg] <;> decide) (by decide) (by dsimp [sideDest,outputPtr,significant,xDigit] <;> decide)
  · exact EncodingRow.branch (by decide) (by decide)
  · exact EncodingRow.simple (by dsimp [admissible,imm,ind,reg] <;> decide) (by decide) (by dsimp [sideDest,outputPtr,significant,xDigit] <;> decide)
  · exact EncodingRow.advanceLane
  · exact EncodingRow.branch (by decide) (by decide)
  · exact EncodingRow.simple (by dsimp [admissible,imm,ind,reg] <;> decide) (by decide) (by dsimp [sideDest,outputPtr,significant,xDigit] <;> decide)
  · exact EncodingRow.advanceOutput
  · exact EncodingRow.simple (by dsimp [admissible,imm,ind,reg] <;> decide) (by decide) (by dsimp [sideDest,outputPtr,significant,xDigit] <;> decide)
  · exact EncodingRow.advanceOutput
  · exact EncodingRow.zeroLane
  · exact EncodingRow.branch (by decide) (by decide)
  · exact EncodingRow.pointer (by decide)
  · exact EncodingRow.simple (by dsimp [admissible,imm,ind,reg] <;> decide) (by decide) (by dsimp [sideDest,outputPtr,significant,xDigit] <;> decide)
  · exact EncodingRow.simple (by dsimp [admissible,imm,ind,reg] <;> decide) (by decide) (by dsimp [sideDest,outputPtr,significant,xDigit] <;> decide)
  · exact EncodingRow.advanceOutput
  · exact EncodingRow.advanceLane
  · exact EncodingRow.branch (by decide) (by decide)

private theorem encodingRow (r : Bool) (i : ℕ) (lo : eStart r + 1 ≤ i) (hi : i < eMid r) :
    EncodingRow (eStart r+1) (eMid r) ((eCode r).getD i .halt) := by
  cases r
  · change 784 ≤ i at lo;change i < 834 at hi
    change EncodingRow 784 834 ((eCode false).getD i .halt)
    simpa only [show 784+(i-784)=i by omega] using rows_false ⟨i-784,by omega⟩
  · change 799 ≤ i at lo;change i < 843 at hi
    change EncodingRow 799 843 ((eCode true).getD i .halt)
    simpa only [show 799+(i-799)=i by omega] using rows_true ⟨i-799,by omega⟩

set_option maxRecDepth 50000 in
/-- Starting with the actual output bank allocated above the registers, every
cell in every reachable intermediate state of both full success encoders has
a linear bound. This includes the header, both length and digit scans, and
relocation through the final three indirect reads. -/
theorem encoder_store_bound (random : Bool) (M : ℕ) (m : Memory)
    (initBound : ∀ k, (m k).natAbs≤M) (high : 64≤m outputBase) :
    let P := if random then deterministicCode randomizedProgram else attemptProgram
    let pc := if random then 798 else 783
    ∀ e v, run P ⟨pc,m⟩ e=some v → ∀ k, (v.memory k).natAbs≤12*(M+e+5) := by
  let P := eCode random
  let beginPC := eStart random
  let cut := eMid random
  let nextMem := Function.update m 21 (m 48)
  have first : step P ⟨beginPC,m⟩=some ⟨beginPC+1,nextMem⟩ := by
    have f : P.getD beginPC .halt=.arithmetic .add (reg 48) (imm 0) (.direct 21) := by cases random <;> rfl
    simp only [step,f];simp [IntRAM.read,address,arithmetic,nextMem]
  have initial : EncodingCells M 1 nextMem := by
    refine ⟨cappedUpdate initBound (by omega) _ _ ((initBound 48).trans (by omega)),?_,?_,?_⟩
    · intro k kb;rw [show nextMem k=m k from Function.update_of_ne (by omega) ..];exact initBound k
    · change (m 13).natAbs≤M+1
      exact (initBound _).trans (by omega)
    · change 64≤(Function.update m 21 (m 48)) 21
      simpa using high
  have loop (e : ℕ) : ∀ v, run P ⟨beginPC,m⟩ e=some v →
      (e=0 ∧ v=⟨beginPC,m⟩) ∨
      ((beginPC+1≤v.pc ∧ v.pc<cut) ∧ EncodingCells M e v.memory) ∨
      ∃ j≤e, ∃ out : Memory, bounded (3*(M+j+4)) out ∧ run P ⟨cut,out⟩ (e-j)=some v := by
    induction e with
    | zero => intro v r;cases r;exact .inl ⟨rfl,rfl⟩
    | succ e ih =>
      intro v rv;rw [run] at rv
      cases once : run P ⟨beginPC,m⟩ e with
      | none => simp [once] at rv
      | some old =>
        rw [once] at rv
        change step P old=some v at rv
        rcases ih old once with ⟨rfl,rfl⟩|⟨pos,cond⟩|⟨j,le,out,hout,reached⟩
        · rw [first] at rv;cases rv
          exact .inr (.inl ⟨⟨le_rfl,by change eStart random+1<eMid random; cases random <;> decide⟩,initial⟩)
        · have ⟨xl,xh,saved⟩ := early_step (encodingRow random old.pc pos.1 pos.2) pos cond rv
          by_cases done : v.pc=cut
          · right;right;refine ⟨e+1,le_rfl,v.memory,saved.all,?_⟩
            rw [Nat.sub_self];cases v;simp_all [run]
          · exact .inr (.inl ⟨⟨xl,by omega⟩,saved⟩)
        · right;right;refine ⟨j,by omega,out,hout,?_⟩
          rw [show e+1-j=(e-j)+1 by omega,run,reached]
          exact rv
  dsimp only
  intro e v r k
  rcases loop e v r with ⟨rfl,rfl⟩|⟨_,est⟩|⟨j,jle,out,store,trail⟩
  · change (m k).natAbs≤12*(M+0+5);exact (initBound _).trans (by omega)
  · exact (est.all _).trans (by omega)
  · have b := output_relocation_store_bound random _ out store (e-j) v trail k
    omega

end TwoSquaresMachine.SetupWords

namespace TwoSquaresMachine.SetupWords
open ANTLocal.IntRAM Assembly Timing
open ANTLocal.RandomIntRAM (deterministicCode)

private def eLast (r : Bool) := if r then 857 else 848
private def stopsIn (lo hi pc : ℕ) : Instruction → Bool
  | .halt => true
  | .arithmetic .. => decide (pc+1≤hi)
  | .branch _ _ _ target => decide (pc+1≤hi ∧ lo≤target ∧ target≤hi)

private theorem pc_next {P : Program} {pc lo hi : ℕ} {m : Memory} {v : State}
    (row : stopsIn lo hi pc (P.getD pc .halt)=true) (lower : lo≤pc) (exec : step P ⟨pc,m⟩=some v) :
    lo≤v.pc ∧ v.pc≤hi := by
  unfold step at exec
  cases ins : P.getD pc .halt with
  | halt => rw [ins] at exec;cases exec
  | branch op a b dst =>
    simp only [ins,stopsIn,decide_eq_true_eq] at row
    rw [ins] at exec
    cases ra : IntRAM.read m a with
    | none => simp [ra] at exec
    | some x =>
      cases rb : IntRAM.read m b with
      | none => simp [ra,rb] at exec
      | some y =>
        cases h : comparison op x y <;> simp [ra,rb,h] at exec <;> subst v
        · exact ⟨(Nat.le_succ_of_le lower),row.1⟩
        · exact row.2
  | arithmetic op a b dst =>
    simp only [ins,stopsIn,decide_eq_true_eq] at row
    rw [ins] at exec
    cases ra : IntRAM.read m a with
    | none => simp [ra] at exec
    | some x =>
      cases rb : IntRAM.read m b with
      | none => simp [ra,rb] at exec
      | some y =>
        cases ar : arithmetic op x y with
        | none => simp [ra,rb,ar] at exec
        | some z =>
          cases ad : address m dst with
          | none => simp [ra,rb,ar,ad] at exec
          | some k => simp [ra,rb,ar,ad] at exec;subst v;exact ⟨Nat.le_succ_of_le lower,row⟩

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 50000 in
private theorem eRows (r : Bool) (i : ℕ) (lo : eStart r ≤ i) (hi : i ≤ eLast r) :
    stopsIn (eStart r) (eLast r) i ((eCode r).getD i .halt)=true := by
  cases r
  · change 783 ≤ i at lo;change i ≤ 848 at hi
    have ok (j : Fin 66) : stopsIn 783 848 (783+j.val) ((eCode false).getD (783+j.val) .halt)=true := by
      fin_cases j <;> decide
    change stopsIn 783 848 i ((eCode false).getD i .halt)=true
    simpa only [show 783+(i-783)=i by omega] using ok ⟨i-783,by omega⟩
  · change 798 ≤ i at lo;change i ≤ 857 at hi
    have ok (j : Fin 60) : stopsIn 798 857 (798+j.val) ((eCode true).getD (798+j.val) .halt)=true := by
      fin_cases j <;> decide
    change stopsIn 798 857 i ((eCode true).getD i .halt)=true
    simpa only [show 798+(i-798)=i by omega] using ok ⟨i-798,by omega⟩

/-- Once either real machine reaches the encoder, it can only visit encoder
instructions and its final HALT. In particular a randomized execution cannot
return to its draw instruction. -/
theorem encoder_pc_range (random : Bool) (pc : ℕ) (m : Memory)
    (lower : (if random then 798 else 783) ≤ pc) (upper : pc ≤ (if random then 857 else 848)) :
    let P := if random then deterministicCode randomizedProgram else attemptProgram
    ∀ e v, run P ⟨pc,m⟩ e=some v → (if random then 798 else 783) ≤ v.pc ∧ v.pc ≤ (if random then 857 else 848) := by
  let P := eCode random
  change ∀ e v, run P ⟨pc,m⟩ e=some v → eStart random≤v.pc ∧ v.pc≤eLast random
  intro e
  induction e with
  | zero => intro v r;cases r;exact ⟨lower,upper⟩
  | succ e ih =>
    intro v r;rw [run] at r
    cases re : run P ⟨pc,m⟩ e with
    | none => simp [re] at r
    | some z =>
      rw [re] at r
      have hz := ih z re
      exact pc_next (eRows random z.pc hz.1 hz.2) hz.1 r

end TwoSquaresMachine.SetupWords
namespace TwoSquaresMachine.CellSafety
open ANTLocal.IntRAM Assembly
/-- The lower boundary of the bit arrays is 64+h. Their base pointers and the
fixed loop limits are at most 64+h+d. The parameter t is the elapsed core time. -/
private structure Form where
  c : ℤ
  h : ℤ := 0
  d : ℤ := 0
  t : ℤ := 0
  deriving DecidableEq, Inhabited

private def val (a : Form) (h d t : ℕ) : ℤ := a.c+a.h*h+a.d*d+a.t*t
private def constant (z : ℤ) : Form := ⟨z,0,0,0⟩
private def plus (a b : Form) : Form := ⟨a.c+b.c,a.h+b.h,a.d+b.d,a.t+b.t⟩
private def neg (a : Form) : Form := ⟨-a.c,-a.h,-a.d,-a.t⟩
private def next (a : Form) : Form := ⟨a.c+a.t,a.h,a.d,a.t⟩
private def leF (a b : Form) : Bool :=
  decide (a.c ≤ b.c ∧ a.h ≤ b.h ∧ a.d ≤ b.d ∧ a.t ≤ b.t)

private theorem leF_sound {a b : Form} (ok : leF a b = true) (h d t : ℕ) :
    val a h d t ≤ val b h d t := by
  simp [leF] at ok
  unfold val
  gcongr
  · exact ok.1
  · exact ok.2.1
  · exact ok.2.2.1
  · exact ok.2.2.2

private structure Box where
  lo : Form
  hi : Form
  deriving DecidableEq, Inhabited

private def Box.inside (b : Box) (h d t : ℕ) (z : ℤ) : Prop :=
  val b.lo h d t ≤ z ∧ z ≤ val b.hi h d t
private def lit (a b : ℤ) : Box := ⟨constant a,constant b⟩
private def encloses (large small : Box) : Bool := leF large.lo small.lo && leF small.hi large.hi
private def later (b : Box) : Box := ⟨next b.lo,next b.hi⟩
private def addBox (a b : Box) : Box := ⟨plus a.lo b.lo,plus a.hi b.hi⟩
private def subBox (a b : Box) : Box := ⟨plus a.lo (neg b.hi),plus a.hi (neg b.lo)⟩
private theorem enclose {l s : Box} {h d t : ℕ} {x : ℤ} (ok : encloses l s = true)
    (hs : s.inside h d t x) : l.inside h d t x := by
  simp [encloses] at ok
  exact ⟨(leF_sound ok.1 ..).trans hs.1, hs.2.trans (leF_sound ok.2 ..)⟩
private theorem val_next (a : Form) (h d t : ℕ) : val (next a) h d t = val a h d (t+1) := by
  simp [val,next]; ring
private theorem after {b : Box} {h d t : ℕ} {z : ℤ} :
    (later b).inside h d t z ↔ b.inside h d (t+1) z := by simp [Box.inside,later,val_next]

/-- Only the two registers whose ranges depend on a conditional branch need
instruction-specific annotations. Other cell classes have fixed meanings. -/
structure Tag where
  low : ℤ
  high : ℤ
  positiveDiv : Bool := false
  outerCold : Bool := false
  deriving DecidableEq, Inhabited
private def heap : Form := ⟨64,1,0,0⟩
private def ceiling : Form := ⟨64,1,1,0⟩
private def counterMax : Form := ⟨64,1,1,1⟩
private def pointerMax : Form := ⟨128,2,2,1⟩
private def loose : Box := ⟨neg pointerMax,pointerMax⟩
private def slot (g : Tag) (i : ℕ) : Box :=
  if 32 ≤ i ∧ i ≤ 48 then ⟨heap,ceiling⟩ else
  match i with
  | 3 | 5 | 10 => ⟨constant 0,ceiling⟩
  | 7 | 8 | 11 | 13 => ⟨constant 0,counterMax⟩
  | 12 => ⟨constant (if g.positiveDiv then 1 else 0),counterMax⟩
  | 15 | 16 | 18 => lit 0 1
  | 23 => if g.outerCold then loose else lit 0 1
  | 14 => loose
  | 17 => lit g.low g.high
  | 19 => ⟨heap,pointerMax⟩
  | _ => loose

private def getBox (g : Tag) : Operand → Option Box
  | .constant z => some (lit z z)
  | .direct i => if i < 64 then some (slot g i) else none
  | .indirect i => if i = 19 then some (lit 0 1) else none

private def CoreCells (g : Tag) (h d t : ℕ) (m : Memory) : Prop :=
  (∀ i < 64, (slot g i).inside h d t (m i)) ∧
  (∀ i, 64 ≤ i → loose.inside h d t (m i)) ∧
  (∀ i, 64+h ≤ i → 0 ≤ m i ∧ m i ≤ 1)

private theorem get_sound {g : Tag} {h d t : ℕ} {m : Memory} (state : CoreCells g h d t m)
    (a : Operand) (b : Box) (z : ℤ) (hb : getBox g a = some b) (hz : IntRAM.read m a = some z) :
    b.inside h d t z := by
  cases a with
  | constant v =>
    simp [getBox] at hb
    simp [IntRAM.read] at hz
    subst b; subst z; simp [Box.inside,lit,val,constant]
  | direct i =>
    by_cases hi : i<64
    · simp [getBox,hi] at hb
      simp [IntRAM.read] at hz
      subst b; subst z; exact state.1 i hi
    · simp [getBox,hi] at hb
  | indirect i =>
    by_cases hi : i=19
    · subst i
      simp [getBox] at hb; subst b
      have bound := (state.1 19 (by decide)).1
      change val heap h d t ≤ m 19 at bound
      simp [val,heap] at bound
      have hn : 0 ≤ m 19 := by omega
      simp [IntRAM.read,hn] at hz
      subst z
      simpa [Box.inside,lit,val,constant] using state.2.2 ((m 19).toNat) (by omega)
    · simp [getBox,hi] at hb

private def arithmeticBox (g : Tag) (o : Arithmetic) (a b : Operand) : Option Box := do
  let x ← getBox g a
  let y ← getBox g b
  match o with
  | .add => return addBox x y
  | .sub => return subBox x y
  | _ => none

private theorem arithmetic_sound {g h d t m} (state : CoreCells g h d t m)
    {o : Arithmetic} {a b : Operand} {x y z : ℤ} {out : Box}
    (hx : IntRAM.read m a = some x) (hy : IntRAM.read m b = some y) (hz : arithmetic o x y = some z)
    (cert : arithmeticBox g o a b = some out) : out.inside h d t z := by
  cases ax : getBox g a with
  | none => simp [arithmeticBox,ax] at cert
  | some bx =>
    cases ay : getBox g b with
    | none => simp [arithmeticBox,ax,ay] at cert
    | some by' =>
      obtain ⟨xl,xh⟩ := get_sound state a bx x ax hx
      obtain ⟨yl,yh⟩ := get_sound state b by' y ay hy
      cases o <;> simp [arithmeticBox,ax,ay] at cert
      all_goals subst out; simp [arithmetic] at hz; subst z
      all_goals simp only [Box.inside,addBox,subBox,val,plus,neg] at *
      all_goals constructor <;> linarith

private def refineTag (g : Tag) (op : Comparison) (a b : Operand) (taken : Bool) : Tag :=
  match a,b with
  | .direct 17,.constant k =>
    match op,taken with
    | .lt,true | .ge,false => {g with high := min g.high (k-1)}
    | .lt,false | .ge,true => {g with low := max g.low k}
    | _,_ => g
  | .direct 12,.constant 0 =>
    if op == .le && !taken then {g with positiveDiv:=true} else g
  | _,_ => g

private theorem slot_same {a b : Tag} {i : ℕ} (hi : i < 64) (v : i ≠ 17) (j : i ≠ 12) (cold : a.outerCold=b.outerCold) :
    slot a i = slot b i := by interval_cases i <;> first | rfl | contradiction | simp [slot,cold]

private theorem retag {g g' : Tag} {h d t : ℕ} {m : Memory} (hs : CoreCells g h d t m)
    (cold : g.outerCold = g'.outerCold)
    (hv : g'.low ≤ m 17 ∧ m 17 ≤ g'.high)
    (hj : (if g'.positiveDiv then (1 : ℤ) else 0) ≤ m 12) : CoreCells g' h d t m := by
  refine ⟨?_,hs.2⟩
  intro i hi
  by_cases isV : i = 17
  · subst i; simpa [slot,Box.inside,lit,constant,val] using hv
  by_cases isJ : i = 12
  · subst i
    exact ⟨by simpa [slot,val,constant] using hj, (hs.1 12 (by decide)).2⟩
  rw [slot_same (a:=g') (b:=g) hi isV isJ cold.symm]; exact hs.1 i hi

private theorem branch_refines {g h d t m} (hs : CoreCells g h d t m)
    {a b : Operand} {x y : ℤ} (op : Comparison)
    (ha : IntRAM.read m a = some x) (hb : IntRAM.read m b = some y) :
    CoreCells (refineTag g op a b (comparison op x y)) h d t m := by
  have hv : g.low ≤ m 17 ∧ m 17 ≤ g.high := by simpa [slot,Box.inside,val,lit,constant] using hs.1 17 (by decide)
  have hj : (if g.positiveDiv then (1 : ℤ) else 0) ≤ m 12 := by simpa [slot,Box.inside,val,constant] using (hs.1 12 (by decide)).1
  cases a with
  | constant _ | indirect _ => exact hs
  | direct i =>
    simp only [IntRAM.read,Option.some.injEq] at ha
    cases b with
    | direct _ | indirect _ => simpa [refineTag] using hs
    | constant k =>
      simp only [IntRAM.read,Option.some.injEq] at hb
      subst y
      by_cases v : i = 17
      · subst i; subst x
        cases op <;> simp only [refineTag,comparison]
        all_goals first | exact hs | split <;> apply retag hs <;> first | rfl | exact hj | (simp_all; omega) | simp_all
        all_goals omega
      by_cases j : i=12
      · subst i; subst x
        by_cases zero : k=0
        · subst k; cases op <;> simp [refineTag,comparison]
          all_goals first | exact hs | split <;> first | exact hs | apply retag hs <;> first | rfl | exact hv | (simp_all; omega)
        · simpa [refineTag,zero] using hs
      · simpa [refineTag,v,j] using hs

private def goodSlots (g out : Tag) (write : Option (ℕ × Box)) : Bool :=
  (List.range 64).all fun i =>
    let b := match write with
    | some (k,x) => if i=k then x else slot g i
    | none => slot g i
    encloses (later (slot out i)) b

private theorem slot_check {g out : Tag} {write : Option (ℕ × Box)}
    (ok : goodSlots g out write = true) (i : ℕ) (hi : i < 64) :
    encloses (later (slot out i)) (match write with
      | some (k,x) => if i=k then x else slot g i
      | none => slot g i) = true := by
  cases write <;> exact List.all_eq_true.mp ok _ (List.mem_range.mpr hi)

private theorem outside_later {h d t z} (bound : loose.inside h d t z) :
    loose.inside h d (t+1) z := after.mp (enclose (by decide : encloses (later loose) loose=true) bound)

private theorem advance {g out h d t m} (hs : CoreCells g h d t m)
    (ok : goodSlots g out none=true) : CoreCells out h d (t+1) m := by
  exact ⟨fun i hi => after.mp (enclose (slot_check ok i hi) (hs.1 i hi)),
         fun i hi => outside_later (hs.2.1 i hi),hs.2.2⟩

private def writes (g out : Tag) (dest : Destination) (b : Box) : Bool :=
  match dest with
  | .direct i => decide (i<64) && goodSlots g out (some (i,b))
  | .indirect i => decide (i=19) && encloses (lit 0 1) b && goodSlots g out none

private theorem update_sound {g out h d t m} (hs : CoreCells g h d t m)
    {dest : Destination} {b : Box} {k : ℕ} {z : ℤ}
    (cert : writes g out dest b=true) (where' : address m dest=some k) (hz : b.inside h d t z) :
    CoreCells out h d (t+1) (Function.update m k z) := by
  cases dest with
  | direct i =>
    simp [address] at where'; subst k
    simp [writes] at cert
    refine ⟨?_,?_,?_⟩
    · intro k hk
      have p := slot_check cert.2 k hk
      by_cases e : k=i
      · subst k; simpa using after.mp (enclose (by simpa using p) hz)
      · rw [Function.update_of_ne e]
        exact after.mp (enclose (by simpa [e] using p) (hs.1 k hk))
    · intro k hk; rw [Function.update_of_ne (by omega : k≠i)]
      exact outside_later (hs.2.1 k hk)
    · intro k hk; rw [Function.update_of_ne (by omega : k≠i)]; exact hs.2.2 k hk
  | indirect i =>
    simp [writes] at cert
    obtain ⟨⟨rfl,hbit⟩,slots⟩ := cert
    have hl := (hs.1 19 (by decide)).1
    change val heap h d t ≤ m 19 at hl
    simp [val,heap] at hl
    simp [address,show 0 ≤ m 19 by omega] at where'
    have hk : 64+h ≤ k := by omega
    have small := enclose hbit hz
    have e : 0 ≤ z ∧ z ≤ 1 := by simpa [Box.inside,lit,constant,val] using small
    have laterState := advance hs slots
    refine ⟨?_,?_,?_⟩
    · intro i hi; rw [Function.update_of_ne (by omega : i≠k)]; exact laterState.1 i hi
    · intro i hi
      by_cases eq : i=k
      · subst i; rw [Function.update_self]
        simp only [Box.inside,loose,val,neg,pointerMax,Nat.cast_add,Nat.cast_one]
        omega
      · rw [Function.update_of_ne eq]; exact laterState.2.1 i hi
    · intro i hi
      by_cases eq : i=k
      · simpa [eq] using e
      · rw [Function.update_of_ne eq]; exact laterState.2.2 i hi

private def acceptsInstr (g : Tag) (tn : ℕ → Tag) (pc : ℕ) : Instruction → Bool
  | .halt => true
  | .arithmetic op a b dest =>
    match arithmeticBox g op a b with
    | some bx => writes g (tn (pc+1)) dest bx
    | none => false
  | .branch op a b dst =>
    goodSlots (refineTag g op a b true) (tn dst) none &&
      goodSlots (refineTag g op a b false) (tn (pc+1)) none

private theorem step_bound {P : Program} {tn : ℕ → Tag} {s u : State} {h d t : ℕ}
    (hs : CoreCells (tn s.pc) h d t s.memory)
    (ok : acceptsInstr (tn s.pc) tn s.pc (P.getD s.pc .halt)=true)
    (hr : step P s=some u) : CoreCells (tn u.pc) h d (t+1) u.memory := by
  unfold step at hr
  cases e : P.getD s.pc .halt with
  | halt => rw [e] at hr; contradiction
  | branch op a b dest =>
    rw [e] at ok
    simp only [acceptsInstr,Bool.and_eq_true] at ok
    cases ha : IntRAM.read s.memory a with
    | none => rw [e] at hr; simp [ha] at hr
    | some x =>
      cases hb : IntRAM.read s.memory b with
      | none => rw [e] at hr; simp [ha,hb] at hr
      | some y =>
        have ref := branch_refines hs op ha hb
        rw [e] at hr
        cases hc : comparison op x y <;> simp [ha,hb,hc] at hr <;> subst u
        · rw [hc] at ref; exact advance ref ok.2
        · rw [hc] at ref; exact advance ref ok.1
  | arithmetic op a b dest =>
    rw [e] at ok
    cases ax : arithmeticBox (tn s.pc) op a b with
    | none => simp [acceptsInstr,e,ax] at ok
    | some bx =>
      have k : writes (tn s.pc) (tn (s.pc+1)) dest bx=true := by simpa [acceptsInstr,e,ax] using ok
      cases ha : IntRAM.read s.memory a with
      | none => rw [e] at hr; simp [ha] at hr
      | some x =>
        cases hb : IntRAM.read s.memory b with
        | none => rw [e] at hr; simp [ha,hb] at hr
        | some y =>
          cases hz : arithmetic op x y with
          | none => rw [e] at hr; simp [ha,hb,hz] at hr
          | some z =>
            cases hd : address s.memory dest with
            | none => rw [e] at hr; simp [ha,hb,hz,hd] at hr
            | some index =>
              rw [e] at hr; simp [ha,hb,hz,hd] at hr; subst u
              exact update_sound hs k hd (arithmetic_sound hs ha hb hz ax)
private def detTag (i : ℕ) : Tag :=
  (if i < 441 then (if i < 276 then (if i < 193 then (if i < 152 then (if i < 149 then (if i < 121 then ⟨(-2),3,false,true⟩ else ⟨(-2),3,false,false⟩) else (if i < 150 then ⟨(0),2,false,false⟩ else ⟨(0),3,false,false⟩)) else (if i < 158 then (if i < 153 then ⟨(2),3,false,false⟩ else ⟨(0),1,false,false⟩) else (if i < 192 then ⟨(-2),3,false,false⟩ else ⟨(-2),3,true,false⟩))) else (if i < 229 then (if i < 226 then (if i < 225 then ⟨(-2),3,false,false⟩ else ⟨(-1),1,false,false⟩) else (if i < 228 then ⟨(-2),1,false,false⟩ else ⟨(-2),-1,false,false⟩)) else (if i < 272 then (if i < 234 then ⟨(0),1,false,false⟩ else ⟨(-2),3,false,false⟩) else (if i < 273 then ⟨(0),2,false,false⟩ else (if i < 275 then ⟨(0),3,false,false⟩ else ⟨(2),3,false,false⟩))))) else (if i < 370 then (if i < 348 then (if i < 315 then (if i < 281 then ⟨(0),1,false,false⟩ else ⟨(-2),3,false,false⟩) else (if i < 316 then ⟨(-2),3,true,false⟩ else ⟨(-2),3,false,false⟩)) else (if i < 351 then (if i < 349 then ⟨(-1),1,false,false⟩ else ⟨(-2),1,false,false⟩) else (if i < 352 then ⟨(-2),-1,false,false⟩ else (if i < 357 then ⟨(0),1,false,false⟩ else ⟨(-2),3,false,false⟩)))) else (if i < 400 then (if i < 397 then (if i < 388 then ⟨(-2),3,false,true⟩ else ⟨(-2),3,false,false⟩) else (if i < 398 then ⟨(0),2,false,false⟩ else ⟨(0),3,false,false⟩)) else (if i < 406 then (if i < 401 then ⟨(2),3,false,false⟩ else ⟨(0),1,false,false⟩) else (if i < 418 then ⟨(-2),3,false,false⟩ else (if i < 440 then ⟨(-2),3,false,true⟩ else ⟨(-2),3,true,true⟩)))))) else (if i < 664 then (if i < 574 then (if i < 476 then (if i < 473 then (if i < 443 then ⟨(-2),3,false,true⟩ else ⟨(-2),3,false,false⟩) else (if i < 474 then ⟨(-1),1,false,false⟩ else ⟨(-2),1,false,false⟩)) else (if i < 482 then (if i < 477 then ⟨(-2),-1,false,false⟩ else ⟨(0),1,false,false⟩) else (if i < 485 then ⟨(-2),3,false,false⟩ else (if i < 565 then ⟨(-2),3,false,true⟩ else ⟨(-2),3,false,false⟩)))) else (if i < 583 then (if i < 577 then (if i < 575 then ⟨(0),2,false,false⟩ else ⟨(0),3,false,false⟩) else (if i < 578 then ⟨(2),3,false,false⟩ else ⟨(0),1,false,false⟩)) else (if i < 631 then (if i < 595 then ⟨(-2),3,false,false⟩ else ⟨(-2),3,false,true⟩) else (if i < 632 then ⟨(-2),3,true,true⟩ else (if i < 634 then ⟨(-2),3,false,true⟩ else ⟨(-2),3,false,false⟩))))) else (if i < 722 then (if i < 673 then (if i < 667 then (if i < 665 then ⟨(-1),1,false,false⟩ else ⟨(-2),1,false,false⟩) else (if i < 668 then ⟨(-2),-1,false,false⟩ else ⟨(0),1,false,false⟩)) else (if i < 710 then (if i < 676 then ⟨(-2),3,false,false⟩ else ⟨(-2),3,false,true⟩) else (if i < 719 then ⟨(-2),3,false,false⟩ else (if i < 720 then ⟨(0),2,false,false⟩ else ⟨(0),3,false,false⟩)))) else (if i < 756 then (if i < 728 then (if i < 723 then ⟨(2),3,false,false⟩ else ⟨(0),1,false,false⟩) else (if i < 740 then ⟨(-2),3,false,false⟩ else ⟨(-2),3,false,true⟩)) else (if i < 759 then (if i < 757 then ⟨(0),2,false,true⟩ else ⟨(0),3,false,true⟩) else (if i < 760 then ⟨(2),3,false,true⟩ else (if i < 765 then ⟨(0),1,false,true⟩ else ⟨(-2),3,false,true⟩)))))))
private def randTag (i : ℕ) : Tag :=
  (if i < 461 then (if i < 296 then (if i < 213 then (if i < 172 then (if i < 169 then (if i < 141 then ⟨(-2),3,false,true⟩ else ⟨(-2),3,false,false⟩) else (if i < 170 then ⟨(0),2,false,false⟩ else ⟨(0),3,false,false⟩)) else (if i < 178 then (if i < 173 then ⟨(2),3,false,false⟩ else ⟨(0),1,false,false⟩) else (if i < 212 then ⟨(-2),3,false,false⟩ else ⟨(-2),3,true,false⟩))) else (if i < 249 then (if i < 246 then (if i < 245 then ⟨(-2),3,false,false⟩ else ⟨(-1),1,false,false⟩) else (if i < 248 then ⟨(-2),1,false,false⟩ else ⟨(-2),-1,false,false⟩)) else (if i < 292 then (if i < 254 then ⟨(0),1,false,false⟩ else ⟨(-2),3,false,false⟩) else (if i < 293 then ⟨(0),2,false,false⟩ else (if i < 295 then ⟨(0),3,false,false⟩ else ⟨(2),3,false,false⟩))))) else (if i < 390 then (if i < 368 then (if i < 335 then (if i < 301 then ⟨(0),1,false,false⟩ else ⟨(-2),3,false,false⟩) else (if i < 336 then ⟨(-2),3,true,false⟩ else ⟨(-2),3,false,false⟩)) else (if i < 371 then (if i < 369 then ⟨(-1),1,false,false⟩ else ⟨(-2),1,false,false⟩) else (if i < 372 then ⟨(-2),-1,false,false⟩ else (if i < 377 then ⟨(0),1,false,false⟩ else ⟨(-2),3,false,false⟩)))) else (if i < 420 then (if i < 417 then (if i < 408 then ⟨(-2),3,false,true⟩ else ⟨(-2),3,false,false⟩) else (if i < 418 then ⟨(0),2,false,false⟩ else ⟨(0),3,false,false⟩)) else (if i < 426 then (if i < 421 then ⟨(2),3,false,false⟩ else ⟨(0),1,false,false⟩) else (if i < 438 then ⟨(-2),3,false,false⟩ else (if i < 460 then ⟨(-2),3,false,true⟩ else ⟨(-2),3,true,true⟩)))))) else (if i < 679 then (if i < 589 then (if i < 496 then (if i < 493 then (if i < 463 then ⟨(-2),3,false,true⟩ else ⟨(-2),3,false,false⟩) else (if i < 494 then ⟨(-1),1,false,false⟩ else ⟨(-2),1,false,false⟩)) else (if i < 502 then (if i < 497 then ⟨(-2),-1,false,false⟩ else ⟨(0),1,false,false⟩) else (if i < 505 then ⟨(-2),3,false,false⟩ else (if i < 580 then ⟨(-2),3,false,true⟩ else ⟨(-2),3,false,false⟩)))) else (if i < 598 then (if i < 592 then (if i < 590 then ⟨(0),2,false,false⟩ else ⟨(0),3,false,false⟩) else (if i < 593 then ⟨(2),3,false,false⟩ else ⟨(0),1,false,false⟩)) else (if i < 646 then (if i < 610 then ⟨(-2),3,false,false⟩ else ⟨(-2),3,false,true⟩) else (if i < 647 then ⟨(-2),3,true,true⟩ else (if i < 649 then ⟨(-2),3,false,true⟩ else ⟨(-2),3,false,false⟩))))) else (if i < 737 then (if i < 688 then (if i < 682 then (if i < 680 then ⟨(-1),1,false,false⟩ else ⟨(-2),1,false,false⟩) else (if i < 683 then ⟨(-2),-1,false,false⟩ else ⟨(0),1,false,false⟩)) else (if i < 725 then (if i < 691 then ⟨(-2),3,false,false⟩ else ⟨(-2),3,false,true⟩) else (if i < 734 then ⟨(-2),3,false,false⟩ else (if i < 735 then ⟨(0),2,false,false⟩ else ⟨(0),3,false,false⟩)))) else (if i < 771 then (if i < 743 then (if i < 738 then ⟨(2),3,false,false⟩ else ⟨(0),1,false,false⟩) else (if i < 755 then ⟨(-2),3,false,false⟩ else ⟨(-2),3,false,true⟩)) else (if i < 774 then (if i < 772 then ⟨(0),2,false,true⟩ else ⟨(0),3,false,true⟩) else (if i < 775 then ⟨(2),3,false,true⟩ else (if i < 780 then ⟨(0),1,false,true⟩ else ⟨(-2),3,false,true⟩)))))))
private def detOK (pc : ℕ) : Bool :=
  acceptsInstr (detTag pc) detTag pc (attemptProgram.getD pc .halt)
private def randOK (pc : ℕ) : Bool :=
  match randomizedProgram.getD pc (.deterministic .halt) with
  | .deterministic op => acceptsInstr (randTag pc) randTag pc op
  | .bit dest => writes (randTag pc) (randTag (pc+1)) dest (lit 0 1)
  | .oracle .. => false

private def window (check : ℕ → Bool) (start len : ℕ) : Bool :=
  (List.range len).all fun i => check (start+i)

private theorem window_ok {check : ℕ → Bool} {start len pc : ℕ}
    (ok : window check start len = true) (low : start ≤ pc) (high : pc < start+len) :
    check pc = true := by
  have h := List.all_eq_true.mp ok (pc-start) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le low] using h

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem detWindow101 : window detOK 101 32=true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem detWindow133 : window detOK 133 32=true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem detWindow165 : window detOK 165 32=true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem detWindow197 : window detOK 197 32=true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem detWindow229 : window detOK 229 32=true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem detWindow261 : window detOK 261 32=true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem detWindow293 : window detOK 293 32=true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem detWindow325 : window detOK 325 32=true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem detWindow357 : window detOK 357 32=true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem detWindow389 : window detOK 389 32=true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem detWindow421 : window detOK 421 32=true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem detWindow453 : window detOK 453 32=true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem detWindow485 : window detOK 485 32=true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem detWindow517 : window detOK 517 32=true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem detWindow549 : window detOK 549 32=true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem detWindow581 : window detOK 581 32=true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem detWindow613 : window detOK 613 32=true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem detWindow645 : window detOK 645 32=true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem detWindow677 : window detOK 677 32=true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem detWindow709 : window detOK 709 32=true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem detWindow741 : window detOK 741 32=true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem detWindow773 : window detOK 773 10=true := by decide

private theorem detValid (pc : ℕ) (lo : 101 ≤ pc) (hi : pc < 783) : detOK pc=true := by
  by_cases h101 : pc < 133
  · exact window_ok detWindow101 (by omega) h101
  by_cases h133 : pc < 165
  · exact window_ok detWindow133 (by omega) h133
  by_cases h165 : pc < 197
  · exact window_ok detWindow165 (by omega) h165
  by_cases h197 : pc < 229
  · exact window_ok detWindow197 (by omega) h197
  by_cases h229 : pc < 261
  · exact window_ok detWindow229 (by omega) h229
  by_cases h261 : pc < 293
  · exact window_ok detWindow261 (by omega) h261
  by_cases h293 : pc < 325
  · exact window_ok detWindow293 (by omega) h293
  by_cases h325 : pc < 357
  · exact window_ok detWindow325 (by omega) h325
  by_cases h357 : pc < 389
  · exact window_ok detWindow357 (by omega) h357
  by_cases h389 : pc < 421
  · exact window_ok detWindow389 (by omega) h389
  by_cases h421 : pc < 453
  · exact window_ok detWindow421 (by omega) h421
  by_cases h453 : pc < 485
  · exact window_ok detWindow453 (by omega) h453
  by_cases h485 : pc < 517
  · exact window_ok detWindow485 (by omega) h485
  by_cases h517 : pc < 549
  · exact window_ok detWindow517 (by omega) h517
  by_cases h549 : pc < 581
  · exact window_ok detWindow549 (by omega) h549
  by_cases h581 : pc < 613
  · exact window_ok detWindow581 (by omega) h581
  by_cases h613 : pc < 645
  · exact window_ok detWindow613 (by omega) h613
  by_cases h645 : pc < 677
  · exact window_ok detWindow645 (by omega) h645
  by_cases h677 : pc < 709
  · exact window_ok detWindow677 (by omega) h677
  by_cases h709 : pc < 741
  · exact window_ok detWindow709 (by omega) h709
  by_cases h741 : pc < 773
  · exact window_ok detWindow741 (by omega) h741
  by_cases h773 : pc < 783
  · exact window_ok detWindow773 (by omega) h773
  omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem randWindow89 : window randOK 89 32=true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem randWindow121 : window randOK 121 32=true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem randWindow153 : window randOK 153 32=true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem randWindow185 : window randOK 185 32=true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem randWindow217 : window randOK 217 32=true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem randWindow249 : window randOK 249 32=true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem randWindow281 : window randOK 281 32=true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem randWindow313 : window randOK 313 32=true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem randWindow345 : window randOK 345 32=true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem randWindow377 : window randOK 377 32=true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem randWindow409 : window randOK 409 32=true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem randWindow441 : window randOK 441 32=true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem randWindow473 : window randOK 473 32=true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem randWindow505 : window randOK 505 32=true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem randWindow537 : window randOK 537 32=true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem randWindow569 : window randOK 569 32=true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem randWindow601 : window randOK 601 32=true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem randWindow633 : window randOK 633 32=true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem randWindow665 : window randOK 665 32=true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem randWindow697 : window randOK 697 32=true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem randWindow729 : window randOK 729 32=true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem randWindow761 : window randOK 761 32=true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
private theorem randWindow793 : window randOK 793 5=true := by decide

private theorem randValid (pc : ℕ) (lo : 89 ≤ pc) (hi : pc < 798) : randOK pc=true := by
  by_cases h89 : pc < 121
  · exact window_ok randWindow89 (by omega) h89
  by_cases h121 : pc < 153
  · exact window_ok randWindow121 (by omega) h121
  by_cases h153 : pc < 185
  · exact window_ok randWindow153 (by omega) h153
  by_cases h185 : pc < 217
  · exact window_ok randWindow185 (by omega) h185
  by_cases h217 : pc < 249
  · exact window_ok randWindow217 (by omega) h217
  by_cases h249 : pc < 281
  · exact window_ok randWindow249 (by omega) h249
  by_cases h281 : pc < 313
  · exact window_ok randWindow281 (by omega) h281
  by_cases h313 : pc < 345
  · exact window_ok randWindow313 (by omega) h313
  by_cases h345 : pc < 377
  · exact window_ok randWindow345 (by omega) h345
  by_cases h377 : pc < 409
  · exact window_ok randWindow377 (by omega) h377
  by_cases h409 : pc < 441
  · exact window_ok randWindow409 (by omega) h409
  by_cases h441 : pc < 473
  · exact window_ok randWindow441 (by omega) h441
  by_cases h473 : pc < 505
  · exact window_ok randWindow473 (by omega) h473
  by_cases h505 : pc < 537
  · exact window_ok randWindow505 (by omega) h505
  by_cases h537 : pc < 569
  · exact window_ok randWindow537 (by omega) h537
  by_cases h569 : pc < 601
  · exact window_ok randWindow569 (by omega) h569
  by_cases h601 : pc < 633
  · exact window_ok randWindow601 (by omega) h601
  by_cases h633 : pc < 665
  · exact window_ok randWindow633 (by omega) h633
  by_cases h665 : pc < 697
  · exact window_ok randWindow665 (by omega) h665
  by_cases h697 : pc < 729
  · exact window_ok randWindow697 (by omega) h697
  by_cases h729 : pc < 761
  · exact window_ok randWindow729 (by omega) h729
  by_cases h761 : pc < 793
  · exact window_ok randWindow761 (by omega) h761
  by_cases h793 : pc < 798
  · exact window_ok randWindow793 (by omega) h793
  omega
private theorem det_limits (i : ℕ) : -2 ≤ (detTag i).low ∧ (detTag i).high ≤ 3 := by
  unfold detTag; repeat' split <;> try decide
private theorem rand_limits (i : ℕ) : -2 ≤ (randTag i).low ∧ (randTag i).high ≤ 3 := by
  unfold randTag; repeat' split <;> try decide

private theorem all_cells {g h d t m} (cs : CoreCells g h d t m)
    (range : -2 ≤ g.low ∧ g.high ≤ 3) (i : ℕ) :
    (m i).natAbs ≤ 2*(64+h+d)+t := by
  have bounds : ∀ z : ℤ, -(2*((64:ℤ)+h+d)+t) ≤ z → z ≤ 2*((64:ℤ)+h+d)+t →
      z.natAbs ≤ 2*(64+h+d)+t := by intro z a b; omega
  apply bounds
  all_goals
    by_cases low : i < 64
    · have ⟨a,b⟩ := cs.1 i low
      interval_cases i <;> simp [slot,Box.inside,loose,lit,neg,heap,constant,ceiling,counterMax,pointerMax,val] at a b
      all_goals first | omega | (cases cold : g.outerCold <;> simp [cold] at a b <;> omega)
    · obtain ⟨a,b⟩ := cs.2.1 i (by omega)
      simp only [loose,neg,pointerMax,val] at a b
      omega

private theorem outputBase_high {g h d t m} (cs : CoreCells g h d t m) :
    64 ≤ m outputBase := by
  have := (cs.1 48 (by decide)).1
  change 64 ≤ m 48
  change val heap h d t ≤ m 48 at this
  simp [heap,val] at this
  omega

private def instrFlow (start stop pc : ℕ) : Instruction → Bool
  | .halt => true
  | .branch _ _ _ target => decide (start ≤ target ∧ target ≤ stop ∧ start ≤ pc+1 ∧ pc+1 ≤ stop)
  | .arithmetic .. => decide (start ≤ pc+1 ∧ pc+1 ≤ stop)

private theorem flowStep {P : Program} {lo hi : ℕ} {s v : State}
    (ok : instrFlow lo hi s.pc (P.getD s.pc .halt)=true) (rs : step P s=some v) :
    lo ≤ v.pc ∧ v.pc ≤ hi := by
  unfold step at rs
  cases e : P.getD s.pc .halt with
  | halt => rw [e] at rs; contradiction
  | branch op a b dest =>
    rw [e] at ok rs
    simp [instrFlow] at ok
    cases h : IntRAM.read s.memory a <;> cases k : IntRAM.read s.memory b <;> simp [h,k] at rs
    subst v; split <;> exact ⟨by dsimp; omega,by dsimp; omega⟩
  | arithmetic op a b dest =>
    rw [e] at ok rs
    simp [instrFlow] at ok
    cases h : IntRAM.read s.memory a <;> cases k : IntRAM.read s.memory b <;> simp [h,k] at rs
    rename_i x y
    cases z : arithmetic op x y <;> simp [z] at rs
    cases q : address s.memory dest <;> simp [q] at rs
    subst v; exact ok

private def detFlowCheck (pc : ℕ) : Bool := instrFlow 101 783 pc (attemptProgram.getD pc .halt)
private def randFlowCheck (pc : ℕ) : Bool :=
  match randomizedProgram.getD pc (.deterministic .halt) with
  | .deterministic i => instrFlow 89 798 pc i
  | .bit .. => decide (89 ≤ pc+1 ∧ pc+1 ≤ 798)
  | .oracle .. => false

set_option maxRecDepth 16000 in
private theorem detFlow101 : window detFlowCheck 101 96=true := by decide

set_option maxRecDepth 16000 in
private theorem detFlow197 : window detFlowCheck 197 96=true := by decide

set_option maxRecDepth 16000 in
private theorem detFlow293 : window detFlowCheck 293 96=true := by decide

set_option maxRecDepth 16000 in
private theorem detFlow389 : window detFlowCheck 389 96=true := by decide

set_option maxRecDepth 16000 in
private theorem detFlow485 : window detFlowCheck 485 96=true := by decide

set_option maxRecDepth 16000 in
private theorem detFlow581 : window detFlowCheck 581 96=true := by decide

set_option maxRecDepth 16000 in
private theorem detFlow677 : window detFlowCheck 677 96=true := by decide

set_option maxRecDepth 16000 in
private theorem detFlow773 : window detFlowCheck 773 10=true := by decide

private theorem detFlow (pc : ℕ) (lo : 101 ≤ pc) (hi : pc < 783) : detFlowCheck pc = true := by
  by_cases h101 : pc < 197
  · exact window_ok detFlow101 (by omega) h101
  by_cases h197 : pc < 293
  · exact window_ok detFlow197 (by omega) h197
  by_cases h293 : pc < 389
  · exact window_ok detFlow293 (by omega) h293
  by_cases h389 : pc < 485
  · exact window_ok detFlow389 (by omega) h389
  by_cases h485 : pc < 581
  · exact window_ok detFlow485 (by omega) h485
  by_cases h581 : pc < 677
  · exact window_ok detFlow581 (by omega) h581
  by_cases h677 : pc < 773
  · exact window_ok detFlow677 (by omega) h677
  by_cases h773 : pc < 783
  · exact window_ok detFlow773 (by omega) h773
  omega

set_option maxRecDepth 16000 in
private theorem randFlow89 : window randFlowCheck 89 96=true := by decide

set_option maxRecDepth 16000 in
private theorem randFlow185 : window randFlowCheck 185 96=true := by decide

set_option maxRecDepth 16000 in
private theorem randFlow281 : window randFlowCheck 281 96=true := by decide

set_option maxRecDepth 16000 in
private theorem randFlow377 : window randFlowCheck 377 96=true := by decide

set_option maxRecDepth 16000 in
private theorem randFlow473 : window randFlowCheck 473 96=true := by decide

set_option maxRecDepth 16000 in
private theorem randFlow569 : window randFlowCheck 569 96=true := by decide

set_option maxRecDepth 16000 in
private theorem randFlow665 : window randFlowCheck 665 96=true := by decide

set_option maxRecDepth 16000 in
private theorem randFlow761 : window randFlowCheck 761 37=true := by decide

private theorem randFlow (pc : ℕ) (lo : 89 ≤ pc) (hi : pc < 798) : randFlowCheck pc = true := by
  by_cases h89 : pc < 185
  · exact window_ok randFlow89 (by omega) h89
  by_cases h185 : pc < 281
  · exact window_ok randFlow185 (by omega) h185
  by_cases h281 : pc < 377
  · exact window_ok randFlow281 (by omega) h281
  by_cases h377 : pc < 473
  · exact window_ok randFlow377 (by omega) h377
  by_cases h473 : pc < 569
  · exact window_ok randFlow473 (by omega) h473
  by_cases h569 : pc < 665
  · exact window_ok randFlow569 (by omega) h569
  by_cases h665 : pc < 761
  · exact window_ok randFlow665 (by omega) h665
  by_cases h761 : pc < 798
  · exact window_ok randFlow761 (by omega) h761
  omega
open Multiplication

/-- The metadata and limb bounds guaranteed by initialization instantiate the
abstract register intervals at both real core-entry PCs. The reference time
may be local to the core or absolute. -/
private theorem core_from_setup (s w t : ℕ) (m : Memory)
    (regs : registers s m) (scratch : SetupWords.entryScratch s m)
    (data : SetupWords.safeData s m) (counts : SetupWords.entryCounters s m)
    (lanes : 0 ≤ m lane ∧ m lane ≤ (s:ℤ)) (wid : m width=(w:ℤ))
    (room : w ≤ s) (lim : m roundLimit=((s+1:ℕ):ℤ)) :
    CoreCells ⟨-2,3,false,true⟩ (236+s) (16*s) t m := by
  obtain ⟨xD,yD,vD,cD,ptrLo,ptrHi,all⟩ := scratch
  have looseAt (i : ℕ) : loose.inside (236+s) (16*s) t (m i) := by
    have h := all i
    dsimp [Box.inside,loose,pointerMax,neg,val]
    omega
  have bankAt (i : ℕ) (l : 32 ≤ i) (u : i ≤ 48) :
      (⟨heap,ceiling⟩:Box).inside (236+s) (16*s) t (m i) := by
    rw [regs.2 _ l u]
    have lower := Nat.mul_le_mul_right s (show 1 ≤ i-31 by omega)
    have upper := Nat.mul_le_mul_right s (show i-31 ≤ 17 by omega)
    dsimp [addressOf,Box.inside,heap,ceiling,val]
    push_cast
    omega
  have ptrAt : (⟨heap,pointerMax⟩:Box).inside (236+s) (16*s) t (m ptr) := by
    dsimp [Box.inside,heap,pointerMax,val]
    omega
  have limitAt {v : ℤ} (h : 0 ≤ v ∧ v ≤ (s:ℤ)+1) :
      (⟨constant 0,ceiling⟩:Box).inside (236+s) (16*s) t v := by
    dsimp [Box.inside,constant,ceiling,val]
    omega
  have countAt {v : ℤ} (h : 0 ≤ v ∧ v ≤ (s:ℤ)+3) :
      (⟨constant 0,counterMax⟩:Box).inside (236+s) (16*s) t v := by
    dsimp [Box.inside,constant,counterMax,val]
    omega
  have digitAt {v : ℤ} (h : v=0 ∨ v=1) : (lit 0 1).inside (236+s) (16*s) t v := by
    rcases h with rfl|rfl <;> norm_num [Box.inside,lit,constant,val]
  have valueAt : (lit (-2) 3).inside (236+s) (16*s) t (m value) := by
    rcases vD with h|h <;> rw [h] <;> norm_num [Box.inside,lit,constant,val]
  have H3 : (slot ⟨-2,3,false,true⟩ 3).inside (236+s) (16*s) t (m width) := limitAt (by rw [wid];omega)
  have H5 : (slot ⟨-2,3,false,true⟩ 5).inside (236+s) (16*s) t (m span) := limitAt (by rw [regs.1];omega)
  have H10 : (slot ⟨-2,3,false,true⟩ 10).inside (236+s) (16*s) t (m roundLimit) := limitAt (by rw [lim];omega)
  have cn (k : ℕ) (choice : k=exponentIndex ∨ k=iteration ∨ k=productIndex ∨ k=divisionIndex) :
      (⟨constant 0,counterMax⟩:Box).inside (236+s) (16*s) t (m k) := by
    apply countAt
    have h := counts k choice
    exact ⟨h.1,by exact_mod_cast h.2⟩
  refine ⟨?_,fun i _ => looseAt i,?_⟩
  · intro i low
    by_cases inBank : 32 ≤ i ∧ i ≤ 48
    · simpa only [slot,if_pos inBank] using bankAt i inBank.1 inBank.2
    · interval_cases i <;> first
       | exact looseAt _
       | exact H3 | exact H5 | exact H10
       | exact cn _ (by decide)
       | exact countAt (by omega : 0 ≤ m lane ∧ m lane ≤ (s:ℤ)+3)
       | exact digitAt xD | exact digitAt yD | exact digitAt cD
       | exact valueAt | exact ptrAt | exact False.elim (inBank (by decide))
  · intro i hi
    have hi' : addressOf s modulus ≤ i := by
      change 300+(32-31)*s ≤ i
      omega
    rcases data.2.2 i hi' with d|d <;> omega
/-- The deterministic and randomized entry addresses use exactly the common
initialized register class, including the initially unassigned outer digit. -/
private theorem entry_tags :
    detTag 101=⟨-2,3,false,true⟩ ∧ randTag 89=⟨-2,3,false,true⟩ := by
  constructor <;> rfl
private theorem physical_prefix {P : Program} {s f : State} {t : ℕ}
    (all : run P s t=some f) (e : ℕ) (le : e ≤ t) : ∃ u, run P s e=some u := by
  cases earlier : run P s e with
  | some u => exact ⟨u,rfl⟩
  | none =>
    have dead (j : ℕ) : run P s (e+j)=none := by
      induction j with
      | zero => simpa using earlier
      | succ j ih => rw [Nat.add_succ,run,ih];rfl
    have atEnd := dead (t-e)
    rw [Nat.add_sub_of_le le,all] at atEnd
    contradiction

/-- A deterministic projected prefix reaching its specified endpoint visits
only one state at each earlier random-machine horizon, with the exact clock. -/
private theorem physical_prefix_store (P : RandomIntRAM.Program) (input : List ℤ) (k cap : ℕ) (f : State)
    (last : run (RandomIntRAM.deterministicCode P) ⟨0,inputMemory input⟩ k=some f)
    (bound : ∀ e ≤ k, ∀ u, run (RandomIntRAM.deterministicCode P) ⟨0,inputMemory input⟩ e=some u →
      ∀ i, (u.memory i).natAbs ≤ cap) :
    ∀ e ≤ k, ∀ v ∈ (RandomIntRAM.run P RandomIntRAM.noOracles input e).support,
      v.time=e ∧ ∀ i, (v.core.memory i).natAbs ≤ cap := by
  intro e he v hv
  obtain ⟨u,atE⟩ := physical_prefix last e he
  have segment := Timing.runSegment_of_projection P _ _ 0 e atE
  have pr : RandomIntRAM.run P RandomIntRAM.noOracles input e = PMF.pure ⟨u,.running,e⟩ := by
    have h := RandomIntRAM.run_add_segment P input 0 e
    simpa only [Nat.zero_add,RandomIntRAM.run,PMF.pure_bind,RandomIntRAM.initial] using h.trans (by
      simpa only [RandomIntRAM.run,PMF.pure_bind,RandomIntRAM.initial,Nat.zero_add] using segment)
  rw [pr] at hv
  have eq : v=⟨u,.running,e⟩ := by simpa using hv
  subst v
  exact ⟨rfl,bound e he u atE⟩

/-- From the actual two-integer input the setup reaches PC 101 with the
certified register intervals. The bound covers every initialization step. -/
private theorem deterministic_ready_prefix (p g : ℕ) (hp : 0<p) (hg : g ≤ p) :
    let w := (binaryDigits p).length
    let s := 2*w+2
    let input : List ℤ := [(p:ℤ),(g:ℤ)]
    w ≤ (serialize input).length ∧ ∃ ticks m,
      run attemptProgram ⟨0,inputMemory input⟩ ticks=some ⟨101,m⟩ ∧
      (∀ e ≤ ticks, ∀ u, run attemptProgram ⟨0,inputMemory input⟩ e=some u →
        ∀ i, (u.memory i).natAbs ≤ 40000*(w+1)) ∧
      CoreCells (detTag 101) (236+s) (16*s) 0 m := by
  obtain ⟨t,m,_,path,pre,regs,scratch,⟨data,cnt,lo,up⟩,w,l,_,_,_,_⟩ :=
    SetupWords.attempt_setup_bounded_trace p g hp hg
  refine ⟨by simp [serialize,serializeInteger];omega,t,m,path,pre,?_⟩
  rw [entry_tags.1]
  exact core_from_setup _ _ _ _ regs scratch data cnt ⟨lo,up⟩ w (by omega) l

/-- The one-input random initialization reaches PC 89 with the same certified
register class. Every state in every earlier support satisfies the cell bound
and carries the true elapsed clock. -/
private theorem random_ready_prefix (p : ℕ) (hp : 0<p) :
    let w := (binaryDigits p).length
    let s := 2*w+2
    let input : List ℤ := [(p:ℤ)]
    w ≤ (serialize input).length ∧ ∃ ticks m,
      RandomIntRAM.run randomizedProgram RandomIntRAM.noOracles input ticks=PMF.pure ⟨⟨89,m⟩,.running,ticks⟩ ∧
      (∀ e ≤ ticks, ∀ v ∈ (RandomIntRAM.run randomizedProgram RandomIntRAM.noOracles input e).support,
        v.time=e ∧ ∀ i, (v.core.memory i).natAbs ≤ 40000*(w+1)) ∧
      CoreCells (randTag 89) (236+s) (16*s) 0 m := by
  obtain ⟨t,m,_,⟨segment,projection⟩,pre,regs,scratch,⟨data,cnt,lo,up⟩,w,l,_,_,_,_⟩ :=
    SetupWords.randomized_setup_bounded_trace p hp
  rw [show (setup true).length=89 by decide] at segment
  have init := RandomIntRAM.run_add_segment randomizedProgram [(p:ℤ)] 0 t
  have run : RandomIntRAM.run randomizedProgram RandomIntRAM.noOracles [(p:ℤ)] t =
      PMF.pure ⟨⟨89,m⟩,.running,t⟩ := by simpa [RandomIntRAM.run,segment] using init
  refine ⟨by simp [serialize,serializeInteger];omega,t,m,run,physical_prefix_store _ _ _ _ _ projection pre,?_⟩
  rw [entry_tags.2]
  exact core_from_setup _ _ _ _ regs scratch data cnt ⟨lo,up⟩ w (by omega) l
set_option maxRecDepth 12000 in
/-- Every real prefix from the powering entry is in the checked arithmetic
region or extends the first state at the output encoder. -/
private theorem det_core_or_encoding (h d : ℕ) (m : Memory)
    (ready : CoreCells (detTag 101) h d 0 m)
    (n : ℕ) (v : State) (path : run attemptProgram ⟨101,m⟩ n = some v) :
    (101 ≤ v.pc ∧ v.pc ≤ 783 ∧ CoreCells (detTag v.pc) h d n v.memory) ∨
    ∃ a b u, n=a+b ∧ CoreCells (detTag 783) h d a u ∧ run attemptProgram ⟨783,u⟩ b=some v := by
  induction n generalizing v with
  | zero =>
    have e : (⟨101,m⟩ : State)=v := Option.some.inj path
    subst v; exact Or.inl ⟨le_rfl,by change 101 ≤ 783; decide,ready⟩
  | succ n ih =>
    rw [run] at path
    cases pre : run attemptProgram ⟨101,m⟩ n with
    | none => simp only [pre,Option.bind_none,reduceCtorEq] at path
    | some s =>
      rw [pre] at path
      change step attemptProgram s=some v at path
      rcases ih s pre with ⟨lo,hi,current⟩|⟨a,b,u,clock,cs,rs⟩
      · by_cases edge : s.pc=783
        · right; refine ⟨n,1,s.memory,rfl,edge ▸ current,?_⟩
          have eq : (⟨783,s.memory⟩ : State)=s := by cases s; simp_all
          rw [eq]; exact path
        · have range := flowStep (detFlow s.pc lo (by omega)) path
          exact Or.inl ⟨range.1,range.2,step_bound current (detValid s.pc lo (by omega)) path⟩
      · exact Or.inr ⟨a,b+1,u,by omega,cs,by rw [run,rs]; exact path⟩

private theorem det_from_entry (h d : ℕ) (m : Memory)
    (ready : CoreCells (detTag 101) h d 0 m)
    (n : ℕ) (v : State) (path : run attemptProgram ⟨101,m⟩ n=some v) (i : ℕ) :
    (v.memory i).natAbs ≤ 12*(2*(64+h+d)+n+5) := by
  rcases det_core_or_encoding h d m ready n v path with ⟨_,_,cs⟩|⟨a,b,u,clock,cs,rs⟩
  · have := all_cells cs (det_limits v.pc) i; omega
  · have hmem := all_cells cs (det_limits 783)
    have bh := SetupWords.encoder_store_bound false (2*(64+h+d)+a) u hmem (outputBase_high cs) b v rs i
    omega
private theorem run_suffix (P : Program) (s : State) (a b : ℕ) :
    run P s (a+b) = (run P s a).bind fun u => run P u b := by
  induction b with
  | zero => simp [run]
  | succ b ih => rw [Nat.add_succ,run,ih,Option.bind_assoc]; rfl

/-- From the serialized prime and unit to any reachable instruction, every
integer stored during the computation has a linear bound in the input length
and the number of instructions already executed. -/
theorem deterministic_store_bound (p : ℕ) (hp : Nat.Prime p) (g : (ZMod p)ˣ)
    (e : ℕ) (v : State)
    (reach : run attemptProgram ⟨0,inputMemory [(p:ℤ),((g:ZMod p).val:ℤ)]⟩ e=some v) (i : ℕ) :
    (v.memory i).natAbs ≤ 1000000*((serialize [(p:ℤ),((g:ZMod p).val:ℤ)]).length+e+1)^1 := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨wBound,t,m,setupPath,early,cs⟩ :=
    deterministic_ready_prefix p (g:ZMod p).val hp.pos (ZMod.val_lt _).le
  rw [pow_one]
  by_cases first : e ≤ t
  · have := early e first v reach i
    omega
  · let k := e-t
    have timing : e=t+k := by dsimp [k]; omega
    have suffix : run attemptProgram ⟨101,m⟩ k=some v := by
      rw [timing,run_suffix,setupPath] at reach
      exact reach
    have := det_from_entry _ _ _ cs k v suffix i
    omega
private abbrev RState := RandomIntRAM.State
private abbrev projection := RandomIntRAM.deterministicCode randomizedProgram
private abbrev fetchAt (pc : ℕ) := randomizedProgram.getD pc (.deterministic .halt)

private theorem projection_fetch (pc : ℕ) :
    projection.getD pc .halt = (match fetchAt pc with | .deterministic i => i | _ => .halt) := by
  simp only [projection,fetchAt,RandomIntRAM.deterministicCode,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases randomizedProgram[pc]? with
  | none => rfl
  | some op => cases op <;> rfl

private def LiveTransition (s u : RState) : Prop :=
  (∃ op, fetchAt s.core.pc=.deterministic op ∧ IntRAM.step projection s.core=some u.core) ∨
  (∃ dest k, ∃ b : Fin 2, fetchAt s.core.pc=.bit dest ∧ address s.core.memory dest=some k ∧
      u.core=⟨s.core.pc+1,Function.update s.core.memory k (b.val:ℤ)⟩)

/-- Every sampled live instruction is either an ordinary projected RAM step
or one of the two possible single-bit writes. On a halting or faulty step
the machine keeps its memory and spends the last instruction. -/
private theorem random_cases {s u : RState} (run : s.status=.running)
    (hit : u∈(RandomIntRAM.step randomizedProgram RandomIntRAM.noOracles s).support) :
    u.time=s.time+1 ∧ ((u.status≠.running ∧ u.core=s.core) ∨ (u.status=.running ∧ LiveTransition s u)) := by
  unfold RandomIntRAM.step at hit
  rw [if_neg (not_not.mpr run)] at hit
  cases op : randomizedProgram.getD s.core.pc (.deterministic .halt) with
  | oracle key start length output =>
    have mem : RandomIntRAM.Instr.oracle key start length output ∈ randomizedProgram := by
      by_cases h : s.core.pc<randomizedProgram.length
      · rw [←op,←List.getElem_eq_getD (h:=h)];exact List.getElem_mem _
      · simp only [List.getD_eq_default _ _ (by omega : randomizedProgram.length≤s.core.pc)] at op
        contradiction
    exact (randomizedProgram_noOracle key start length output mem).elim
  | bit dest =>
    rw [op] at hit
    cases loc : address s.core.memory dest with
    | none =>
      simp only [loc] at hit
      obtain rfl := (PMF.mem_support_pure_iff ..).mp hit
      exact ⟨rfl,.inl ⟨(by intro e; cases e),rfl⟩⟩
    | some k =>
      simp only [loc] at hit
      obtain ⟨b,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hit
      exact ⟨rfl,.inr ⟨rfl,.inr ⟨dest,k,b,op,loc,rfl⟩⟩⟩
  | deterministic i =>
    rw [op] at hit
    cases i with
    | halt =>
      obtain rfl := (PMF.mem_support_pure_iff ..).mp hit
      exact ⟨rfl,.inl ⟨(by intro e; cases e),rfl⟩⟩
    | arithmetic o a b target | branch o a b target =>
      cases r : IntRAM.step projection s.core with
      | none =>
        simp only [r] at hit
        obtain rfl := (PMF.mem_support_pure_iff ..).mp hit
        exact ⟨rfl,.inl ⟨(by intro e; cases e),rfl⟩⟩
      | some v =>
        simp only [r] at hit
        obtain rfl := (PMF.mem_support_pure_iff ..).mp hit
        exact ⟨rfl,.inr ⟨rfl,.inl ⟨_,op,r⟩⟩⟩

private theorem live_core {h d t : ℕ} {s u : RState} (hs : CoreCells (randTag s.core.pc) h d t s.core.memory)
    (ok : randOK s.core.pc=true) (flow : randFlowCheck s.core.pc=true) (live : LiveTransition s u) :
    CoreCells (randTag u.core.pc) h d (t+1) u.core.memory ∧ 89≤u.core.pc ∧ u.core.pc≤798 := by
  unfold randOK at ok; unfold randFlowCheck at flow
  rcases live with ⟨op,fetch,step⟩|⟨dest,k,b,fetch,loc,mem⟩
  · unfold fetchAt at fetch
    rw [fetch] at ok flow
    have P := projection_fetch s.core.pc
    unfold fetchAt at P
    rw [fetch] at P
    exact ⟨step_bound hs (P.symm ▸ ok) step,flowStep (P.symm ▸ flow) step⟩
  · unfold fetchAt at fetch
    rw [fetch] at ok flow
    rw [mem]
    refine ⟨update_sound hs ok loc ?_,of_decide_eq_true flow⟩
    have := b.isLt
    simp only [Box.inside,lit,constant,val,zero_mul,add_zero,zero_add]
    omega
private def encoderChecks (pc : ℕ) : Bool :=
  match fetchAt pc with
  | .deterministic op => instrFlow 798 (max 1000 (pc+1)) pc op
  | _ => false

set_option maxRecDepth 20000 in
private theorem encoder_window : window encoderChecks 798 61=true := by decide

set_option maxRecDepth 20000 in
private theorem encoder_row (pc : ℕ) (h : 798≤pc) : encoderChecks pc=true := by
  by_cases a : pc<798+61
  · exact window_ok encoder_window h a
  · have len : randomizedProgram.length ≤ pc := by
      have : randomizedProgram.length≤859 := by decide
      omega
    simp only [encoderChecks,fetchAt,List.getD_eq_default _ _ len,instrFlow]

private theorem encoder_live {s u : RState} (lo : 798≤s.core.pc) (live : LiveTransition s u) :
    IntRAM.step projection s.core=some u.core ∧ 798≤u.core.pc := by
  have check := encoder_row s.core.pc lo
  unfold encoderChecks at check
  rcases live with ⟨i,fetch,path⟩|⟨dest,k,b,fetch,_,_⟩
  · rw [fetch] at check
    have op := projection_fetch s.core.pc
    rw [fetch] at op
    exact ⟨path,(flowStep (by rw [op];exact check) path).1⟩
  · rw [fetch] at check; contradiction

private abbrev magnitude (h d : ℕ) := 2*(64+h+d)
private def projectedBound (h d time : ℕ) := 12*(magnitude h d + time + 5)

private inductive AfterStart (h d : ℕ) : RState → Prop
  | core {u : RState} (live : u.status=.running) (lo : 89≤u.core.pc) (hi : u.core.pc<798)
      (t : ℕ) (elapsed : t≤u.time) (cells : CoreCells (randTag u.core.pc) h d t u.core.memory) :
      AfterStart h d u
  | encode {u : RState} (live : u.status=.running) (loc : 798≤u.core.pc) (saved : Memory) (t e : ℕ)
      (previous : ∀ i, (saved i).natAbs≤magnitude h d+t) (base : 64≤saved outputBase)
      (elapsed : t+e≤u.time) (path : run projection ⟨798,saved⟩ e=some u.core) : AfterStart h d u
  | stopped {u : RState} (halt : u.status≠.running)
      (cells : ∀ i,(u.core.memory i).natAbs≤projectedBound h d u.time) : AfterStart h d u

private def EncoderBound : Prop := ∀ M (m : Memory),
    (∀ i,(m i).natAbs≤M) → 64≤m outputBase → ∀ e (v : State),
      run projection ⟨798,m⟩ e=some v → ∀ i,(v.memory i).natAbs≤12*(M+e+5)

private theorem phase_bound {h d : ℕ} {u : RState} (safe : AfterStart h d u) (encoder : EncoderBound) (i : ℕ) :
    (u.core.memory i).natAbs≤projectedBound h d u.time := by
  cases safe with
  | core active lo hi t elapsed cells =>
    have saved := all_cells cells (rand_limits _) i
    dsimp only [projectedBound,magnitude]
    omega
  | encode active loc saved t e previous base elapsed path =>
    have bound := encoder _ _ previous base _ _ path i
    dsimp only [projectedBound]
    omega
  | stopped inactive cells => exact cells i

private theorem advance_phase {h d : ℕ} {s u : RState} (safe : AfterStart h d s)
    (encoder : EncoderBound)
    (valid : ∀ pc, 89≤pc → pc<798 → randOK pc=true)
    (flow : ∀ pc, 89≤pc → pc<798 → randFlowCheck pc=true)
    (hit : u∈(RandomIntRAM.step randomizedProgram RandomIntRAM.noOracles s).support) : AfterStart h d u := by
  by_cases old : s.status=.running
  · obtain ⟨clock,dead|⟨still,step⟩⟩ := random_cases old hit
    · refine .stopped dead.1 (fun i => ?_)
      rw [dead.2,clock]
      exact (phase_bound safe encoder i).trans (by dsimp only [projectedBound]; omega)
    · cases safe with
      | core _ lo hi t elapsed cells =>
        obtain ⟨cs,low,high⟩ := live_core cells (valid _ lo hi) (flow _ lo hi) step
        by_cases inner : u.core.pc<798
        · exact .core still low inner _ (by omega) cs
        · have atEnd : u.core.pc=798 := by omega
          refine .encode still (by omega) u.core.memory (t+1) 0 (fun i => all_cells cs (rand_limits _) i)
            (outputBase_high cs) (by omega) ?_
          change some ⟨798,u.core.memory⟩=some u.core
          cases w : u.core with
          | mk j mem => simp_all
      | encode _ loc saved t e previous base elapsed path =>
        obtain ⟨det,low⟩ := encoder_live loc step
        refine .encode still low saved t (e+1) previous base (by omega) ?_
        rw [run,path];exact det
      | stopped hstop _ => exact (hstop old).elim
  · have eq : u=s := (PMF.mem_support_pure_iff ..).mp (by simpa [RandomIntRAM.step,old] using hit)
    rwa [eq]

private theorem random_storage_from_prefix (p : ℕ) (hp : 0<p) (encoder : EncoderBound)
    (valid : ∀ pc, 89≤pc → pc<798 → randOK pc=true)
    (flow : ∀ pc, 89≤pc → pc<798 → randFlowCheck pc=true) :
    (let w := (binaryDigits p).length
     let s := 2*w+2
     let input : List ℤ := [(p:ℤ)]
     w≤(serialize input).length ∧ ∃ ticks m,
       RandomIntRAM.run randomizedProgram RandomIntRAM.noOracles input ticks=PMF.pure ⟨⟨89,m⟩,.running,ticks⟩ ∧
       (∀ e≤ticks,∀ v∈(RandomIntRAM.run randomizedProgram RandomIntRAM.noOracles input e).support,
          v.time=e ∧ ∀ i,(v.core.memory i).natAbs≤40000*(w+1)) ∧
       CoreCells (randTag 89) (236+s) (16*s) 0 m) →
    RandomIntRAM.StoreBound randomizedProgram RandomIntRAM.noOracles [(p:ℤ)] 40000 1 := by
  let input : List ℤ := [(p:ℤ)]
  let w := (binaryDigits p).length
  let s := 2*w+2
  intro pre
  obtain ⟨wfit,ticks,m,boot,early,cells⟩ := pre
  let init : RState := ⟨⟨89,m⟩,.running,ticks⟩
  have stages (e : ℕ) (v : RState) (vhit : v∈(RandomIntRAM.runSegment randomizedProgram init e).support) :
      AfterStart (236+s) (16*s) v := by
    induction e generalizing v with
    | zero =>
      change v∈(PMF.pure init).support at vhit
      obtain rfl := (PMF.mem_support_pure_iff ..).mp vhit
      exact .core rfl (show 89≤89 by decide) (show 89<798 by decide) 0 (Nat.zero_le _) cells
    | succ e ih =>
      rw [RandomIntRAM.runSegment] at vhit
      obtain ⟨u,prev,next⟩ := (PMF.mem_support_bind_iff ..).mp vhit
      exact advance_phase (ih _ prev) encoder valid flow next
  intro n v support i
  simp only [pow_one]
  by_cases small : n≤ticks
  · obtain ⟨clock,bound⟩ := early n small v support
    exact (bound i).trans (by omega)
  · have eq : RandomIntRAM.run randomizedProgram RandomIntRAM.noOracles input n =
        RandomIntRAM.runSegment randomizedProgram init (n-ticks) := by
      conv_lhs => rw [show n=ticks+(n-ticks) by omega]
      rw [RandomIntRAM.run_add_segment,boot,PMF.pure_bind]
    change v∈(RandomIntRAM.run randomizedProgram RandomIntRAM.noOracles input n).support at support
    rw [eq] at support
    have bound := phase_bound (stages _ _ support) encoder i
    dsimp [projectedBound,magnitude,s,w] at bound
    omega
/-- Storage safety of the canonical randomized computation, at every finite
fuel and for every state in its support (also after the machine has halted). -/
theorem randomized_store_bound (p : ℕ) (hp : p.Prime) :
    RandomIntRAM.StoreBound randomizedProgram RandomIntRAM.noOracles [(p:ℤ)] 1000000 1 := by
  have enc : EncoderBound := fun M m bound base e v r i =>
    SetupWords.encoder_store_bound true M m bound base e v r i
  have smaller := random_storage_from_prefix p hp.pos enc randValid randFlow (random_ready_prefix p hp.pos)
  intro e v found i
  exact (smaller e v found i).trans (by omega)
end TwoSquaresMachine.CellSafety

open ANTLocal.IntRAM
/-- One randomized attempt at the announced efficient two-squares algorithm:
compute beta from the sampled unit, reject if beta²≠-1, otherwise use EEA to
return the square representation. At least half the units succeed, and the
source's independent uniform-trial law (Example4.5.1) gives expected two trials.
There is no assumed deterministic polynomial-time nonsquare search. -/
theorem effective_two_squares_attempt :
    ∃ program : Program, ∃ K : ℝ, 0 < K ∧ ∃ C d : ℕ, 0 < C ∧
      ∀ p : ℕ, ∀ hp : Nat.Prime p, p % 4 = 1 →
      (Nat.card {gamma : (ZMod p)ˣ // (gamma ^ ((p - 1) / 4)) ^ 2 = -1} = (p - 1) / 2) ∧
      (∀ gamma : (ZMod p)ˣ,
        if (gamma ^ ((p - 1) / 4)) ^ 2 = -1 then
          ∃ r t : ℤ, (p : ℤ) = r ^ 2 + t ^ 2 ∧
            ComputesWithin program [(p : ℤ), ((gamma : ZMod p).val : ℤ)] [1, r, t]
              (K * (bitLength p : ℝ) ^ 3) C d
        else ComputesWithin program [(p : ℤ), ((gamma : ZMod p).val : ℤ)] [0]
          (K * (bitLength p : ℝ) ^ 3) C d) := by
  exact TwoSquaresMachine.Reconstruction.attempt_contract_of_storage 1000000 1 (by decide)
    (fun p hp _ g => TwoSquaresMachine.CellSafety.deterministic_store_bound p hp g)

/-- The announced efficient two-squares algorithm, with input p alone, actual
fair-bit randomness, almost-sure correct output and finite cubic expected RAM
time. Uniform-unit selection and its bit cost are included in this contract. -/
theorem randomized_effective_two_squares :
    ∃ program : ANTLocal.RandomIntRAM.Program, ∃ K : ℝ, 0 < K ∧ ∃ C d : ℕ, 0 < C ∧
      ∀ p : ℕ, Nat.Prime p → p % 4 = 1 →
        ANTLocal.RandomIntRAM.ExpectedWithin program [(p : ℤ)]
          (fun out ↦ ∃ r t : ℤ, out = [r, t] ∧ (p : ℤ) = r ^ 2 + t ^ 2)
          (ENNReal.ofReal (K * (bitLength p : ℝ) ^ 3)) C d := by
  exact TwoSquaresMachine.Reconstruction.random_contract_of_storage 1000000 1 (by decide)
    (fun p hp _ => TwoSquaresMachine.CellSafety.randomized_store_bound p hp)
end ANT.Ch4
end
