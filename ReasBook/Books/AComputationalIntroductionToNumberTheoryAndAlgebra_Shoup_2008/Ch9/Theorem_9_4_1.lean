/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Definition_9_4_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceExecutionModels
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRejectionModels
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Function
open scoped BigOperators ENNReal Topology
namespace AntStatements.Ch9
attribute [local instance] Classical.propDecidable


section FirstAcceptance
private def priorTrial {Ω S : Type*} (draw : ℕ → Ω → S) (A : Set S) (n : ℕ)
    (B : Set S) : Set Ω := {ω | (∀ i < n, draw i ω ∉ A) ∧ draw n ω ∈ B}

private theorem priorTrial_eq {Ω S : Type*} (draw : ℕ → Ω → S) (A : Set S) (n : ℕ) (B : Set S) :
    priorTrial draw A n B =
      ⋂ i ∈ Finset.range (n+1), draw i ⁻¹' (if i = n then B else Aᶜ) := by
  ext ω
  simp only [priorTrial, Set.mem_setOf_eq, Set.mem_iInter, Finset.mem_range, Set.mem_preimage]
  constructor
  · rintro ⟨h, hb⟩ i hi
    by_cases he : i = n
    · simpa [he] using hb
    · simpa [he] using h i (by omega)
  · intro h
    constructor
    · intro i hi
      simpa [Nat.ne_of_lt hi] using h i (by omega)
    · simpa using h n (by omega)

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [Countable S]
  [MeasurableSingletonClass S] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {p : PMF S} {draw : ℕ → Ω → S}
  (hlaw : ∀ i, HasLaw (draw i) p.toMeasure μ) (hind : iIndepFun draw μ)

include hlaw in
private theorem priorTrial_null (A : Set S) (n : ℕ) (B : Set S) :
    NullMeasurableSet (priorTrial draw A n B) μ := by
  rw [priorTrial_eq]
  exact .iInter fun i => .iInter fun _ => (hlaw i).aemeasurable.nullMeasurableSet_preimage
    (Set.to_countable _).measurableSet

include hlaw hind in
private theorem priorTrial_mass (A : Set S) (n : ℕ) (B : Set S) :
    μ (priorTrial draw A n B) = (1-p.toMeasure A)^n * p.toMeasure B := by
  classical
  rw [priorTrial_eq, hind.measure_inter_preimage_eq_mul _ (fun i _ => (Set.to_countable _).measurableSet)]
  have law (i : ℕ) (C : Set S) : μ (draw i ⁻¹' C) = p.toMeasure C :=
    (hlaw i).measure_eq (p := fun s => s ∈ C) (Set.to_countable C).measurableSet
  simp_rw [law]
  rw [Finset.prod_range_succ]
  simp only [if_true]
  congr 1
  calc
    _ = ∏ _i ∈ Finset.range n, p.toMeasure Aᶜ := Finset.prod_congr rfl fun i hi => by
      rw [if_neg (Nat.ne_of_lt (Finset.mem_range.mp hi))]
    _ = _ := by simp [prob_compl_eq_one_sub (Set.to_countable A).measurableSet]

private theorem priorTrial_first {A B : Set S} (hB : B ⊆ A) {n : ℕ} {ω : Ω}
    (h : ω ∈ priorTrial draw A n B) : sourceFirstAccept draw A ω = n := by
  obtain ⟨hprev, hn⟩ := h
  apply le_antisymm (Nat.sInf_le (hB hn))
  exact le_csInf ⟨n, hB hn⟩ fun i hi => Nat.le_of_not_gt fun hi' => hprev i hi' hi

include hlaw hind in
private theorem priorTrial_union (A B : Set S) (hB : B ⊆ A) (hA : 0 < p.toMeasure A) :
    μ (⋃ n, priorTrial draw A n B) = p.toMeasure B / p.toMeasure A := by
  have hd : Pairwise (Disjoint on fun n => priorTrial draw A n B) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj =>
      hij ((priorTrial_first hB hi).symm.trans (priorTrial_first hB hj))
  rw [measure_iUnion₀ hd.aedisjoint (fun n => priorTrial_null hlaw A n B)]
  simp_rw [priorTrial_mass hlaw hind]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric,
    ENNReal.sub_sub_cancel ENNReal.one_ne_top (prob_le_one : p.toMeasure A ≤ 1), div_eq_mul_inv, mul_comm]

include hlaw hind in
private theorem priorTrial_hits (A : Set S) (hA : 0 < p.toMeasure A) :
    ∀ᵐ ω ∂μ, ∃ i, draw i ω ∈ A := by
  have hset : {ω | ∃ i, draw i ω ∈ A} = ⋃ n, priorTrial draw A n A := by
    ext ω
    constructor
    · intro h
      obtain ⟨n, hn, hmin⟩ := Nat.findX h
      exact Set.mem_iUnion.mpr ⟨n, hmin, hn⟩
    · intro h
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h
      exact ⟨n, hn.2⟩
  change {ω | ∃ i, draw i ω ∈ A} ∈ ae μ
  apply (mem_ae_iff_prob_eq_one₀ ?_).mpr
  · rw [hset, priorTrial_union hlaw hind A A (fun _ h => h) hA, ENNReal.div_self hA.ne' (measure_ne_top _ _)]
  · rw [hset]
    exact .iUnion fun n => priorTrial_null hlaw A n A

private theorem hit_spec {A : Set S} {ω : Ω} (hit : ∃ i, draw i ω ∈ A) :
    draw (sourceFirstAccept draw A ω) ω ∈ A ∧
    ∀ i < sourceFirstAccept draw A ω, draw i ω ∉ A := by
  obtain ⟨n, hn, hmin⟩ := Nat.findX hit
  have hidx := priorTrial_first (draw := draw) (A := A) (B := A) (fun _ h => h)
    (n := n) (ω := ω) ⟨hmin, hn⟩
  simpa only [hidx] using And.intro hn hmin

include hlaw hind in
private theorem rejection_wald (A : Set S) (hA : 0 < p.toMeasure A) (cost : S → ℝ≥0∞) :
    (∫⁻ ω, ∑ i ∈ Finset.range (sourceFirstAccept draw A ω + 1), cost (draw i ω) ∂μ) =
    (∫⁻ s, cost s ∂p.toMeasure) / p.toMeasure A := by
  classical
  let f (n : ℕ) (s : S) := (priorTrial draw A n {s}).indicator (fun _ => cost s)
  have hm (n : ℕ) (s : S) : AEMeasurable (f n s) μ :=
    aemeasurable_const.indicator₀ (priorTrial_null hlaw A n {s})
  have hsplit (n : ℕ) (ω : Ω) : (∑' s, f n s ω) =
      if (∀ i < n, draw i ω ∉ A) then cost (draw n ω) else 0 := by
    by_cases hr : ∀ i < n, draw i ω ∉ A
    · rw [if_pos hr, tsum_eq_single (draw n ω)]
      · exact Set.indicator_of_mem (show ω ∈ priorTrial draw A n {draw n ω} from ⟨hr, rfl⟩) _
      · intro b hb
        simp [f, priorTrial, Set.indicator, Ne.symm hb]
    · simp [f, priorTrial, Set.indicator, hr]
  have htrace : (fun ω => ∑ i ∈ Finset.range (sourceFirstAccept draw A ω + 1), cost (draw i ω)) =ᵐ[μ]
      fun ω => ∑' n, ∑' s, f n s ω := by
    filter_upwards [priorTrial_hits hlaw hind A hA] with ω hω
    obtain ⟨ok, before⟩ := hit_spec hω
    have hreach (n : ℕ) : (∀ i < n, draw i ω ∉ A) ↔ n ≤ sourceFirstAccept draw A ω := by
      constructor
      · intro hr
        exact le_of_not_gt fun bad => hr _ bad ok
      · intro hn i hi
        exact before i (lt_of_lt_of_le hi hn)
    change _ = ∑' n, ∑' s, f n s ω
    simp_rw [hsplit, hreach]
    rw [tsum_eq_sum (s := Finset.range (sourceFirstAccept draw A ω + 1)) (fun n hn => ?_)]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
    · rw [if_neg (fun h => hn (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))]
  rw [lintegral_congr_ae htrace, lintegral_tsum (fun n => AEMeasurable.tsum (hm n))]
  have hsingle (n : ℕ) (s : S) : (∫⁻ ω, f n s ω ∂μ) =
      (1 - p.toMeasure A)^n * (cost s * p.toMeasure {s}) := by
    dsimp only [f]
    rw [lintegral_indicator_const₀ (priorTrial_null hlaw ..), priorTrial_mass hlaw hind]
    ac_rfl
  simp_rw [lintegral_tsum (hm _), hsingle, ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric,
    ENNReal.sub_sub_cancel ENNReal.one_ne_top (prob_le_one : p.toMeasure A ≤ 1),
    lintegral_countable', div_eq_mul_inv, mul_comm]

end FirstAcceptance

/-- The three source conclusions follow from actual iid trial traces and their per-trial instruction count. -/
theorem generate_and_test_analysis {Ω S T : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    [MeasurableSpace T] [Countable T] [MeasurableSingletonClass T]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : PMF S)
    (draw : ℕ → Ω → S) (hlaw : ∀ i, HasLaw (draw i) p.toMeasure μ)
    (hind : iIndepFun draw μ) (A : Set S) (hA : 0 < p.toMeasure A)
    (cost : S → ℕ) (out : S → T) :
    let L := fun ω => sourceFirstAccept draw A ω + 1
    let Y := fun ω => out (draw (sourceFirstAccept draw A ω) ω)
    μ {ω | ∃ i, draw i ω ∈ A} = 1 ∧
    (∀ n : ℕ, μ.real {ω | L ω = n + 1} =
      (1 - p.toMeasure.real A)^n * p.toMeasure.real A) ∧
    (∫⁻ ω, (L ω : ℝ≥0∞) ∂μ) = (p.toMeasure A)⁻¹ ∧
    (∫⁻ ω, (sourceRejectionCost draw A cost ω : ℝ≥0∞) ∂μ) =
      (∫⁻ s, (cost s : ℝ≥0∞) ∂p.toMeasure) / p.toMeasure A ∧
    (∀ t, μ {ω | Y ω = t} = p.toMeasure ({s | out s = t} ∩ A) / p.toMeasure A) := by
  dsimp only
  have hits := priorTrial_hits hlaw hind A hA
  have hmass (n : ℕ) : μ {ω | sourceFirstAccept draw A ω + 1 = n + 1} =
      (1 - p.toMeasure A)^n * p.toMeasure A := by
    rw [← priorTrial_mass hlaw hind A n A]
    apply measure_congr
    filter_upwards [hits] with ω hω
    obtain ⟨good, prev⟩ := hit_spec hω
    apply propext
    change (_ + 1 = n + 1) ↔ _
    constructor
    · intro he
      obtain rfl := Nat.add_right_cancel he
      exact ⟨prev, good⟩
    · intro he
      rw [priorTrial_first (fun _ h => h) he]
  refine ⟨measure_congr (eventuallyEq_univ.mpr hits) |>.trans (measure_univ),
    fun n => ?_, ?_, ?_, fun t => ?_⟩
  · rw [measureReal_def, hmass, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one, measureReal_def]
  · have hw := rejection_wald hlaw hind A hA (fun _ => (1 : ℝ≥0∞))
    simpa using hw
  · have hw := rejection_wald hlaw hind A hA (fun s => (cost s : ℝ≥0∞))
    simpa only [sourceRejectionCost, Nat.cast_sum] using hw
  · let B := {s | out s = t} ∩ A
    have sub : B ⊆ A := Set.inter_subset_right
    rw [← priorTrial_union hlaw hind A B sub hA]
    apply measure_congr
    filter_upwards [hits] with ω hω
    obtain ⟨good, prev⟩ := hit_spec hω
    apply propext
    constructor
    · intro ht
      exact Set.mem_iUnion.mpr ⟨_, prev, ht, good⟩
    · intro he
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp he
      change out (draw (sourceFirstAccept draw A ω) ω) = t
      rw [priorTrial_first sub hn]
      exact hn.2.1


end AntStatements.Ch9

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace AntStatements.Ch9.GenerateTest

private def traceAccepted (Y : Type*) : Set (Trial Y) :=
  {s | ∃ y, acceptedOutput s = some y}

private def traceComplete (Y : Type*) : Set (Trial Y) :=
  {s | ∃ (y : Y) (b : Bool) (c : ℕ), s = some (y, some (b, c))}

private def traceCost {Y : Type*} : Trial Y → ℕ
  | some (_, some (_, t)) => t
  | _ => 0

private theorem trace_trialLaw_mass {Y : Type*} [Countable Y]
    [MeasurableSpace (Trial Y)] [MeasurableSingletonClass (Trial Y)]
    (generator : PMF (Option (Y × ℕ))) (test : Y → PMF (Option (Bool × ℕ))) (overhead : ℕ)
    (h : StandingAssumptions generator test) :
    0 < (trialLaw generator test overhead).toMeasure (traceAccepted Y) ∧
      (trialLaw generator test overhead).toMeasure (traceComplete Y) = 1 := by
  classical
  let generation (s : Option (Y × ℕ)) : PMF (Trial Y) :=
    match s with
    | none => PMF.pure none
    | some (y, a) => (test y).map fun
      | none => some (y, none)
      | some (b, t) => some (y, some (b, a + t + overhead))
  have hlaw : trialLaw generator test overhead = generator.bind generation := rfl
  constructor
  · obtain ⟨y, ⟨a, ha⟩, t, ht⟩ := h.2.2
    let s : Trial Y := some (y, some (true, a + t + overhead))
    have hs : s ∈ (trialLaw generator test overhead).support := by
      rw [hlaw]
      apply (PMF.mem_support_bind_iff _ _ _).mpr
      refine ⟨some (y, a), ha.ne', ?_⟩
      change s ∈ ((test y).map _).support
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨some (true, t), ht.ne', rfl⟩
    have hsingle : 0 < (trialLaw generator test overhead).toMeasure {s} := by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton s)]
      exact pos_iff_ne_zero.mpr hs
    exact hsingle.trans_le (measure_mono (Set.singleton_subset_iff.mpr ⟨y, rfl⟩))
  · apply (PMF.toMeasure_apply_eq_one_iff _ (Set.to_countable _).measurableSet).mpr
    intro s hs
    rw [hlaw] at hs
    obtain ⟨a, ha, hs⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs
    cases a with
    | none =>
      exact (ha h.1).elim
    | some ya =>
      obtain ⟨y, a⟩ := ya
      change s ∈ ((test y).map _).support at hs
      obtain ⟨tr, htr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
      cases tr with
      | none =>
        exact (htr (h.2.1 y ⟨a, pos_iff_ne_zero.mpr ha⟩)).elim
      | some bt =>
        obtain ⟨b, t⟩ := bt
        exact ⟨y, b, a + t + overhead, rfl⟩

private theorem trace_rejected_iff_not_accepted {Y : Type*} (s : Trial Y)
    (hs : s ∈ traceComplete Y) : rejected s ↔ s ∉ traceAccepted Y := by
  obtain ⟨y, b, t, rfl⟩ := hs
  cases b <;> simp [rejected, traceAccepted, acceptedOutput]

private theorem trace_elapsed_eq {Y : Type*} (s : Trial Y) (hs : s ∈ traceComplete Y) :
    elapsed s = (traceCost s : ℝ≥0∞) := by
  obtain ⟨_, _, _, rfl⟩ := hs
  rfl

private theorem trace_pointwise {Ω Y : Type*} (draw : ℕ → Ω → Trial Y) (ω : Ω)
    (hgood : ∀ i, draw i ω ∈ traceComplete Y)
    (hacc : ∃ i, draw i ω ∈ traceAccepted Y) :
    halts draw ω ∧
    (iterationCount draw ω).getD 0 = sourceFirstAccept draw (traceAccepted Y) ω + 1 ∧
    totalTime draw ω = (sourceRejectionCost draw (traceAccepted Y) traceCost ω : ℝ≥0∞) ∧
    output draw ω = acceptedOutput (draw (sourceFirstAccept draw (traceAccepted Y) ω) ω) := by
  classical
  let i := sourceFirstAccept draw (traceAccepted Y) ω
  have hi : draw i ω ∈ traceAccepted Y := Nat.sInf_mem hacc
  have hbefore (j : ℕ) (hj : j < i) : draw j ω ∉ traceAccepted Y := by
    intro hj'
    exact hj.not_ge (Nat.sInf_le hj')
  obtain ⟨y, hy⟩ := hi
  have hhalt : halts draw ω :=
    ⟨i, y, hy, fun j hj ↦ (trace_rejected_iff_not_accepted _ (hgood j)).2 (hbefore j hj)⟩
  have hterm : terminalIndex draw ω = i := by
    unfold terminalIndex i sourceFirstAccept
    congr 1
    ext j
    exact not_congr (trace_rejected_iff_not_accepted _ (hgood j)) |>.trans not_not
  refine ⟨hhalt, ?_, ?_, ?_⟩
  · simp only [iterationCount, dif_pos hhalt, hterm, Option.getD_some, i]
  · simp only [totalTime, dif_pos hhalt, hterm, sourceRejectionCost, Nat.cast_sum, i]
    exact Finset.sum_congr rfl (fun j _ ↦ trace_elapsed_eq _ (hgood j))
  · simp only [output, dif_pos hhalt, hterm, i]

private theorem trace_acceptedOutput_eq_some_iff {Y : Type*} (s : Trial Y) (t : Y) :
    acceptedOutput s = some t ↔ s.map Prod.fst = some t ∧ s ∈ traceAccepted Y := by
  rcases s with _ | ⟨y, _ | ⟨b, c⟩⟩ <;> try simp [acceptedOutput, traceAccepted]
  cases b <;> simp [acceptedOutput, traceAccepted]


/-- The source's three formulas on the actual generate-and-test trace. The
iteration time includes the observed generator/test costs, and the output is
the generator result on the very trial whose test accepted. -/
theorem actual_generate_test_analysis {Ω Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace (Trial Y)] [MeasurableSingletonClass (Trial Y)] [Countable Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (generator : PMF (Option (Y × ℕ)))
    (test : Y → PMF (Option (Bool × ℕ))) (overhead : ℕ)
    (draw : ℕ → Ω → Trial Y)
    (hlaw : ∀ i, HasLaw (draw i) (trialLaw generator test overhead).toMeasure μ)
    (hind : iIndepFun draw μ) (h : StandingAssumptions generator test) :
    let H₁ := firstHaltingEvent draw
    let p := μ H₁
    let L := fun ω => (iterationCount draw ω).getD 0
    μ {ω | halts draw ω} = 1 ∧ 0 < p ∧
    (∀ n : ℕ, μ {ω | L ω = n+1} = (1-p)^n * p) ∧
    (∫⁻ ω, (L ω : ℝ≥0∞) ∂μ) = p⁻¹ ∧
    (∫⁻ ω, totalTime draw ω ∂μ) =
      (∫⁻ ω, firstTime draw ω ∂μ) * ∫⁻ ω, (L ω : ℝ≥0∞) ∂μ ∧
    (∫⁻ ω, totalTime draw ω ∂μ) = (∫⁻ ω, firstTime draw ω ∂μ) / p ∧
    (∀ t ∈ possibleOutputs generator, μ {ω | output draw ω = some t} =
      μ ({ω | firstDraw draw ω = some t} ∩ H₁) / p) := by
  classical
  dsimp only
  let q := trialLaw generator test overhead
  let A := traceAccepted Y
  let L₀ (ω : Ω) := sourceFirstAccept draw A ω + 1
  let L (ω : Ω) := (iterationCount draw ω).getD 0
  let Y₀ (ω : Ω) := acceptedOutput (draw (sourceFirstAccept draw A ω) ω)
  letI : MeasurableSpace (Option Y) := ⊤
  letI : MeasurableSingletonClass (Option Y) := ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  obtain ⟨hPos, hComplete⟩ := trace_trialLaw_mass generator test overhead h
  have hA : MeasurableSet A := (Set.to_countable _).measurableSet
  have hFirstLaw : μ (firstHaltingEvent draw) = q.toMeasure A := (hlaw 0).measure_eq hA
  obtain ⟨hStop, hProb, hL₀, hCost, hOutput⟩ :=
    AntStatements.Ch9.generate_and_test_analysis μ q draw hlaw hind A hPos traceCost acceptedOutput
  have hAllComplete : ∀ᵐ ω ∂μ, ∀ j, draw j ω ∈ traceComplete Y := by
    apply ae_all_iff.mpr
    intro j
    have hm : MeasurableSet (traceComplete Y) := (Set.to_countable _).measurableSet
    apply (mem_ae_iff_prob_eq_one₀ ((hlaw j).aemeasurable.nullMeasurableSet_preimage hm)).2
    exact ((hlaw j).measure_eq hm).trans hComplete
  have hAccept : ∀ᵐ ω ∂μ, ∃ j, draw j ω ∈ A := by
    have hset : {ω | ∃ j, draw j ω ∈ A} = ⋃ j : ℕ, (draw j) ⁻¹' A := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_preimage]
    have hm : NullMeasurableSet {ω | ∃ j, draw j ω ∈ A} μ := by
      rw [hset]
      exact NullMeasurableSet.iUnion (fun j ↦ (hlaw j).aemeasurable.nullMeasurableSet_preimage hA)
    exact (mem_ae_iff_prob_eq_one₀ hm).2 hStop
  have hMatch : ∀ᵐ ω ∂μ, halts draw ω ∧ L ω = L₀ ω ∧
      totalTime draw ω = (sourceRejectionCost draw A traceCost ω : ℝ≥0∞) ∧
      output draw ω = Y₀ ω := by
    filter_upwards [hAllComplete, hAccept] with ω hg ha
    exact trace_pointwise draw ω hg ha
  have hHalt : μ {ω | halts draw ω} = 1 := by
    have he : {ω | halts draw ω} =ᵐ[μ] (Set.univ : Set Ω) := by
      filter_upwards [hMatch] with ω hw
      change (halts draw ω) = True
      simp [hw.1]
    rw [measure_congr he, measure_univ]
  have hTrials :
      (∫⁻ ω, (L ω : ℝ≥0∞) ∂μ) = (q.toMeasure A)⁻¹ := by
    refine (lintegral_congr_ae ?_).trans hL₀
    filter_upwards [hMatch] with ω hw
    rw [hw.2.1]
  have hTime :
      (∫⁻ ω, totalTime draw ω ∂μ) =
        (∫⁻ s, (traceCost s : ℝ≥0∞) ∂q.toMeasure) / q.toMeasure A := by
    refine (lintegral_congr_ae ?_).trans hCost
    exact hMatch.mono (fun _ hw ↦ hw.2.2.1)
  have hFirstTime :
      (∫⁻ ω, firstTime draw ω ∂μ) = ∫⁻ s, (traceCost s : ℝ≥0∞) ∂q.toMeasure := by
    refine (lintegral_congr_ae ?_).trans ((hlaw 0).lintegral_comp
      (measurable_of_countable (fun s ↦ (traceCost s : ℝ≥0∞))).aemeasurable)
    exact hAllComplete.mono (fun _ hw ↦ trace_elapsed_eq _ (hw 0))
  rw [hFirstLaw]
  refine ⟨hHalt, hPos, ?_, hTrials, ?_, ?_, ?_⟩
  · intro n
    have he : {ω | L ω = n + 1} =ᵐ[μ] {ω | L₀ ω = n + 1} := by
      filter_upwards [hMatch] with ω hw
      change (L ω = n + 1) = (L₀ ω = n + 1)
      rw [hw.2.1]
    change μ {ω | L ω = n + 1} = (1 - q.toMeasure A)^n * q.toMeasure A
    rw [measure_congr he]
    have hle : q.toMeasure A ≤ 1 := prob_le_one
    have hfin : (1 - q.toMeasure A)^n * q.toMeasure A ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.pow_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)) (measure_ne_top _ _)
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) hfin).mp
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top,
      ENNReal.toReal_one]
    exact hProb n
  · rw [hTime, hFirstTime, hTrials, div_eq_mul_inv]
  · rwa [hFirstTime]
  · intro t _
    have he : {ω | output draw ω = some t} =ᵐ[μ] {ω | Y₀ ω = some t} := by
      filter_upwards [hMatch] with ω hw
      change (output draw ω = some t) = (Y₀ ω = some t)
      rw [hw.2.2.2]
    have hm : MeasurableSet ({s | acceptedOutput s = some t} ∩ A) := (Set.to_countable _).measurableSet
    have hbase :
        μ ({ω | firstDraw draw ω = some t} ∩ firstHaltingEvent draw) =
          q.toMeasure ({s | acceptedOutput s = some t} ∩ A) := by
      have hset : ({ω | firstDraw draw ω = some t} ∩ firstHaltingEvent draw) =
          {ω | draw 0 ω ∈ ({s | acceptedOutput s = some t} ∩ A)} := by
        ext ω
        change ((draw 0 ω).map Prod.fst = some t ∧ draw 0 ω ∈ A) ↔
          (acceptedOutput (draw 0 ω) = some t ∧ draw 0 ω ∈ A)
        rw [trace_acceptedOutput_eq_some_iff]
        change (_ ∧ _) ↔ (_ ∧ _) ∧ _
        tauto
      rw [hset]
      exact (hlaw 0).measure_eq hm
    rw [measure_congr he, hbase]
    exact hOutput (some t)

end AntStatements.Ch9.GenerateTest
