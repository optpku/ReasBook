/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Definition_4_5_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomIntRAM

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Exercise_4_5_4

/-!
# Algorithm 4.5.2 (source §4.5): the effective Fermat two-squares procedure

Source passage (Shoup, §4.5, closing paragraph), the four-step procedure that produces `r, t`
with `p = r² + t²`:

> "1. Find `β ∈ ℤ_p^*` such that `β² = -1`, using the above "trial and error" strategy.
> 2. Set `b ← rep(β)` (so that `β = [b]` and `b ∈ {0, …, p - 1}`).
> 3. Run the extended Euclidean algorithm on input `p, b` to obtain `EEA(p, b)`, and then apply
>    Theorem 4.7 with `n := p`, `b`, and `r* := t* := ⌊√p⌋ + 1`, to obtain the values `r` and `t`.
> 4. Output `r, t`."

This file is the algorithm-procedure entry: it restates the source's four numbered steps against
the bundled owner `Int.TwoSquaresAlgorithm` (`Ch4.Exercise_4_5_4`), whose stored fields already
carry the step data — the step-1 root `β` (`root`, with `root_sq`), the source hypothesis
`p ≡ 1 (mod 4)` (`hp4`), the step-2 representative `b = rep(β)` (`b`, with `hb_lt`, `rep_spec`),
the step-3 table `EEA(p, b)` (`state : ReconstructionState p b`), the step-3 thresholds
`r* := t* := ⌊√p⌋ + 1` (`rStar`, `tStar`), and the Theorem 4.7 read-off index `j`
(`j_spec : Int.CrossingIndex state rStar j`). The source's read-off values `r := r_j` and
`t := t_j` are the projections `state.r j` and `state.t j`.

No new owner is introduced; the reusable mathematics stays owned by `Int.TwoSquaresAlgorithm`,
`Int.CrossingIndex`, `ReconstructionState`, `Int.exists_thue`, `ZMod.exists_sq_eq_neg_one_iff`,
and `Nat.Prime.sq_add_sq`. Statements only: every proof body is `:= sorry`.
-/

public section

namespace Int

variable {p : ℕ} [Fact p.Prime]

/-- Algorithm 4.5.2 (1): step 1 of the source's two-squares procedure finds a root `β` of `-1`
modulo the prime `p`, i.e. the stored `root` satisfies `β² = -1`. The existence of such a `β` for
`p % 4 ≠ 3` is the canonical `ZMod.exists_sq_eq_neg_one_iff`. -/
theorem algorithm_4_5_2_find_root (A : TwoSquaresAlgorithm p) :
    A.root ^ 2 = -1 :=
  sorry

/-- Algorithm 4.5.2 (2): step 2 sets `b ← rep(β)`, so the stored `b` lies in
`{0, …, p - 1}`, i.e. `b < p`, and represents `β`, i.e. `[b] = β` in `ZMod p`. -/
theorem algorithm_4_5_2_rep_range (A : TwoSquaresAlgorithm p) :
    A.b < p :=
  sorry

/-- Algorithm 4.5.2 (3): step 2 sets `b ← rep(β)`, so `b` is the canonical representative of
`β`, i.e. `β = [b]`, the equality `(b : ZMod p) = root`. This is the second atomic clause of
source step 2, stated as its own entry with the contiguous tag `Algorithm 4.5.2 (3)`. -/
theorem algorithm_4_5_2_rep_eq (A : TwoSquaresAlgorithm p) :
    (A.b : ZMod p) = A.root :=
  sorry

/-- Algorithm 4.5.2 (4): step 3 applies Theorem 4.7 with the thresholds
`r* := t* := ⌊√p⌋ + 1`, so the algorithm's stored thresholds satisfy
`rStar = tStar = (Nat.sqrt p : ℤ) + 1`. -/
theorem algorithm_4_5_2_thresholds (A : TwoSquaresAlgorithm p) :
    A.rStar = (Nat.sqrt p : ℤ) + 1 ∧ A.tStar = (Nat.sqrt p : ℤ) + 1 :=
  sorry

/-- Algorithm 4.5.2 (5): step 3's values `r` and `t` are read off at the read-off index `j`, the
first remainder of `EEA(p, b)` strictly below the threshold `r*`; in the owner this is the
specification `Int.CrossingIndex A.state A.rStar A.j`. This is the second atomic clause of source
step 3, stated as its own entry with the contiguous tag `Algorithm 4.5.2 (5)`. -/
theorem algorithm_4_5_2_readoff (A : TwoSquaresAlgorithm p) :
    CrossingIndex A.state A.rStar A.j :=
  sorry

/-- Algorithm 4.5.2 (6): step 4 outputs the read-off values `r := state.r j` and
`t := state.t j`, and when the procedure terminates these satisfy `r² + t² = p`, the source's
required correctness claim. -/
theorem algorithm_4_5_2_correct (A : TwoSquaresAlgorithm p) :
    (A.state.r A.j) ^ 2 + (A.state.t A.j) ^ 2 = p :=
  sorry

/-- Algorithm 4.5.2 (7): the source's four-step procedure bundled against the owner. For every
`A : TwoSquaresAlgorithm p`, the stored data realizes all four source steps simultaneously: step 1
certifies the root `β` of `-1` (`A.root ^ 2 = -1`); step 2 gives the representative `b = rep β`
with `b < p` and `(b : ZMod p) = A.root`; step 3 fixes the thresholds `r* = t* = ⌊√p⌋ + 1` and
selects the Theorem 4.7 read-off index `j` with `Int.CrossingIndex A.state A.rStar A.j`; and step 4
outputs `state.r j`, `state.t j`. This is the source-semantic companion bundle exposing the steps
in the form later correctness proofs will consume. -/
theorem algorithm_4_5_2_steps (A : TwoSquaresAlgorithm p) :
    A.root ^ 2 = -1 ∧ A.b < p ∧ (A.b : ZMod p) = A.root
      ∧ A.rStar = (Nat.sqrt p : ℤ) + 1 ∧ A.tStar = (Nat.sqrt p : ℤ) + 1
      ∧ CrossingIndex A.state A.rStar A.j :=
  sorry

/-- Algorithm 4.5.2 (8): step 4's output concludes the source's effective version of Fermat's two
squares theorem — the algorithm yields a representation of the prime `p` as a sum of two squares,
`∃ a b : ℕ, a ^ 2 + b ^ 2 = p`. This is the source-facing corollary of the step-4 correctness
clause, compatible with the canonical existence owner `Nat.Prime.sq_add_sq`. -/
theorem algorithm_4_5_2_exists_sq_add_sq (A : TwoSquaresAlgorithm p) :
    ∃ a b : ℕ, a ^ 2 + b ^ 2 = p :=
  sorry

end Int

-- Canonical anchors for this item: the algorithm owner and its correctness theorem, the
-- Theorem 4.7 read-off rule and conclusion, the root of `-1` criterion, and the two-squares
-- existence theorem behind the output.
#check @Int.TwoSquaresAlgorithm
#check @Int.TwoSquaresAlgorithm.algorithm_correct
#check @Int.CrossingIndex
#check @Int.exists_thue
#check @ZMod.exists_sq_eq_neg_one_iff
#check @Nat.Prime.sq_add_sq

end


@[expose] public section

namespace ANT.Ch4

open ANTLocal ANTLocal.IntRAM

/-- Read the first row below floor(sqrt p)+1 for the given square root. -/
def twoSquaresOfRoot (p : ℕ) (root : ZMod p) : ℕ × ℤ :=
  let b := root.val
  let row := Euclid.row p b (effectiveThueIndex p b (Nat.sqrt p + 1))
  (row.r, row.t)

theorem twoSquaresOfRoot_spec (p : ℕ) (hp : Nat.Prime p) (hp4 : p % 4 = 1)
    (root : ZMod p) (hroot : root ^ 2 = -1) :
    let (r, t) := twoSquaresOfRoot p root
    (r : ℤ) ^ 2 + t ^ 2 = p := by
  have head (a b : ℕ) : ∃ L, Euclid.trace a b = ⟨a, 1, 0⟩ :: L := by
    by_cases h : b = 0
    · subst b
      simp [Euclid.trace]
    · rw [Euclid.trace, dif_neg h]
      exact ⟨_, rfl⟩
  have firstTwo (a b : ℕ) : ∃ L, Euclid.trace a b = ⟨a, 1, 0⟩ :: ⟨b, 0, 1⟩ :: L := by
    by_cases h : b = 0
    · subst b
      simp [Euclid.trace]
    · obtain ⟨L,hL⟩ := head b (a % b)
      rw [Euclid.trace, dif_neg h, hL, List.map_cons]
      simp
  let k := Nat.sqrt p + 1
  have hk : 0 < k := Nat.succ_pos _
  have main (b a : ℕ) (hba : b ≤ a) (hka : k ≤ a) (x y : ℤ) (hx : 0 ≤ x) (hy : 0 < y) :
      let j := effectiveThueIndex a b k
      let row := Euclid.row a b j
      let c := -row.s * x + row.t * y
      j < (Euclid.trace a b).length ∧ row.r < k ∧ 0 < |c| ∧
        (k : ℤ) * |c| ≤ (a : ℤ) * y + (b : ℤ) * x := by
    induction b using Nat.strong_induction_on generalizing a x y with
    | h b ih =>
      have ha : ¬ a < k := Nat.not_lt_of_ge hka
      by_cases hb : b < k
      · obtain ⟨L,hL⟩ := firstTwo a b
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
  letI : NeZero p := ⟨hp.ne_zero⟩
  let b := root.val
  let j := effectiveThueIndex p b k
  let w := Euclid.row p b j
  have hb : b < p := ZMod.val_lt root
  have hslt := Nat.sqrt_lt_self hp.one_lt
  obtain ⟨hj, hr, ht, hbound⟩ :=
    main b p hb.le (by dsimp [k]; omega) 0 1 (by norm_num) (by norm_num)
  change j < (Euclid.trace p b).length at hj
  change w.r < k at hr
  change 0 < |(-w.s * 0 + w.t * 1)| at ht
  change (k : ℤ) * |(-w.s * 0 + w.t * 1)| ≤ (p : ℤ) * 1 + (b : ℤ) * 0 at hbound
  simp only [mul_zero, zero_add, mul_one, add_zero] at ht hbound
  have hlen : 2 ≤ (Euclid.trace p b).length := by
    obtain ⟨L,hL⟩ := firstTwo p b
    simp [hL]
  have hbez := Euclid.trace_bezout p b hb.le j (by unfold Euclid.divisions; omega)
  change (p : ℤ) * w.s + (b : ℤ) * w.t = w.r at hbez
  have hz := congrArg (fun z : ℤ ↦ (z : ZMod p)) hbez
  have hres : (w.r : ZMod p) = root * (w.t : ZMod p) := by
    simpa [b, ZMod.natCast_zmod_val] using hz.symm
  have hdiv : (p : ℤ) ∣ (w.r : ℤ)^2 + w.t^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [hres, mul_pow, hroot]
    ring
  have hprod : (p : ℤ) < (k : ℤ)*k := by
    dsimp [k]
    exact_mod_cast Nat.lt_succ_sqrt p
  have htz : |w.t| ≤ (p.sqrt : ℤ) := by
    by_contra! hc
    have hkc : (k : ℤ) ≤ |w.t| := by dsimp [k]; omega
    have hnon : 0 ≤ (k : ℤ) := by positivity
    linarith [mul_le_mul_of_nonneg_left hkc hnon]
  have hrz : (w.r : ℤ) ≤ (p.sqrt : ℤ) := by dsimp [k] at hr; omega
  have hsquare : p.sqrt ^ 2 < p := by
    refine lt_of_le_of_ne (Nat.sqrt_le' p) ?_
    intro he
    have hd : p ∣ p.sqrt * p.sqrt := by rw [← pow_two, he]
    have hd' : p ∣ p.sqrt := (hp.dvd_mul.mp hd).elim id id
    have hspos : 0 < p.sqrt := by
      by_contra! h
      have h0 : p.sqrt = 0 := by omega
      rw [h0] at he
      simp at he
      exact hp.ne_zero he.symm
    exact (not_le_of_gt hslt) (Nat.le_of_dvd hspos hd')
  have hsqz : (p.sqrt : ℤ)^2 < p := by exact_mod_cast hsquare
  have hr2 : (w.r : ℤ)^2 ≤ (p.sqrt : ℤ)^2 := by
    exact pow_le_pow_left₀ (by positivity) hrz 2
  have ht2 : w.t^2 ≤ (p.sqrt : ℤ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg w.t) htz 2
  have hpos : 0 < (w.r : ℤ)^2 + w.t^2 := by
    nlinarith [sq_pos_of_ne_zero (abs_pos.mp ht), sq_nonneg (w.r : ℤ)]
  have hlt : (w.r : ℤ)^2 + w.t^2 < 2 * (p : ℤ) := by linarith
  obtain ⟨d, hd⟩ := hdiv
  have hpz : 0 < (p : ℤ) := by exact_mod_cast hp.pos
  have hdpos : 0 < d := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos hpz.le h
    omega
  have hdlt : d < 2 := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left h hpz.le]
  have hd1 : d = 1 := by omega
  change (w.r : ℤ)^2 + w.t^2 = p
  simpa only [hd1, mul_one] using hd

/-- The randomized program returns the actual Thue read-off associated with
its successful square-root trial. -/
theorem twoSquares_source_randomized_time :
    ∃ program : RandomIntRAM.Program, ∃ K : ℝ, 0 < K ∧ ∃ C d : ℕ, 0 < C ∧
      ∀ p : ℕ, Nat.Prime p → p % 4 = 1 →
        RandomIntRAM.ExpectedWithin program [(p : ℤ)]
          (fun output ↦ ∃ root : ZMod p, root ^ 2 = -1 ∧
            let (r, t) := twoSquaresOfRoot p root
            output = [(r : ℤ), t] ∧ (r : ℤ) ^ 2 + t ^ 2 = p)
          (ENNReal.ofReal (K * (bitLength p : ℝ) ^ 3)) C d := by
  sorry

end ANT.Ch4
