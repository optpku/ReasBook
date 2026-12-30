/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Review.CallCount

/-! Boundary cases of the existing encodings and call counter. -/
namespace CuttingStockProblem.Cells820.Review

theorem empty_meets {m : ℕ} (p : CuttingStockProblem m) :
    Fast820.Meets p [.halt] 1 0 ↔ ∀ i, p.demand i = 0 := by
  have run : FlatnessBits.run [.halt] (BitRun.input p) (Fast820.limit p 1 0) = some ([],1) := by
    simp [Fast820.limit,cutting_stock_log_factor,FlatnessBits.run,FlatnessBits.execute,
      FlatnessBits.advance]
  constructor
  · rintro ⟨bits,k,t,h,hu,ho⟩
    rw [run] at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    change some [] = some t at hu
    cases Option.some.inj hu
    have hh := (Fast820.coversRows_iff p []).mpr ho.1
    simpa [Fast820.coversRows,supplied] using hh
  intro h
  refine ⟨[],1,[],run,rfl,?_,?_⟩
  · rw [← Fast820.coversRows_iff]
    simp [Fast820.coversRows,h,supplied]
  intro y _
  rw [table_objective]
  exact Nat.zero_le _

theorem zero_jobs (p : CuttingStockProblem 0) : (jobs p).length = 6 := by
  let s : p.Roll := ⟨fun _ => 0,by simp [mem_cutting_patterns_iff]⟩
  have eq (t : p.Roll) : t = s := Subtype.ext (funext fun i => Fin.elim0 i)
  have h : anchors p = {s} := by
    ext t
    rw [eq t,Finset.mem_singleton]
    exact iff_of_true (anchor_of_unique p s (fun u _ => eq u)) rfl
  rw [jobs_length,h,Finset.card_singleton]
  decide

/-- In dimension zero every stock width is allowed. Both probes accept
the very first job, with no quantity variables or residual rolls. -/
theorem zero_run (p : CuttingStockProblem 0) (e : Bank 0) (ok : Certified e) :
    ∃ t s, solve p e = some (t,s) ∧ s.calls = 2 ∧ p.countRolls t = 0 := by
  have front : ∃ l, jobs p = ([],0) :: l := by
    unfold jobs
    rw [show (0+2)*2^0 = 1+1 by decide,plans,List.flatMap_cons]
    exact ⟨_,rfl⟩
  obtain ⟨l,eq⟩ := front
  have h0 : ([],0) ∈ jobs p := by rw [eq]; simp
  obtain ⟨a,k,hk,_,_,ans⟩ := call_spec p ([],0) 0 _ (for_job p e ok h0)
  cases a with
  | none =>
    apply False.elim
    apply ans
    apply (system_iff _ _ _).mpr
    exact ⟨fun _ => 0,fun _ _ => 0,by simp [Rows]⟩
  | some t =>
    have hit : tryJobs p e 0 (jobs p) = some (some t,⟨1,k⟩) := by
      rw [eq]; simp [tryJobs,hk]
    refine ⟨t,Stats.plus ⟨1,k⟩ ⟨1,k⟩,?_,rfl,?_⟩
    · rw [solve,show goal p = 0 by simp [goal]]
      change bisect p e 1 0 0 = _
      simp only [bisect,show (0+0)/2 = 0 by decide,hit]
      rfl
    have h : Good p 0 t := ans
    exact Nat.eq_zero_of_le_zero (by simpa only [table_objective] using h.2)

/-- The input parameter in Fast820 includes stock and item widths. The
maximum coefficient in the pattern matrix need not grow with it. -/
def scaled (n : ℕ) : CuttingStockProblem 1 :=
  ⟨fun _ => n+2,2*n+3,fun _ => 1,fun _ => by change 0 < n+2; omega,fun _ => by change n+2 ≤ 2*n+3; omega⟩

theorem scaled_entries (n : ℕ) :
    (scaled n).largestEntry = 2*n+3 ∧
    ∀ s : Fin 1 → ℕ, s ∈ cutting_patterns (scaled n).stockWidth (scaled n).width ↔ s 0 ≤ 1 := by
  constructor
  · simp [largestEntry,scaled,Finset.univ_unique]; omega
  intro s
  rw [mem_cutting_patterns_iff]
  simp only [Fin.sum_univ_one,scaled]
  constructor
  · intro h
    by_contra! bad
    nlinarith
  intro h
  nlinarith

/-- Changing the common width unit preserves the pattern set. No claim
about the running time of converting rational input is involved. -/
theorem rational_scale {m : ℕ} (W : ℚ) (w : Fin m → ℚ) (u : ℚ)
    (hu : 0 < u) (p : CuttingStockProblem m) (hW : (p.stockWidth : ℚ) = u*W)
    (hw : ∀ i, (p.width i : ℚ) = u*w i) (s : Fin m → ℕ) :
    s ∈ cutting_patterns p.stockWidth p.width ↔ ∑ i, w i * (s i : ℚ) ≤ W := by
  rw [mem_cutting_patterns_iff,← mul_le_mul_iff_right₀ hu,Finset.mul_sum,← hW]
  simp_rw [← mul_assoc,← hw]
  norm_cast

/-- Every positive rational width instance admits integer units with the
same patterns. This only establishes semantic coverage, not bit costs. -/
theorem integer_units {m : ℕ} (W : ℚ) (w : Fin m → ℚ) (b : Fin m → ℕ)
    (hW : 0 ≤ W) (pos : ∀ i, 0 < w i) (fits : ∀ i, w i ≤ W) :
    ∃ (p : CuttingStockProblem m) (u : ℕ), 0 < u ∧ p.demand = b ∧
      (p.stockWidth : ℚ) = u * W ∧ (∀ i, (p.width i : ℚ) = u * w i) ∧
      ∀ s : Fin m → ℕ, s ∈ cutting_patterns p.stockWidth p.width ↔
        ∑ i, w i * (s i : ℚ) ≤ W := by
  let a : Option (Fin m) → ℚ := fun i => i.elim W w
  let u := ∏ i, (a i).den
  have hu : 0 < u := Finset.prod_pos fun i _ => (a i).den_pos
  have h : ∀ i, ∃ t : ℕ, (t : ℚ) = u * a i := by
    intro i
    obtain ⟨k,hk⟩ := Finset.dvd_prod_of_mem (fun i => (a i).den) (Finset.mem_univ i)
    change u = _ at hk
    have hz : 0 ≤ (a i).num := Rat.num_nonneg.mpr (by
      cases i with
      | none => exact hW
      | some i => exact (pos i).le)
    refine ⟨k * (a i).num.toNat,?_⟩
    rw [hk,Nat.cast_mul,Nat.cast_mul,← Int.cast_natCast (Int.toNat _),Int.toNat_of_nonneg hz]
    conv => rhs; rhs; rw [← Rat.num_div_den (a i)]
    have ne : ((a i).den : ℚ) ≠ 0 := by exact_mod_cast (a i).den_nz
    field_simp
  choose t ht using h
  have he : (t none : ℚ) = u * W := ht none
  have hw (i) : (t (some i) : ℚ) = u * w i := ht (some i)
  have hu' : (0:ℚ) < u := by exact_mod_cast hu
  have hp (i) : 0 < t (some i) := by
    exact_mod_cast (show (0:ℚ) < t (some i) by rw [hw]; exact mul_pos hu' (pos i))
  have hl (i) : t (some i) ≤ t none := by
    exact_mod_cast (show (t (some i) : ℚ) ≤ t none by
      rw [hw,he]; exact mul_le_mul_of_nonneg_left (fits i) hu'.le)
  let p : CuttingStockProblem m := ⟨fun i => t (some i),t none,b,hp,hl⟩
  exact ⟨p,u,hu,rfl,he,hw,rational_scale W w u hu' p he hw⟩

/-- For the call-count example the largest pattern coordinate is itself
the full stock width, so the distinction in scaled_entries disappears. -/
theorem wide_entries (n : ℕ) :
    (wide n).largestEntry = 3*2^n ∧
    IsGreatest (Set.range fun s : (wide n).Roll => s.val 0) (wide n).largestEntry ∧
    cutting_stock_log_factor (wide n).largestEntry = (if n = 0 then 3 else n+2) := by
  have eq : (wide n).largestEntry = 3*2^n := by
    have hp : 1 ≤ 3 * 2^n := Nat.succ_le_of_lt (by positivity)
    simp [largestEntry,wide,Finset.univ_unique,max_eq_left hp]
  refine ⟨eq,⟨⟨⟨fun _ => 3*2^n,by simp [mem_cutting_patterns_iff,wide]⟩,eq.symm⟩,
      ?_⟩,?_⟩
  · rintro _ ⟨s,rfl⟩; exact (wide n).roll_le s 0
  unfold cutting_stock_log_factor
  rw [eq]
  cases n with
  | zero => decide
  | succ n =>
    have hp : 0 < 2^n := by positivity
    rw [if_neg (Nat.succ_ne_zero _)]
    apply congrArg Nat.succ
    rw [Nat.log2_eq_iff (by omega)]
    simp only [pow_succ]
    omega

end CuttingStockProblem.Cells820.Review
