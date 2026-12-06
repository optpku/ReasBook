/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.DdfPowerWindow
import Mathlib.Tactic

@[expose] public section
namespace ANTLocal.Ch20.DdfFullSweepLower
open ANTLocal.Computation.FieldRAM ANTLocal.Ch20.FrobeniusMachine Polynomial

private noncomputable def squareList {F : Type*} [Field F] (f h : F[X]) (q : ℕ) :
    ℕ → F[X] → List F[X]
  | 0,_ => []
  | n+1,x => x :: squareList f h q n ((x*x*PowerControl.bitFactor h q n) %ₘ f)

private theorem source_step {F : Type*} [Field F] (f h x : F[X]) (q j : ℕ) :
    (if q.testBit j then (((x*x)%ₘf)*h)%ₘf else (x*x)%ₘf) =
      (x*x*PowerControl.bitFactor h q j)%ₘf := by
  have lt := Nat.mod_lt (q/2^j) (by decide : 0<2)
  rcases show (q/2^j)%2=0 ∨ (q/2^j)%2=1 by omega with eq|eq
  · simp [Nat.testBit_eq_decide_div_mod_eq,eq,PowerControl.bitFactor,PowerControl.bitAt]
  · simp [Nat.testBit_eq_decide_div_mod_eq,eq,PowerControl.bitFactor,PowerControl.bitAt]
    by_cases mf : f.Monic
    · apply modByMonic_eq_of_dvd_sub mf
      rw [←sub_mul]
      exact dvd_mul_of_dvd_left (dvd_modByMonic_sub _ _) h
    · simp [modByMonic_eq_of_not_monic _ mf]

private theorem list_source {F : Type*} [Field F] (f h : F[X]) (q : ℕ) :
    modularPowerSquareInputs f h q=squareList f h q (Nat.size q-1) h := by
  let step := fun (acc : F[X] × List F[X]) (j : ℕ) =>
    let sq:=(acc.1*acc.1)%ₘf
    (if q.testBit j then (sq*h)%ₘf else sq,acc.1::acc.2)
  have eq (n : ℕ) (x : F[X]) (seen : List F[X]) :
      (((List.range n).reverse.foldl step (x,seen)).2).reverse=seen.reverse++squareList f h q n x := by
    induction n generalizing x seen with
    | zero => simp [squareList]
    | succ n ih =>
      simp only [List.range_succ,List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.singleton_append,List.foldl_cons,squareList]
      change (((List.range n).reverse.foldl step (_,x::seen)).2).reverse=_
      rw [ih]
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
      rw [source_step]
  exact (eq (Nat.size q-1) h []).trans (List.nil_append _)

private theorem squareList_length {F : Type*} [Field F] (f h : F[X]) (q n : ℕ) (x : F[X]) :
    (squareList f h q n x).length=n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [squareList,ih]

private theorem schedule_at {F : Type*} [Field F] (code : Program) (input : Input F)
    (entry d q : ℕ) (f h : F[X])
    (fetch : ∀ k<147,code[entry+k]?=(modularPowerCode entry)[k]?)
    (hd : 0<d) (monic : f.Monic) (deg : f.natDegree=d) (dh : h.natDegree<d)
    (n t : ℕ) (x : F[X]) (dx : x.natDegree<d)
    (pc : (run code input t).pc=entry) (live : (run code input t).status=.running)
    (regs : PowerRegs (run code input t) d q (powerMask n))
    (banks : PowerBanks (run code input t) d f h x) (i : ℕ) (hi : i<n) :
    Nonempty (SquareWindow code input
      ((squareList f h q n x)[i]'(by rw [squareList_length];exact hi)) d
      (t+i*powerRoundFuel d+12+2+10*d+1+8)) := by
  induction n generalizing t x i with
  | zero => omega
  | succ n ih =>
    have pos : powerMask (n+1)≠0 := pow_ne_zero _ (by decide)
    cases i with
    | zero =>
      simpa [squareList] using power_digit_square_window code input t entry d q (powerMask (n+1)) f h x fetch pc live regs pos banks
    | succ i =>
      have half : powerMask (n+1)/2=powerMask n := by
        cases n with
        | zero => decide
        | succ n => exact PowerControl.mask_half n
      let y:=(x*x*PowerControl.bitFactor h q n)%ₘf
      obtain ⟨pc',live',regs',banks',_⟩ := powerIteration_framed_correct code input t entry d q
        (powerMask (n+1)) f h x fetch pc live regs pos banks hd monic deg dh dx
      rw [half] at regs'
      have dy : y.natDegree<d := deg ▸ natDegree_modByMonic_lt _ monic (fun eq => by simp [eq] at deg;omega)
      have b : PowerBanks (run code input (t+powerRoundFuel d)) d f h y := banks'
      have res := ih (t+powerRoundFuel d) y dy pc' live' regs' b i (by omega)
      simpa only [squareList,List.getElem_cons_succ,Nat.add_mul,Nat.one_mul,
        Nat.add_assoc,Nat.add_right_comm,Nat.add_comm] using res

private theorem first_bit {q : ℕ} (hq : 0<q) (n : ℕ) (sz : Nat.size q=n+1) :
    (q / 2^n)%2=1 := by
  have lo : 2^n≤q := Nat.lt_size.mp (by omega)
  have hi : q<2*2^n := by simpa [sz,pow_succ,Nat.mul_comm] using Nat.lt_size_self q
  have a : 1 ≤ q / 2^n := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using lo)
  have b : q / 2^n < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr hi
  rw [show q/2^n=1 by omega]

/-- The binary modular powering body in an actual FieldRAM run witnesses
every square named in the source schedule, including both coefficient
indices, before control returns from that powering call. -/
theorem power_source_square_windows {F : Type*} [Field F] (code : Program) (input : Input F)
    (time entry d q : ℕ) (f h : F[X])
    (fetch : ∀ k<147,code[entry+k]?=(modularPowerCode entry)[k]?)
    (hd : 0<d) (hq : 0<q) (monic : f.Monic) (deg : f.natDegree=d) (dh : h.natDegree<d)
    (pc : (run code input time).pc=entry) (live : (run code input time).status=.running)
    (regs : PowerRegs (run code input time) d q (powerMask (Nat.size q)))
    (banks : PowerBanks (run code input time) d f h 1) :
    ∃ start : Fin (modularPowerSquareInputs f h q).length → ℕ,
      (∀ k, Nonempty (SquareWindow code input ((modularPowerSquareInputs f h q).get k) d (start k))) ∧
      (∀ k, start k + d*(12+7*d) ≤ time+Nat.size q*powerRoundFuel d+2) ∧
      (∀ i j, i<j → start i+d*(12+7*d) ≤ start j) ∧
      (∀ k, time ≤ start k) := by
  classical
  obtain ⟨n,sz⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.size_pos.mpr hq))
  have bit := first_bit hq n sz
  rw [sz] at regs
  obtain ⟨pc',live',regs',banks',_⟩ := powerIteration_framed_correct code input time entry d q
    (powerMask (n+1)) f h 1 fetch pc live regs (pow_ne_zero _ (by decide)) banks hd monic deg dh (by simpa using hd)
  have half : powerMask (n+1)/2=powerMask n := by
    cases n with
    | zero => decide
    | succ n => exact PowerControl.mask_half n
  rw [half] at regs'
  have reduced : h%ₘf=h := (modByMonic_eq_self_iff monic).2 (degree_lt_degree (deg ▸ dh))
  have b : PowerBanks (run code input (time+powerRoundFuel d)) d f h h := by
    simpa [powerMask,bit,reduced] using banks'
  rw [list_source,sz,Nat.succ_sub_one]
  let xs:=squareList f h q n h
  let R:=powerRoundFuel d
  let win := fun (i : Fin xs.length) => time+R+i.val*R+12+2+10*d+1+8
  have fits : 12+2+10*d+1+8+d*(12+7*d) ≤ R := by
    dsimp [R,powerRoundFuel]
    omega
  refine ⟨win,?_,?_,?_,?_⟩
  · intro i
    have li : i.val<n := by simpa only [squareList_length] using i.isLt
    exact (schedule_at code input entry d q f h fetch hd monic deg dh n
      (time+R) h dh pc' live' regs' b i.val li)
  · intro i
    have li : i.val<n := by simpa only [squareList_length] using i.isLt
    have shifted := Nat.mul_le_mul_right R (show i.val+1≤n by omega)
    change win i + d*(12+7*d) ≤ time+(n+1)*R+2
    dsimp only [win]
    rw [Nat.add_mul,Nat.one_mul] at shifted ⊢
    omega
  · intro i j lt
    have shifted := Nat.mul_le_mul_right R (show i.val+1≤j.val from lt)
    rw [Nat.add_mul,Nat.one_mul] at shifted
    dsimp [win]
    omega

  · intro k
    dsimp [win]
    omega

/-- The binary modular powering body in an actual FieldRAM run witnesses
every square named in the source schedule, including both coefficient
indices, before control returns from that powering call. -/
theorem power_source_square_instructions {F : Type*} [Field F] (code : Program) (input : Input F)
    (time entry d q : ℕ) (f h : F[X])
    (fetch : ∀ k<147,code[entry+k]?=(modularPowerCode entry)[k]?)
    (hd : 0<d) (hq : 0<q) (monic : f.Monic) (deg : f.natDegree=d) (dh : h.natDegree<d)
    (pc : (run code input time).pc=entry) (live : (run code input time).status=.running)
    (regs : PowerRegs (run code input time) d q (powerMask (Nat.size q)))
    (banks : PowerBanks (run code input time) d f h 1) :
    DenseSquareInstructions code input d (time+Nat.size q*powerRoundFuel d+2)
      (modularPowerSquareInputs f h q) := by
  obtain ⟨start,windows,ends,separate,_⟩ := power_source_square_windows code input time entry d q f h
    fetch hd hq monic deg dh pc live regs banks
  exact dense_square_windows code input d _ _ start (fun k => Classical.choice (windows k)) ends separate

end ANTLocal.Ch20.DdfFullSweepLower
