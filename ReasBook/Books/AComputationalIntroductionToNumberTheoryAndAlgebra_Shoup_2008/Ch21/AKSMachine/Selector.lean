/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.OrderScan
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Theorem_4_1_2
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Remark_21_2_1_Admissibility
import Mathlib.Tactic.IntervalCases

/-! The AKS candidate selector reads the little-endian input bits, accumulates
the residue and a saturated comparison value, and runs bounded Euclid followed
by the verified multiplicative-order scan. -/

@[expose] public section
namespace AKS.SelectorRAM
open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety

abbrev InputBase : ℕ := 50
abbrev InputLength : ℕ := 51
abbrev OrderBound : ℕ := 53
abbrev Selected : ℕ := 54
abbrev Residue : ℕ := 55
abbrev WorkLo : ℕ := 400
abbrev WorkHi : ℕ := 469

abbrev Preserved (i : ℕ) : Prop := i ≠ Selected ∧ i ≠ Residue ∧ (i < WorkLo ∨ WorkHi < i)

def Safe (K : ℕ) (m : Memory) : Prop := ∀ i, (m i).natAbs ≤ K

structure Trace (P : Program) (s z : State) (t K : ℕ) (kept : ℕ → Prop := Preserved) : Prop where
  executed : run P s t = some z
  bounded : ∀ u ≤ t, ∀ w, run P s u = some w → Safe K w.memory
  frame : ∀ i, kept i → z.memory i = s.memory i

theorem run_compose (P : Program) (s : State) (t u : ℕ) :
    run P s (t+u)=(run P s t).bind (fun mid => run P mid u) := by
  induction u with
  | zero => cases run P s t <;> rfl
  | succ u ih => rw [Nat.add_succ,run,ih]; simp [run,Option.bind_assoc]

theorem Trace.trans {P : Program} {s m z : State} {t u K : ℕ}
    {kept : ℕ→Prop} (a : Trace P s m t K kept) (b : Trace P m z u K kept) :
    Trace P s z (t+u) K kept := by
  refine ⟨?_,?_,fun i h => (b.frame i h).trans (a.frame i h)⟩
  · rw [run_compose,a.executed]
    exact b.executed
  · intro v hv w ran
    by_cases small : v≤t
    · exact a.bounded v small w ran
    · rw [show v=t+(v-t) by omega,run_compose,a.executed] at ran
      exact b.bounded _ (by omega) w ran

theorem Trace.last {P : Program} {s z : State} {t K : ℕ} {kept : ℕ→Prop} (h : Trace P s z t K kept) :
    Safe K z.memory := h.bounded t le_rfl z h.executed

theorem Trace.weaken {P : Program} {s z : State} {t K : ℕ} {f g : ℕ→Prop}
    (h : Trace P s z t K f) (imp : ∀ i, g i → f i) : Trace P s z t K g :=
  ⟨h.executed,h.bounded,fun i hi => h.frame i (imp i hi)⟩

theorem one_trace {kept : ℕ→Prop} (P : Program) (s z : State) (K : ℕ) (work : step P s=some z)
    (bs : Safe K s.memory) (bz : Safe K z.memory) (frame : ∀ i, kept i → z.memory i=s.memory i) :
    Trace P s z 1 K kept := by
  have ran : run P s 1=some z := work
  refine ⟨ran,?_,frame⟩
  intro u hu w p
  interval_cases u
  · cases p
    exact bs
  · rw [ran] at p
    cases p
    exact bz

def At (P : Program) (pc : ℕ) (block : Program) : Prop :=
  ∀ i < block.length, P.getD (pc+i) .halt = block.getD i .halt

theorem at_append {P : Program} {pc : ℕ} {a b : Program}
    (h : At P pc (a++b)) : At P pc a ∧ At P (pc+a.length) b := by
  constructor
  · intro i hi
    have x := h i (by simp;omega)
    simpa [List.getD_eq_getElem?_getD,List.getElem?_append_left hi] using x
  · intro i hi
    have x := h (a.length+i) (by simp;omega)
    simpa [List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left,Nat.add_assoc] using x

abbrev setMemory (m : Memory) (d : ℕ) (v : ℤ) := Function.update m d v

theorem safe_update {K d : ℕ} {m : Memory} {v : ℤ}
    (s : Safe K m) (bound : v.natAbs ≤ K) : Safe K (setMemory m d v) := by
  intro i
  by_cases eq : i=d
  · subst i
    simpa only [Function.update_self] using bound
  · change (Function.update m d v i).natAbs≤K
    rw [Function.update_of_ne eq]
    exact s i

theorem excludedWrite {d i : ℕ} (allow : d=Selected ∨ d=Residue ∨ WorkLo≤d ∧ d≤WorkHi)
    (hi : Preserved i) : i≠d := by
  obtain ⟨one,two,more⟩ := hi
  dsimp only [WorkLo,WorkHi,Selected,Residue] at *
  rcases allow with eq|allow
  · omega
  · rcases allow with eq|⟨lo,up⟩
    · omega
    · omega

theorem arith_trace {P : Program} {kept : ℕ→Prop} {pc dest K : ℕ} {m : Memory}
    {a b : Operand} {op : Arithmetic} {x y v : ℤ}
    (site : P.getD pc .halt = .arithmetic op a b (.direct dest))
    (ax : ANTLocal.IntRAM.read m a=some x) (by_ : ANTLocal.IntRAM.read m b=some y)
    (spec : arithmetic op x y=some v)
    (safe : Safe K m) (bound : v.natAbs≤K)
    (allow : ¬ kept dest) :
    Trace P ⟨pc,m⟩ ⟨pc+1,setMemory m dest v⟩ 1 K kept := by
  apply one_trace
  · unfold step
    simp [-List.getD_eq_getElem?_getD,site,ax,by_,spec,address,setMemory]
  · exact safe
  · exact safe_update safe bound
  · intro i hi
    have neq : i ≠ dest := fun eq => allow (eq ▸ hi)
    exact Function.update_of_ne neq _ _

theorem branch_trace {P : Program} {kept : ℕ→Prop} {pc target K : ℕ} {m : Memory}
    {a b : Operand} {op : Comparison} {x y : ℤ}
    (site : P.getD pc .halt = .branch op a b target)
    (ax : ANTLocal.IntRAM.read m a=some x) (by_ : ANTLocal.IntRAM.read m b=some y)
    (safe : Safe K m) :
    Trace P ⟨pc,m⟩ ⟨if comparison op x y then target else pc+1,m⟩ 1 K kept := by
  apply one_trace
  · unfold step
    simp [-List.getD_eq_getElem?_getD,site,ax,by_]
  · exact safe
  · exact safe
  · intros
    rfl

abbrev mov (d : ℕ) (o : Operand) : Instruction :=
  .arithmetic .add o (.constant 0) (.direct d)

abbrev jump (target : ℕ) : Instruction :=
  .branch .eq (.constant 0) (.constant 0) target

theorem jump_trace {P : Program} {kept : ℕ→Prop} {pc target K : ℕ} {m : Memory}
    (site : P.getD pc .halt=jump target) (safe : Safe K m) :
    Trace P ⟨pc,m⟩ ⟨target,m⟩ 1 K kept := by
  simpa [comparison] using branch_trace site (x:=0) (y:=0) rfl rfl safe

theorem mov_nat_trace {P : Program} {kept : ℕ→Prop} {pc d K v : ℕ} {m : Memory} {src : Operand}
    (site : P.getD pc .halt=mov d src)
    (value : ANTLocal.IntRAM.read m src=some (v : ℤ))
    (safe : Safe K m) (bound : v≤K)
    (writable : ¬ kept d) :
    Trace P ⟨pc,m⟩ ⟨pc+1,setMemory m d (v : ℤ)⟩ 1 K kept := by
  apply arith_trace site value rfl _ safe _ writable
  · simp [arithmetic]
  · simpa only [Int.natAbs_natCast] using bound

theorem fdiv_nat {x y : ℕ} (hy : 0<y) :
    arithmetic .div (x : ℤ) (y : ℤ)=some ((x/y:ℕ):ℤ) := by
  unfold arithmetic
  have h : (y:ℤ)≠0 := by exact_mod_cast hy.ne'
  rw [if_neg h,Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg _),←Int.natCast_ediv]

theorem add_nat_trace {P : Program} {kept : ℕ→Prop} {pc d K x y : ℕ} {m : Memory}
    {a b : Operand} (site : P.getD pc .halt = .arithmetic .add a b (.direct d))
    (ax : ANTLocal.IntRAM.read m a=some (x : ℤ))
    (by_ : ANTLocal.IntRAM.read m b=some (y : ℤ))
    (safe : Safe K m) (bound : x+y≤K) (writable : ¬ kept d) :
    Trace P ⟨pc,m⟩ ⟨pc+1,setMemory m d ((x+y:ℕ) : ℤ)⟩ 1 K kept := by
  apply arith_trace site ax by_ _ safe _ writable
  · simp [arithmetic]
  · simpa only [Int.natAbs_natCast] using bound

theorem mul_nat_trace {P : Program} {kept : ℕ→Prop} {pc d K x y : ℕ} {m : Memory}
    {a b : Operand} (site : P.getD pc .halt = .arithmetic .mul a b (.direct d))
    (ax : ANTLocal.IntRAM.read m a=some (x : ℤ))
    (by_ : ANTLocal.IntRAM.read m b=some (y : ℤ))
    (safe : Safe K m) (bound : x*y≤K) (writable : ¬ kept d) :
    Trace P ⟨pc,m⟩ ⟨pc+1,setMemory m d ((x*y:ℕ) : ℤ)⟩ 1 K kept := by
  apply arith_trace site ax by_ _ safe _ writable
  · simp [arithmetic]
  · simpa only [Int.natAbs_natCast] using bound

theorem sub_nat_trace {P : Program} {kept : ℕ→Prop} {pc d K x y : ℕ} {m : Memory}
    {a b : Operand} (site : P.getD pc .halt = .arithmetic .sub a b (.direct d))
    (ax : ANTLocal.IntRAM.read m a=some (x : ℤ))
    (by_ : ANTLocal.IntRAM.read m b=some (y : ℤ))
    (le : y≤x) (safe : Safe K m) (bound : x-y≤K) (writable : ¬ kept d) :
    Trace P ⟨pc,m⟩ ⟨pc+1,setMemory m d ((x-y:ℕ) : ℤ)⟩ 1 K kept := by
  apply arith_trace site ax by_ _ safe _ writable
  · simp [arithmetic,Int.ofNat_sub le]
  · simpa only [Int.natAbs_natCast] using bound

theorem div_nat_trace {P : Program} {kept : ℕ→Prop} {pc d K x y : ℕ} {m : Memory}
    {a b : Operand} (site : P.getD pc .halt = .arithmetic .div a b (.direct d))
    (ax : ANTLocal.IntRAM.read m a=some (x : ℤ))
    (by_ : ANTLocal.IntRAM.read m b=some (y : ℤ))
    (pos : 0<y) (safe : Safe K m) (bound : x/y≤K) (writable : ¬ kept d) :
    Trace P ⟨pc,m⟩ ⟨pc+1,setMemory m d ((x/y:ℕ) : ℤ)⟩ 1 K kept := by
  apply arith_trace site ax by_ (fdiv_nat pos) safe _ writable
  simpa only [Int.natAbs_natCast] using bound

abbrev Trial : ℕ := 440
abbrev TrialResidue : ℕ := 441
abbrev GcdValue : ℕ := 408

abbrev GcdFrame (i : ℕ) : Prop := i < 408 ∨ 411 < i

def gcdLoopCode (pc exit : ℕ) : Program :=
  [.branch .eq (.direct 409) (.constant 0) exit,
   .arithmetic .div (.direct 408) (.direct 409) (.direct 410),
   .arithmetic .mul (.direct 410) (.direct 409) (.direct 410),
   .arithmetic .sub (.direct 408) (.direct 410) (.direct 411),
   mov 408 (.direct 409), mov 409 (.direct 411), jump pc]

def gcdCode (pc exit : ℕ) : Program :=
  [mov 408 (.direct Trial), mov 409 (.direct TrialResidue)] ++ gcdLoopCode (pc+2) exit

private theorem gcdLoop_run {P : Program} {pc exit a b K : ℕ} {m : Memory}
    (placed : At P pc (gcdLoopCode pc exit))
    (ma : m 408=(a:ℤ)) (mb : m 409=(b:ℤ)) (safe : Safe K m)
    (ab : a≤K) (bb : b≤K) :
    ∃ t ≤ 7*b+1, ∃ out, Trace P ⟨pc,m⟩ ⟨exit,out⟩ t K GcdFrame ∧
      out 408=(Nat.gcd a b : ℤ) := by
  induction b using Nat.strong_induction_on generalizing m a with
  | h b ih =>
    have site0 := placed 0 (by simp [gcdLoopCode])
    have site1 := placed 1 (by simp [gcdLoopCode])
    have site2 := placed 2 (by simp [gcdLoopCode])
    have site3 := placed 3 (by simp [gcdLoopCode])
    have site4 := placed 4 (by simp [gcdLoopCode])
    have site5 := placed 5 (by simp [gcdLoopCode])
    have site6 := placed 6 (by simp [gcdLoopCode])
    simp only [gcdLoopCode,List.getD_cons_zero,List.getD_cons_succ,Nat.add_zero] at site0 site1 site2 site3 site4 site5 site6
    have result := branch_trace (kept:=GcdFrame) site0 (by simpa [ANTLocal.IntRAM.read] using mb) rfl safe
    by_cases zero : b=0
    · subst b
      refine ⟨1, by omega, m, ?_, ?_⟩
      · simpa [comparison] using result
      · simpa using ma
    have pos : 0 < b := Nat.pos_of_ne_zero zero
    have start : Trace P ⟨pc,m⟩ ⟨pc+1,m⟩ 1 K GcdFrame := by
      simpa [comparison,zero] using result
    let q := a/b
    let product := q*b
    let r := a% b
    have qbound : q≤K := (Nat.div_le_self a b).trans ab
    have prodle : product≤a := Nat.div_mul_le_self a b
    have prodbound : product≤K := prodle.trans ab
    have rsmall : r < b := Nat.mod_lt _ pos
    have rbound : r≤K := rsmall.le.trans bb
    have residue : a-product=r := by
      dsimp [product,q,r]
      have eq := Nat.mod_add_div a b
      rw [Nat.mul_comm b (a/b)] at eq
      omega
    let m1 := setMemory m 410 (q:ℤ)
    let m2 := setMemory m1 410 (product:ℤ)
    let m3 := setMemory m2 411 (r:ℤ)
    let m4 := setMemory m3 408 (b:ℤ)
    let m5 := setMemory m4 409 (r:ℤ)
    have s1 : Trace P ⟨pc+1,m⟩ ⟨pc+2,m1⟩ 1 K GcdFrame := by
      exact div_nat_trace site1 (by simpa [ANTLocal.IntRAM.read] using ma) (by simpa [ANTLocal.IntRAM.read] using mb) pos
        start.last qbound (by decide)
    have s2 : Trace P ⟨pc+2,m1⟩ ⟨pc+3,m2⟩ 1 K GcdFrame := by
      exact mul_nat_trace site2 (by simp [ANTLocal.IntRAM.read,m1]) (by simpa [ANTLocal.IntRAM.read,m1] using mb)
        s1.last prodbound (by decide)
    have s3 : Trace P ⟨pc+3,m2⟩ ⟨pc+4,m3⟩ 1 K GcdFrame := by
      have work := sub_nat_trace (kept:=GcdFrame) site3
        (by simpa [ANTLocal.IntRAM.read,m2,m1] using ma) (by simp [ANTLocal.IntRAM.read,m2]) prodle s2.last
        (residue.symm ▸ rbound) (by decide : ¬ GcdFrame 411)
      simpa only [residue,m3] using work
    have s4 : Trace P ⟨pc+4,m3⟩ ⟨pc+5,m4⟩ 1 K GcdFrame := by
      exact mov_nat_trace site4 (by simpa [ANTLocal.IntRAM.read,m3,m2,m1] using mb)
        s3.last bb (by decide)
    have s5 : Trace P ⟨pc+5,m4⟩ ⟨pc+6,m5⟩ 1 K GcdFrame := by
      exact mov_nat_trace site5 (by simp [ANTLocal.IntRAM.read,m4,m3])
        s4.last rbound (by decide)
    have s6 : Trace P ⟨pc+6,m5⟩ ⟨pc,m5⟩ 1 K GcdFrame := jump_trace site6 s5.last
    obtain ⟨t, ht, out, tail, hout⟩ := ih r rsmall
      (by simp [m5,m4]) (by simp [m5]) s6.last bb rbound
    refine ⟨7+t, by omega, out, ?_, ?_⟩
    · exact (start.trans (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6)))))).trans tail
    · rw [hout, Nat.gcd_comm a b, Nat.gcd_rec b a, Nat.gcd_comm (a%b) b]

theorem gcd_run {P : Program} {pc exit a b K : ℕ} {m : Memory}
    (placed : At P pc (gcdCode pc exit))
    (ma : m Trial=(a:ℤ)) (mb : m TrialResidue=(b:ℤ)) (safe : Safe K m) :
    ∃ t ≤ 7*b+3, ∃ out, Trace P ⟨pc,m⟩ ⟨exit,out⟩ t K GcdFrame ∧
      out GcdValue=(Nat.gcd a b : ℤ) := by
  obtain ⟨entry,loop⟩ := at_append placed
  have site0  := entry 0 (by decide)
  have site1  := entry 1 (by decide)
  simp only [List.getD_cons_zero,List.getD_cons_succ,Nat.add_zero] at site0 site1
  have ab : a≤K := by simpa only [ma,Int.natAbs_natCast] using safe Trial
  have bb : b≤K := by simpa only [mb,Int.natAbs_natCast] using safe TrialResidue
  let m1 := setMemory m 408 (a:ℤ)
  let m2 := setMemory m1 409 (b:ℤ)
  have s0 : Trace P ⟨pc,m⟩ ⟨pc+1,m1⟩ 1 K GcdFrame :=
    mov_nat_trace site0 (by simpa [ANTLocal.IntRAM.read] using ma) safe ab (by decide)
  have s1 : Trace P ⟨pc+1,m1⟩ ⟨pc+2,m2⟩ 1 K GcdFrame :=
    mov_nat_trace site1 (by simpa [ANTLocal.IntRAM.read,m1] using mb) s0.last bb (by decide)
  obtain ⟨t, ht, out, tail, hout⟩ := gcdLoop_run loop
    (by simp [m2,m1]) (by simp [m2]) s1.last ab bb
  exact ⟨2+t,by omega,out,(s0.trans s1).trans tail,hout⟩

abbrev CapValue : ℕ := 402

structure Digits (n base : ℕ) (m : Memory) : Prop where
  ptr : m InputBase=(base:ℤ)
  size : m InputLength=(n.size:ℤ)
  degree : m OrderBound=((4*n.size^2:ℕ):ℤ)
  high : 469 < base
  bit : ∀ i < n.size, m (base+i)=((n / 2^i % 2 : ℕ):ℤ)

theorem Digits.frame {n base : ℕ} {m w : Memory} (data : Digits n base m)
    (same : ∀ i, Preserved i → w i = m i) : Digits n base w := by
  exact ⟨(same _ (by decide)).trans data.ptr, (same _ (by decide)).trans data.size,
    (same _ (by decide)).trans data.degree, data.high,
    fun i il => (same _ (by rcases data with ⟨_,_,_,large,_⟩
                            simp [Preserved, Selected, Residue, WorkLo, WorkHi]; omega)).trans (data.bit i il)⟩

abbrev FoldFrame (i : ℕ) : Prop := (i < 400 ∨ 407 < i) ∧ i≠TrialResidue

theorem fold_preserved {i : ℕ} (h : Preserved i) : FoldFrame i := by
  simp only [Preserved, WorkLo, WorkHi] at h
  unfold FoldFrame TrialResidue
  exact ⟨h.2.2.imp id (fun h => by omega), fun eq => by have := h.2.2; omega⟩

def foldLoopCode (pc exit : ℕ) : Program :=
  [.branch .eq (.direct 400) (.constant 0) exit,
   .arithmetic .sub (.direct 400) (.constant 1) (.direct 400),
   .arithmetic .add (.direct InputBase) (.direct 400) (.direct 403),
   mov 403 (.indirect 403),
   .arithmetic .mul (.constant 2) (.direct TrialResidue) (.direct 404),
   .arithmetic .add (.direct 404) (.direct 403) (.direct 404),
   .arithmetic .div (.direct 404) (.direct Trial) (.direct 405),
   .arithmetic .mul (.direct 405) (.direct Trial) (.direct 405),
   .arithmetic .sub (.direct 404) (.direct 405) (.direct TrialResidue),
   .arithmetic .mul (.constant 2) (.direct CapValue) (.direct CapValue),
   .arithmetic .add (.direct CapValue) (.direct 403) (.direct CapValue),
   .branch .lt (.direct CapValue) (.direct 407) pc,
   mov CapValue (.direct 407),
   jump pc]

def foldCode (pc exit : ℕ) : Program :=
  [mov 400 (.direct InputLength), mov TrialResidue (.constant 0),
   mov CapValue (.constant 0), .arithmetic .add (.direct Trial) (.constant 1) (.direct 407)] ++
  foldLoopCode (pc+4) exit

private theorem prefix_succ (n i : ℕ) :
    n / 2^i = 2*(n / 2^(i+1)) + (n/2^i)%2 := by
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, Nat.add_comm, Nat.mod_add_div]

private theorem prefix_mod (x digit r : ℕ) :
    (2 * (x % r) + digit) % r = (2*x + digit) % r := by
  rw [Nat.add_mod (2 * (x % r)) digit r, Nat.add_mod (2*x) digit r, Nat.mul_mod_mod]

private theorem prefix_cap (x digit cap : ℕ) :
    min cap (2 * min cap x + digit) = min cap (2*x + digit) := by
  by_cases h : x≤cap
  · rw [min_eq_right h]
  · rw [min_eq_left (by omega : cap≤x), min_eq_left (by omega : cap≤2*cap+digit),
        min_eq_left (by omega : cap≤2*x+digit)]

private theorem foldLoop_run {P : Program} {pc exit n base r K i : ℕ} {m : Memory}
    (placed : At P pc (foldLoopCode pc exit))
    (data : Digits n base m) (pos : 0 < r) (ki : base+n.size+2*r+10≤K)
    (il : i≤n.size) (mi : m 400=(i:ℤ)) (mr : m Trial=(r:ℤ))
    (ml : m 407=((r+1:ℕ):ℤ)) (mx : m TrialResidue=((n/2^i%r:ℕ):ℤ))
    (mc : m CapValue=((min (r+1) (n/2^i):ℕ):ℤ)) (safe : Safe K m) :
    ∃ t ≤ 14*i+1, ∃ out, Trace P ⟨pc,m⟩ ⟨exit,out⟩ t K FoldFrame ∧
      out TrialResidue=((n%r:ℕ):ℤ) ∧ out CapValue=((min (r+1) n :ℕ):ℤ) := by
  have site0 := placed 0 (by simp [foldLoopCode])
  simp only [foldLoopCode,List.getD_cons_zero,Nat.add_zero] at site0
  induction i generalizing m with
  | zero =>
    have stop : Trace P ⟨pc,m⟩ ⟨exit,m⟩ 1 K FoldFrame := by
      simpa [comparison] using
        (branch_trace (kept:=FoldFrame) site0 (x:=0) (y:=0) (by simpa [ANTLocal.IntRAM.read] using mi) rfl safe)
    exact ⟨1,by omega,m,stop,by simpa using mx,by simpa using mc⟩
  | succ i ih =>
    have site1 := placed 1 (by simp [foldLoopCode])
    have site2 := placed 2 (by simp [foldLoopCode])
    have site3 := placed 3 (by simp [foldLoopCode])
    have site4 := placed 4 (by simp [foldLoopCode])
    have site5 := placed 5 (by simp [foldLoopCode])
    have site6 := placed 6 (by simp [foldLoopCode])
    have site7 := placed 7 (by simp [foldLoopCode])
    have site8 := placed 8 (by simp [foldLoopCode])
    have site9 := placed 9 (by simp [foldLoopCode])
    have site10 := placed 10 (by simp [foldLoopCode])
    have site11 := placed 11 (by simp [foldLoopCode])
    have site12 := placed 12 (by simp [foldLoopCode])
    have site13 := placed 13 (by simp [foldLoopCode])
    simp only [foldLoopCode,List.getD_cons_zero,List.getD_cons_succ] at site1 site2 site3 site4 site5 site6 site7 site8 site9 site10 site11 site12 site13
    let x := n/2^(i+1)%r
    let c := min (r+1) (n/2^(i+1))
    let digit := n/2^i%2
    let u := 2*x+digit
    let q := u/r
    let product := q*r
    let rawCap := 2*c+digit
    have digitSmall : digit < 2 := Nat.mod_lt _ (by decide)
    have smallX : x < r := Nat.mod_lt _ pos
    have smallC : c≤r+1 := min_le_left _ _
    have ub : u≤K := by dsimp [u]; omega
    have rawb : rawCap≤K := by dsimp [rawCap]; omega
    have qbound : q≤K := (Nat.div_le_self _ _).trans ub
    have prodle : product≤u := Nat.div_mul_le_self _ _
    have remainder : u-product=n/2^i%r := by
      have decomp := Nat.mod_add_div u r
      have eq : u-product=u%r := by
        rw [Nat.mul_comm r (u/r)] at decomp
        dsimp [product,q]
        omega
      rw [eq]
      dsimp [u,x,digit]
      rw [prefix_mod, ← prefix_succ]
    have cap : min (r+1) rawCap = min (r+1) (n/2^i) := by
      dsimp [rawCap,c,digit]
      rw [prefix_cap, ← prefix_succ]
    let m1 := setMemory m 400 (i:ℤ)
    let m2 := setMemory m1 403 ((base+i:ℕ):ℤ)
    let m3 := setMemory m2 403 (digit:ℤ)
    let m4 := setMemory m3 404 ((2*x:ℕ):ℤ)
    let m5 := setMemory m4 404 (u:ℤ)
    let m6 := setMemory m5 405 (q:ℤ)
    let m7 := setMemory m6 405 (product:ℤ)
    let m8 := setMemory m7 TrialResidue ((n/2^i%r:ℕ):ℤ)
    let m9 := setMemory m8 CapValue ((2*c:ℕ):ℤ)
    let m10 := setMemory m9 CapValue (rawCap:ℤ)
    have start : Trace P ⟨pc,m⟩ ⟨pc+1,m⟩ 1 K FoldFrame := by
      have neg : (i:ℤ)+1≠0 := by omega
      simpa [comparison,neg] using
        (branch_trace (kept:=FoldFrame) site0 (x:=((i+1:ℕ):ℤ)) (y:=0) (by simpa [ANTLocal.IntRAM.read] using mi) rfl safe)
    have s1 : Trace P ⟨pc+1,m⟩ ⟨pc+2,m1⟩ 1 K FoldFrame := by
      have work := sub_nat_trace (kept:=FoldFrame) site1 (by simpa [ANTLocal.IntRAM.read] using mi)
        (x:=i+1) (y:=1) rfl (by omega) start.last (by omega) (by decide)
      simpa [m1] using work
    have s2 : Trace P ⟨pc+2,m1⟩ ⟨pc+3,m2⟩ 1 K FoldFrame := by
      exact add_nat_trace site2 (by simpa [ANTLocal.IntRAM.read,m1] using data.ptr)
        (by simp [ANTLocal.IntRAM.read,m1]) s1.last (by omega) (by decide)
    have s3 : Trace P ⟨pc+3,m2⟩ ⟨pc+4,m3⟩ 1 K FoldFrame := by
      have large : base+ i ≠ 400 := by have := data.high; omega
      have wider : base+ i ≠ 403 := by have := data.high; omega
      have readBit : ANTLocal.IntRAM.read m2 (.indirect 403)=some (digit:ℤ) := by
        have ptr : m2 403=((base+i:ℕ):ℤ) := Function.update_self _ _ _
        change (if 0 ≤ m2 403 then some (m2 (m2 403).toNat) else none) = some (digit:ℤ)
        rw [ptr, if_pos (Int.natCast_nonneg _), Int.toNat_natCast]
        simp only [m2,m1,setMemory,Function.update_of_ne wider,Function.update_of_ne large]
        exact congrArg some (data.bit i (by omega))
      exact mov_nat_trace site3 readBit s2.last (by omega) (by decide)
    have s4 : Trace P ⟨pc+4,m3⟩ ⟨pc+5,m4⟩ 1 K FoldFrame := by
      exact mul_nat_trace site4 (x:=2) rfl (by simpa [ANTLocal.IntRAM.read,m3,m2,m1,x] using mx)
        s3.last (by omega) (by decide)
    have s5 : Trace P ⟨pc+5,m4⟩ ⟨pc+6,m5⟩ 1 K FoldFrame := by
      exact add_nat_trace site5 (by simp [ANTLocal.IntRAM.read,m4]) (by simp [ANTLocal.IntRAM.read,m4,m3])
        s4.last ub (by decide)
    have s6 : Trace P ⟨pc+6,m5⟩ ⟨pc+7,m6⟩ 1 K FoldFrame := by
      exact div_nat_trace site6 (by simp [ANTLocal.IntRAM.read,m5])
        (by simpa [ANTLocal.IntRAM.read,m5,m4,m3,m2,m1] using mr) pos s5.last qbound (by decide)
    have s7 : Trace P ⟨pc+7,m6⟩ ⟨pc+8,m7⟩ 1 K FoldFrame := by
      exact mul_nat_trace site7 (by simp [ANTLocal.IntRAM.read,m6])
        (by simpa [ANTLocal.IntRAM.read,m6,m5,m4,m3,m2,m1] using mr) s6.last (prodle.trans ub) (by decide)
    have s8 : Trace P ⟨pc+8,m7⟩ ⟨pc+9,m8⟩ 1 K FoldFrame := by
      have work := sub_nat_trace (kept:=FoldFrame) site8 (by simp [ANTLocal.IntRAM.read,m7,m6,m5])
        (by simp [ANTLocal.IntRAM.read,m7]) prodle s7.last (by omega : u-product≤K) (by decide)
      simpa only [remainder,m8] using work
    have s9 : Trace P ⟨pc+9,m8⟩ ⟨pc+10,m9⟩ 1 K FoldFrame := by
      exact mul_nat_trace site9 (x:=2) rfl
        (by simpa [ANTLocal.IntRAM.read,m8,m7,m6,m5,m4,m3,m2,m1,c] using mc)
        s8.last (by omega) (by decide)
    have s10 : Trace P ⟨pc+10,m9⟩ ⟨pc+11,m10⟩ 1 K FoldFrame := by
      exact add_nat_trace site10 (by simp [ANTLocal.IntRAM.read,m9])
        (by simp [ANTLocal.IntRAM.read,m9,m8,m7,m6,m5,m4,m3]) s9.last rawb (by decide)
    have work := start.trans (s1.trans (s2.trans (s3.trans (s4.trans
      (s5.trans (s6.trans (s7.trans (s8.trans (s9.trans s10)))))))))
    have s11 := branch_trace (kept:=FoldFrame) site11
      (x:=(rawCap:ℤ)) (y:=((r+1:ℕ):ℤ)) (by simp [ANTLocal.IntRAM.read,m10])
      (by simpa [ANTLocal.IntRAM.read,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1] using ml) s10.last
    have hcycle : ∃ u ≤ 14, ∃ w, Trace P ⟨pc,m⟩ ⟨pc,w⟩ u K FoldFrame ∧
        w 400=(i:ℤ) ∧ w 407=((r+1:ℕ):ℤ) ∧
        w TrialResidue=((n/2^i%r:ℕ):ℤ) ∧ w CapValue=((min (r+1) (n/2^i):ℕ):ℤ) := by
      by_cases slot : rawCap < r+1
      · have intslot : (rawCap:ℤ) < (r:ℤ)+1 := by exact_mod_cast slot
        have next : Trace P ⟨pc+11,m10⟩ ⟨pc,m10⟩ 1 K FoldFrame := by
          simpa [comparison,intslot] using s11
        have capEq := cap
        rw [min_eq_right slot.le] at capEq
        exact ⟨12,by omega,m10,work.trans next,
          by simp [m10,m9,m8,m7,m6,m5,m4,m3,m2,m1],
          by simpa [m10,m9,m8,m7,m6,m5,m4,m3,m2,m1] using ml,
          by simp [m10,m9,m8],by simp [m10,capEq]⟩
      · have intslot : ¬ (rawCap:ℤ) < (r:ℤ)+1 := by exact_mod_cast slot
        have next : Trace P ⟨pc+11,m10⟩ ⟨pc+12,m10⟩ 1 K FoldFrame := by
          simpa [comparison,intslot,Nat.add_assoc] using s11
        let m11 := setMemory m10 CapValue ((r+1:ℕ):ℤ)
        have s12 : Trace P ⟨pc+12,m10⟩ ⟨pc+13,m11⟩ 1 K FoldFrame := by
          exact mov_nat_trace site12
            (by simpa [ANTLocal.IntRAM.read,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1] using ml) next.last (by omega) (by decide)
        have s13 : Trace P ⟨pc+13,m11⟩ ⟨pc,m11⟩ 1 K FoldFrame := jump_trace site13 s12.last
        have capEq := cap
        rw [min_eq_left (Nat.le_of_not_gt slot)] at capEq
        exact ⟨14,by omega,m11,work.trans (next.trans (s12.trans s13)),
          by simp [m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1],
          by simpa [m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1] using ml,
          by simp [m11,m10,m9,m8], by
            rw [show m11 CapValue=((r+1:ℕ):ℤ) by exact Function.update_self _ _ _]
            exact congrArg Int.ofNat capEq⟩
    obtain ⟨u, ub, mid, cycle, midIndex, midLimit, midRem, midCap⟩ := hcycle
    obtain ⟨v,vb,out,tail,ore,ocap⟩ := ih
      (data.frame fun a h => cycle.frame a (fold_preserved h)) (by omega) midIndex
      ((cycle.frame _ (by decide)).trans mr) midLimit midRem midCap cycle.last
    exact ⟨u+v,by omega,out,cycle.trans tail,ore,ocap⟩

theorem fold_run {P : Program} {pc exit n base r K : ℕ} {m : Memory}
    (placed : At P pc (foldCode pc exit))
    (data : Digits n base m) (pos : 0 < r) (ki : base+n.size+2*r+10≤K)
    (mr : m Trial=(r:ℤ)) (safe : Safe K m) :
    ∃ t ≤ 14*n.size+5, ∃ out, Trace P ⟨pc,m⟩ ⟨exit,out⟩ t K FoldFrame ∧
      out TrialResidue=((n%r:ℕ):ℤ) ∧ out CapValue=((min (r+1) n :ℕ):ℤ) := by
  obtain ⟨entry,loop⟩ := at_append placed
  have site0 := entry 0 (by decide)
  have site1 := entry 1 (by decide)
  have site2 := entry 2 (by decide)
  have site3 := entry 3 (by decide)
  simp only [List.getD_cons_zero,List.getD_cons_succ,Nat.add_zero] at site0 site1 site2 site3
  let m1 := setMemory m 400 (n.size:ℤ)
  let m2 := setMemory m1 TrialResidue 0
  let m3 := setMemory m2 CapValue 0
  let m4 := setMemory m3 407 ((r+1:ℕ):ℤ)
  have s0 : Trace P ⟨pc,m⟩ ⟨pc+1,m1⟩ 1 K FoldFrame :=
    mov_nat_trace site0 (by simpa [ANTLocal.IntRAM.read] using data.size) safe (by omega) (by decide)
  have s1 : Trace P ⟨pc+1,m1⟩ ⟨pc+2,m2⟩ 1 K FoldFrame :=
    mov_nat_trace (v:=0) site1 rfl s0.last (by omega) (by decide)
  have s2 : Trace P ⟨pc+2,m2⟩ ⟨pc+3,m3⟩ 1 K FoldFrame :=
    mov_nat_trace (v:=0) site2 rfl s1.last (by omega) (by decide)
  have s3 : Trace P ⟨pc+3,m3⟩ ⟨pc+4,m4⟩ 1 K FoldFrame := by
    exact add_nat_trace site3 (by simpa [ANTLocal.IntRAM.read,m3,m2,m1] using mr)
      (y:=1) rfl s2.last (by omega) (by decide)
  have setup := s0.trans (s1.trans (s2.trans s3))
  have startPrefix : n/2^n.size=0 := Nat.div_eq_of_lt (Nat.lt_size_self n)
  obtain ⟨t,tb,out,tail,rem,cap⟩ := foldLoop_run loop
    (data.frame fun a h => setup.frame a (fold_preserved h)) pos ki le_rfl
    (by simp [m4,m3,m2,m1]) ((setup.frame _ (by decide)).trans mr)
    (by simp [m4]) (by simp [m4,m3,m2,startPrefix]) (by simp [m4,m3,startPrefix]) s3.last
  exact ⟨4+t,by omega,out,setup.trans tail,rem,cap⟩

def setupScan (accept : ℕ) : Program :=
  [mov 442 (.constant 1), mov 446 (.direct OrderBound),
   .branch .lt (.constant 1) (.direct GcdValue) accept]

def nextTrial (trialStart : ℕ) : Program :=
  [.arithmetic .add (.direct Trial) (.constant 1) (.direct Trial), jump trialStart]

def acceptTrial (prime composite congruences : ℕ) : Program :=
  [mov Selected (.direct Trial), mov Residue (.direct TrialResidue),
   .branch .eq (.direct CapValue) (.direct Trial) prime,
   .branch .lt (.constant 1) (.direct GcdValue) composite,
   jump congruences]

def selectorCode (pc prime composite congruences : ℕ) : Program :=
  [mov Trial (.constant 2)] ++
  foldCode (pc+1) (pc+19) ++ gcdCode (pc+19) (pc+28) ++ setupScan (pc+41) ++
  AKS.OrderRAM.scanCode (pc+31) Trial (pc+39) (pc+41) ++
  nextTrial (pc+1) ++ acceptTrial prime composite congruences

theorem selectorCode_length (pc prime composite congruences : ℕ) :
    (selectorCode pc prime composite congruences).length=46 := rfl

structure SelectorPlaced (P : Program) (pc prime composite congruences : ℕ) : Prop where
  init : At P pc [mov Trial (.constant 2)]
  fold : At P (pc+1) (foldCode (pc+1) (pc+19))
  gcd : At P (pc+19) (gcdCode (pc+19) (pc+28))
  setup : At P (pc+28) (setupScan (pc+41))
  scan : At P (pc+31) (AKS.OrderRAM.scanCode (pc+31) Trial (pc+39) (pc+41))
  reject : At P (pc+39) (nextTrial (pc+1))
  accept : At P (pc+41) (acceptTrial prime composite congruences)

theorem selector_placed {P : Program} {pc prime composite congruences : ℕ}
    (site : At P pc (selectorCode pc prime composite congruences)) :
    SelectorPlaced P pc prime composite congruences := by
  have tail : At P pc ([mov Trial (.constant 2)] ++
      (foldCode (pc+1) (pc+19) ++ (gcdCode (pc+19) (pc+28) ++
      (setupScan (pc+41) ++ (AKS.OrderRAM.scanCode (pc+31) Trial (pc+39) (pc+41) ++
      (nextTrial (pc+1) ++ acceptTrial prime composite congruences)))))) := by
    simpa only [selectorCode,List.append_assoc] using site
  obtain ⟨init,tail⟩ := at_append tail
  obtain ⟨fold,tail⟩ := at_append tail
  obtain ⟨gcd,tail⟩ := at_append tail
  obtain ⟨setup,tail⟩ := at_append tail
  obtain ⟨scan,tail⟩ := at_append tail
  obtain ⟨reject,accept⟩ := at_append tail
  exact ⟨init,fold,gcd,setup,scan,reject,accept⟩

abbrev ScanFrame (i : ℕ) : Prop := i < 442 ∨ 446 < i

private theorem scan_preserved {i : ℕ} (h : Preserved i) : ScanFrame i := by
  unfold Preserved WorkLo WorkHi at h
  unfold ScanFrame
  omega

private theorem gcd_preserved {i : ℕ} (h : Preserved i) : GcdFrame i := by
  unfold Preserved WorkLo WorkHi at h
  unfold GcdFrame
  omega

private theorem orderScan_placed {P : Program} {pc yes no : ℕ}
    (site : At P pc (AKS.OrderRAM.scanCode pc Trial yes no)) :
    AKS.OrderRAM.ScanPlaced P pc Trial yes no := by
  have s0 := site 0 (by simp [AKS.OrderRAM.scanCode,AKS.OrderRAM.block])
  have s1 := site 1 (by simp [AKS.OrderRAM.scanCode,AKS.OrderRAM.block])
  have s2 := site 2 (by simp [AKS.OrderRAM.scanCode,AKS.OrderRAM.block])
  have s3 := site 3 (by simp [AKS.OrderRAM.scanCode,AKS.OrderRAM.block])
  have s4 := site 4 (by simp [AKS.OrderRAM.scanCode,AKS.OrderRAM.block])
  have s5 := site 5 (by simp [AKS.OrderRAM.scanCode,AKS.OrderRAM.block])
  have s6 := site 6 (by simp [AKS.OrderRAM.scanCode,AKS.OrderRAM.block])
  have s7 := site 7 (by simp [AKS.OrderRAM.scanCode,AKS.OrderRAM.block])
  exact ⟨s0,⟨s1,s2,s3,s4,s5⟩,s6,s7⟩

private theorem test_run {P : Program} {pc accept reject n r K : ℕ} {m : Memory}
    (init : At P pc (setupScan accept))
    (scan : At P (pc+3) (AKS.OrderRAM.scanCode (pc+3) Trial reject accept))
    (hr : 2≤r) (preBound : r*r+AKS.degreeBound n+8≤K)
    (safe : Safe K m) (degree : m OrderBound=((AKS.degreeBound n:ℕ):ℤ))
    (mr : m Trial=(r:ℤ)) (mx : m TrialResidue=((n%r:ℕ):ℤ))
    (mg : m GcdValue=((n.gcd r:ℕ):ℤ)) :
    ∃ t ≤ 8*AKS.degreeBound n+4, ∃ out, Trace P ⟨pc,m⟩
      ⟨if AKS.admissibleTest n r then accept else reject,out⟩ t K ScanFrame := by
  have hd : AKS.degreeBound n≤K := by omega
  have s0 := init 0 (by simp [setupScan])
  have s1 := init 1 (by simp [setupScan])
  have s2 := init 2 (by simp [setupScan])
  simp only [setupScan,List.getD_cons_zero,List.getD_cons_succ,Nat.add_zero] at s0 s1 s2
  let m1 := setMemory m 442 1
  let m2 := setMemory m1 446 ((AKS.degreeBound n:ℕ):ℤ)
  have p0 : Trace P ⟨pc,m⟩ ⟨pc+1,m1⟩ 1 K ScanFrame :=
    mov_nat_trace (v:=1) s0 rfl safe (by omega) (by decide)
  have p1 : Trace P ⟨pc+1,m1⟩ ⟨pc+2,m2⟩ 1 K ScanFrame :=
    mov_nat_trace s1 (by simpa [ANTLocal.IntRAM.read,m1] using degree) p0.last hd (by decide)
  have p2 := branch_trace (kept:=ScanFrame) s2 (x:=1) (y:=((n.gcd r:ℕ):ℤ)) rfl
    (by simpa [ANTLocal.IntRAM.read,m2,m1] using mg) p1.last
  by_cases composite : 1 < n.gcd r
  · have int : (1:ℤ) < (n.gcd r:ℤ) := by exact_mod_cast composite
    have test : AKS.admissibleTest n r = true := (AKS.admissibleTest_spec n r (by omega)).2
      ((AKS.isAdmissible_iff n r).2 (Or.inl composite))
    refine ⟨3,by omega,m2,?_⟩
    have out : Trace P ⟨pc+2,m2⟩ ⟨accept,m2⟩ 1 K ScanFrame := by
      simpa [comparison,int,composite] using p2
    simpa only [test,if_true] using p0.trans (p1.trans out)
  · have int : ¬ (1:ℤ) < (n.gcd r:ℤ) := by exact_mod_cast composite
    have pos := Nat.gcd_pos_of_pos_right n (show 0 < r by omega)
    have coprime : n.Coprime r := show n.gcd r=1 by omega
    have next : Trace P ⟨pc+2,m2⟩ ⟨pc+3,m2⟩ 1 K ScanFrame := by
      simpa [comparison,int,composite,Nat.add_assoc] using p2
    have ran := AKS.OrderRAM.scan_coprime_admissibility P (pc+3) Trial accept reject n r K
      m2 (orderScan_placed scan) hr coprime (by simpa [m2,m1] using mr)
      (by simpa [m2,m1] using mx) (by simp [m2,m1]) (by simp [m2]) next.last
    obtain ⟨t,tb,out,result,_,invar⟩ := ran
    have tail : Trace P ⟨pc+3,m2⟩
        ⟨if AKS.admissibleTest n r then accept else reject,out⟩ t K ScanFrame := by
      refine ⟨result,?_,?_⟩
      · intro el ebound got work cell
        simpa only [max_eq_left preBound] using (invar el ebound got work).1 cell
      · exact (invar t le_rfl _ result).2
    exact ⟨3+t,by omega,out,(p0.trans (p1.trans next)).trans tail⟩

private theorem next_run {P : Program} {pc trialStart r K : ℕ} {m : Memory}
    (site : At P pc (nextTrial trialStart)) (mr : m Trial=(r:ℤ))
    (b : r+1≤K) (safe : Safe K m) :
    ∃ out, Trace P ⟨pc,m⟩ ⟨trialStart,out⟩ 2 K ∧ out Trial=((r+1:ℕ):ℤ) := by
  have s0 := site 0 (by simp [nextTrial])
  have s1 := site 1 (by simp [nextTrial])
  simp only [nextTrial,List.getD_cons_zero,List.getD_cons_succ,Nat.add_zero] at s0 s1
  let out := setMemory m Trial ((r+1:ℕ):ℤ)
  have q0 : Trace P ⟨pc,m⟩ ⟨pc+1,out⟩ 1 K :=
    add_nat_trace s0 (by simpa [ANTLocal.IntRAM.read] using mr) (y:=1) rfl safe b (by decide)
  have q1 : Trace P ⟨pc+1,out⟩ ⟨trialStart,out⟩ 1 K := jump_trace s1 q0.last
  exact ⟨out,q0.trans q1,by simp [out]⟩

def exitPC (n r prime composite congruences : ℕ) : ℕ :=
  if r=n then prime else if 1 < n.gcd r then composite else congruences

private theorem cap_eq_trial (r n : ℕ) : min (r+1) n=r ↔ r=n := by
  by_cases h : n≤r
  · rw [min_eq_right (by omega : n≤r+1),eq_comm]
  · rw [min_eq_left (by omega : r+1≤n)]
    omega

private theorem accept_run {P : Program} {pc prime composite congruences K n r : ℕ} {m : Memory}
    (loc : At P pc (acceptTrial prime composite congruences))
    (safe : Safe K m)
    (mr : m Trial=(r:ℤ)) (mx : m TrialResidue=((n%r:ℕ):ℤ))
    (mh : m CapValue=((min (r+1) n :ℕ):ℤ)) (mg : m GcdValue=((n.gcd r:ℕ):ℤ)) :
    ∃ t≤5, ∃ out, Trace P ⟨pc,m⟩ ⟨exitPC n r prime composite congruences,out⟩ t K ∧
      out Selected=(r:ℤ) ∧ out Residue=((n%r:ℕ):ℤ) := by
  have s0 := loc 0 (by simp [acceptTrial])
  have s1 := loc 1 (by simp [acceptTrial])
  have s2 := loc 2 (by simp [acceptTrial])
  have s3 := loc 3 (by simp [acceptTrial])
  have s4 := loc 4 (by simp [acceptTrial])
  simp only [acceptTrial,List.getD_cons_zero,List.getD_cons_succ,Nat.add_zero] at s0 s1 s2 s3 s4
  let m1 := setMemory m Selected (r:ℤ)
  let m2 := setMemory m1 Residue ((n%r:ℕ):ℤ)
  have kr : r≤K := by simpa only [mr,Int.natAbs_natCast] using safe Trial
  have kx : n%r≤K := by simpa only [mx,Int.natAbs_natCast] using safe TrialResidue
  have q0 : Trace P ⟨pc,m⟩ ⟨pc+1,m1⟩ 1 K :=
    mov_nat_trace s0 (by simpa [ANTLocal.IntRAM.read] using mr) safe kr (by decide)
  have q1 : Trace P ⟨pc+1,m1⟩ ⟨pc+2,m2⟩ 1 K :=
    mov_nat_trace s1 (by simpa [ANTLocal.IntRAM.read,m1] using mx) q0.last kx (by decide)
  have q2 := branch_trace (kept:=Preserved) s2
    (x:=((min (r+1) n :ℕ):ℤ)) (y:=(r:ℤ))
    (by simpa [ANTLocal.IntRAM.read,m2,m1] using mh)
    (by simpa [ANTLocal.IntRAM.read,m2,m1] using mr) q1.last
  have holders : m2 Selected=(r:ℤ) ∧ m2 Residue=((n%r:ℕ):ℤ) := by simp [m2,m1]
  have capRoute : ((min (r+1) n : ℕ):ℤ)=(r:ℤ) ↔ r=n := by
    rw [Int.ofNat_inj, cap_eq_trial]
  by_cases equal : r=n
  · have pcExit : exitPC n r prime composite congruences=prime := by simp [exitPC,equal]
    have q2' : Trace P ⟨pc+2,m2⟩ ⟨prime,m2⟩ 1 K := by
      have eq := capRoute.mpr equal
      simpa only [comparison,eq,decide_true,if_true] using q2
    exact ⟨3,by omega,m2,pcExit.symm ▸ (q0.trans (q1.trans q2')),holders⟩
  · have q2' : Trace P ⟨pc+2,m2⟩ ⟨pc+3,m2⟩ 1 K := by
      simpa only [comparison,capRoute,equal,decide_false,Bool.false_eq_true,if_false,Nat.add_assoc] using q2
    have q3 := branch_trace (kept:=Preserved) s3 (x:=1) (y:=((n.gcd r:ℕ):ℤ)) rfl
      (by simpa [ANTLocal.IntRAM.read,m2,m1] using mg) q2'.last
    by_cases factor : 1 < n.gcd r
    · have factorInt : (1:ℤ) < (n.gcd r:ℤ) := by exact_mod_cast factor
      have q3' : Trace P ⟨pc+3,m2⟩ ⟨composite,m2⟩ 1 K := by
        simpa [comparison,factorInt,factor] using q3
      refine ⟨4,by omega,m2,?_,holders⟩
      simpa [exitPC,equal,factor] using q0.trans (q1.trans (q2'.trans q3'))
    · have factorInt : ¬ (1:ℤ) < (n.gcd r:ℤ) := by exact_mod_cast factor
      have q3' : Trace P ⟨pc+3,m2⟩ ⟨pc+4,m2⟩ 1 K := by
        simpa [comparison,factorInt,factor,Nat.add_assoc] using q3
      have q4 : Trace P ⟨pc+4,m2⟩ ⟨congruences,m2⟩ 1 K := jump_trace s4 q3'.last
      refine ⟨5,by omega,m2,?_,holders⟩
      simpa [exitPC,equal,factor] using q0.trans (q1.trans (q2'.trans (q3'.trans q4)))

def trialTicks (n R : ℕ) : ℕ := 14*n.size+7*R+8*AKS.degreeBound n+24

def selectorTicks (n : ℕ) : ℕ :=
  1+(AKS.aksAdmissibleR n+1)*trialTicks n (AKS.aksAdmissibleR n)

def selectorScratchBound (n base : ℕ) : ℕ :=
  base+n.size+4*(AKS.aksAdmissibleR n)^2+AKS.degreeBound n+32

private theorem selectorLoop_run {P : Program} {pc prime composite congruences n base R K : ℕ}
    (loc : SelectorPlaced P pc prime composite congruences)
    (hn : 1 < n) (hR : R=AKS.aksAdmissibleR n)
    (ks : base+n.size+4*R^2+AKS.degreeBound n+32≤K) :
    ∀ d r : ℕ, R-r=d → 2≤r → r≤R → ∀ m : Memory, Digits n base m →
      m Trial=(r:ℤ) → Safe K m →
      ∃ t ≤ (d+1)*trialTicks n R, ∃ out,
        Trace P ⟨pc+1,m⟩ ⟨exitPC n R prime composite congruences,out⟩ t K ∧
        out Selected=(R:ℤ) ∧ out Residue=((n%R:ℕ):ℤ) := by
  have hspec := AKS.aksAdmissibleR_spec n hn
  rw [← hR] at hspec
  have RleSquare : R≤R*R := by
    have nonzero : 1≤R := by omega
    simpa using Nat.mul_le_mul_left R nonzero
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro r hd hr rr m data mr safe
    have rSq : r*r≤R*R := Nat.mul_le_mul rr rr
    have foldB : base+n.size+2*r+10≤K := by simp only [pow_two] at ks; omega
    have scanB : r*r+AKS.degreeBound n+8≤K := by simp only [pow_two] at ks; omega
    obtain ⟨tf,hf,mf,fold,xf,cf⟩ := fold_run loc.fold data (by omega) foldB mr safe
    have rf := (fold.frame Trial (by decide)).trans mr
    obtain ⟨tg,hg,mg,gcd,gg⟩ := gcd_run loc.gcd rf xf fold.last
    have rg := (gcd.frame Trial (by decide)).trans rf
    have xg := (gcd.frame TrialResidue (by decide)).trans xf
    have cg := (gcd.frame CapValue (by decide)).trans cf
    have dg := (gcd.frame OrderBound (by decide)).trans
      ((fold.frame OrderBound (by decide)).trans data.degree)
    have gcdValue : Nat.gcd r (n%r)=n.gcd r := by
      calc
        Nat.gcd r (n%r)=Nat.gcd (n%r) r := Nat.gcd_comm _ _
        _=Nat.gcd r n := (Nat.gcd_rec r n).symm
        _=n.gcd r := Nat.gcd_comm _ _
    rw [gcdValue] at gg
    obtain ⟨ts,hs,ms,scan⟩ := test_run loc.setup loc.scan hr scanB gcd.last dg rg xg gg
    have rs := (scan.frame Trial (by decide)).trans rg
    have xs := (scan.frame TrialResidue (by decide)).trans xg
    have cs := (scan.frame CapValue (by decide)).trans cg
    have gs := (scan.frame GcdValue (by decide)).trans gg
    have prefixTrace := (fold.weaken (fun _ => fold_preserved)).trans
      ((gcd.weaken (fun _ => gcd_preserved)).trans (scan.weaken (fun _ => scan_preserved)))
    have hpre : tf+(tg+ts)+5≤trialTicks n R := by
      have rem := Nat.mod_lt n (by omega : 0 < r)
      unfold trialTicks
      omega
    by_cases succeeds : AKS.admissibleTest n r=true
    · have admissible := (AKS.admissibleTest_spec n r (by omega)).mp succeeds
      have re : r=R := le_antisymm rr (hspec.2.2.2 r (by omega) admissible)
      have scan' : Trace P ⟨pc+1,m⟩ ⟨pc+41,ms⟩ (tf+(tg+ts)) K := by
        simpa only [succeeds,if_true] using prefixTrace
      obtain ⟨ta,ha,out,accept,ar,ax⟩ := accept_run loc.accept scan.last rs xs cs gs
      subst r
      have tick : trialTicks n R≤(d+1)*trialTicks n R := Nat.le_mul_of_pos_left _ (by omega)
      exact ⟨tf+(tg+ts)+ta, by omega, out,scan'.trans accept,ar,ax⟩
    · have nonEnd : r < R := by
        by_contra! eq
        have re : r=R := by omega
        exact succeeds ((AKS.admissibleTest_spec n r (by omega)).mpr (re.symm ▸ hspec.2.2.1))
      have scan' : Trace P ⟨pc+1,m⟩ ⟨pc+39,ms⟩ (tf+(tg+ts)) K := by
        simpa only [succeeds,Bool.false_eq_true,if_false] using prefixTrace
      obtain ⟨mid,next,rm⟩ := next_run loc.reject rs (by simp only [pow_two] at ks; omega) scan.last
      have cycle := scan'.trans next
      have bits := data.frame cycle.frame
      obtain ⟨t,ht,out,tail,ar,ax⟩ :=
        ih (d-1) (by omega) (r+1) (by omega) (by omega) (by omega) mid bits rm next.last
      have count : (d-1+1)*trialTicks n R + trialTicks n R=(d+1)*trialTicks n R := by
        calc
          _ = (d-1+1+1)*trialTicks n R := by
            simpa only [Nat.one_mul] using (Nat.add_mul (d-1+1) 1 (trialTicks n R)).symm
          _ = _ := by rw [show d-1+1+1=d+1 by omega]
      refine ⟨tf+(tg+ts)+2+t,by omega,out,cycle.trans tail,ar,ax⟩

/-- Compute the least admissible order parameter and the input's residue without
materializing the input integer in a register. Preserve the serialized input,
and choose the prime, factor, or polynomial-test continuation. -/
theorem selector_run {P : Program} {pc prime composite congruences n base K : ℕ} {m : Memory}
    (site : At P pc (selectorCode pc prime composite congruences)) (hn : 1 < n)
    (data : Digits n base m) (safe : StoreBound K m) (ks : selectorScratchBound n base≤K) :
    ∃ out,
      BoundedPath P ⟨pc,m⟩
        ⟨exitPC n (AKS.aksAdmissibleR n) prime composite congruences,out⟩ (selectorTicks n) K ∧
      out Selected=(AKS.aksAdmissibleR n:ℤ) ∧
      out Residue=((n%AKS.aksAdmissibleR n:ℕ):ℤ) ∧
      ∀ i, Preserved i → out i=m i := by
  let R := AKS.aksAdmissibleR n
  have hR : 2≤R := (AKS.aksAdmissibleR_spec n hn).1
  have loc := selector_placed site
  have init := loc.init 0 (by decide)
  simp only [List.getD_cons_zero,Nat.add_zero] at init
  let mid := setMemory m Trial (2:ℤ)
  have setup : Trace P ⟨pc,m⟩ ⟨pc+1,mid⟩ 1 K :=
    mov_nat_trace (v:=2) init rfl safe (by unfold selectorScratchBound at ks; omega) (by decide)
  obtain ⟨t,ht,out,tail,ar,ax⟩ := selectorLoop_run loc hn (R:=R) rfl ks
    (R-2) 2 rfl le_rfl hR mid (data.frame setup.frame) (by simp [mid]) setup.last
  have trace := setup.trans tail
  have cap : (R-2+1)*trialTicks n R≤(R+1)*trialTicks n R :=
    Nat.mul_le_mul_right _ (by omega)
  have ticks : 1+t≤selectorTicks n := by
    change 1+t≤1+(R+1)*trialTicks n R
    omega
  exact ⟨out,⟨1+t,ticks,trace.executed,trace.bounded⟩,ar,ax,trace.frame⟩

end AKS.SelectorRAM
end
