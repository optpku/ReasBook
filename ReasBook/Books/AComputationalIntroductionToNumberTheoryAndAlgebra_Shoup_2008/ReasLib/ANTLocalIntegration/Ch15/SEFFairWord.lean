/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRNSampling
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Theorem_4_3_2
import Mathlib.Tactic

/-! A relocatable raw uniform binary word generator. The enclosing SEF
program can run the modulus and unit tests on the bank in place. -/
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEFFairWord
open ANTLocal
open ANTLocal.IntRAM (Memory)
open ANTLocal.RandomIntRAM (Instr)
abbrev Program := RandomIntRAM.Program
abbrev State := RandomIntRAM.State

def emit (pc : ℕ) : Program :=
  [.deterministic (.branch .ge (.direct 0) (.direct 1) (pc+4)),
   .bit (.indirect 0),
   .deterministic (.arithmetic .add (.direct 0) (.constant 1) (.direct 0)),
   .deterministic (.branch .eq (.constant 0) (.constant 0) pc)]

def Located (P : Program) (pc : ℕ) : Prop :=
  ∀ i : Fin 4, P.getD (pc+i.val) (.deterministic .halt)=(emit pc).getD i.val (.deterministic .halt)

def next (P : Program) (b : Fin 2) (s : State) : State :=
  if s.status ≠ .running then s else
    match P.getD s.core.pc (.deterministic .halt) with
    | .deterministic .halt => ⟨s.core,.done,s.time+1⟩
    | .deterministic _ =>
      match IntRAM.step (RandomIntRAM.deterministicCode P) s.core with
      | some z => ⟨z,.running,s.time+1⟩
      | none => RandomIntRAM.fault s
    | .bit dest =>
      match IntRAM.address s.core.memory dest with
      | some a => ⟨⟨s.core.pc+1,Function.update s.core.memory a (b.val:ℤ)⟩,.running,s.time+1⟩
      | none => RandomIntRAM.fault s
    | .oracle _ _ _ _ => RandomIntRAM.fault s

theorem one_step (P : Program) (no : RandomIntRAM.NoOracle P) (s : State) :
    RandomIntRAM.step P RandomIntRAM.noOracles s = (PMF.uniformOfFintype (Fin 2)).map (fun b => next P b s) := by
  classical
  have constant (u : State) : PMF.pure u=(PMF.uniformOfFintype (Fin 2)).map (fun _ => u) := (PMF.map_const ..).symm
  by_cases hs : s.status ≠ .running
  · simp only [RandomIntRAM.step,next,if_pos hs];exact constant _
  simp only [RandomIntRAM.step,next,if_neg hs]
  cases read : P.getD s.core.pc (.deterministic .halt) with
  | deterministic op =>
    cases op <;> first | exact constant _ | cases h : IntRAM.step (RandomIntRAM.deterministicCode P) s.core <;> simpa [h] using constant _
  | bit dst => cases h : IntRAM.address s.core.memory dst with
    | none => simpa only [h] using constant (RandomIntRAM.fault s)
    | some a => simp only [h]
  | oracle key st len out =>
    by_cases small : s.core.pc < P.length
    · rw [← List.getElem_eq_getD (h:=small)] at read
      exact (no key st len out (read ▸ List.getElem_mem small)).elim
    · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt small)] at read

def schedule (P : Program) (tape : ℕ → Fin 2) (s : State) : ℕ → State
  | 0 => s
  | n+1 => next P (tape n) (schedule P tape s n)

def live (pc : ℕ) (m : Memory) (t : ℕ) : State := ⟨⟨pc,m⟩,.running,t⟩

def written (m : Memory) (a : ℕ) (bits : ℕ → Fin 2) : ℕ → Memory
  | 0 => m
  | k+1 => Function.update (Function.update (written m a bits k) (a+k) ((bits k).val:ℤ)) 0 ((a+k+1:ℕ):ℤ)

private theorem ptr (m : Memory) (a : ℕ) (bits : ℕ → Fin 2) (k : ℕ) (h : m 0=(a:ℤ)) :
    written m a bits k 0=((a+k:ℕ):ℤ) := by cases k <;> simp [written,h,add_assoc]

private theorem frame (m : Memory) (a : ℕ) (bits : ℕ → Fin 2) (k j : ℕ)
    (off : j ≠ 0) (away : j<a ∨ a+k ≤ j) : written m a bits k j=m j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [written,Function.update_of_ne off,Function.update_of_ne (show j ≠ a+k by omega)]
    exact ih (by omega)

private theorem digits (m : Memory) (a : ℕ) (bits : ℕ → Fin 2) (k i : ℕ) (lo : 2 ≤ a) (hi : i<k) :
    written m a bits k (a+i)=((bits i).val:ℤ) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [written,Function.update_of_ne (show a+i ≠ 0 by omega)]
    by_cases same : i=k
    · subst i;simp
    · rw [Function.update_of_ne (by omega : a+i ≠ a+k)]
      exact ih (by omega)

private theorem written_congr (m : Memory) (a k : ℕ) (f g : ℕ → Fin 2) (h : ∀ i<k, f i=g i) :
    written m a f k=written m a g k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [written,written,ih (fun i hi => h i (by omega)),h k (by omega)]

private theorem projection {P : Program} {pc : ℕ} {op : IntRAM.Instruction}
    (i : P.getD pc (.deterministic .halt)=.deterministic op) :
    (RandomIntRAM.deterministicCode P).getD pc .halt=op := by
  simp only [RandomIntRAM.deterministicCode,List.getD_eq_getElem?_getD,List.getElem?_map] at *
  cases u : P[pc]? with
  | none => simpa [u] using i
  | some ins =>
    simp only [u,Option.getD_some] at i
    subst ins
    simp

private theorem four (P : Program) (pc : ℕ) (located : Located P pc)
    (a last t : ℕ) (m : Memory) (lo : 2 ≤ a) (p : m 0=(a:ℤ)) (q : m 1=(last:ℤ)) (go : a<last)
    (b c d e : Fin 2) :
    next P e (next P d (next P c (next P b (live pc m t))))=
      live pc (Function.update (Function.update m a (c.val:ℤ)) 0 ((a+1:ℕ):ℤ)) (t+4) := by
  have i0 : P.getD pc (.deterministic .halt) = .deterministic (.branch .ge (.direct 0) (.direct 1) (pc+4)) := located ⟨0,by decide⟩
  have i1 : P.getD (pc+1) (.deterministic .halt)=.bit (.indirect 0) := located ⟨1,by decide⟩
  have i2 : P.getD (pc+2) (.deterministic .halt)=.deterministic (.arithmetic .add (.direct 0) (.constant 1) (.direct 0)) := located ⟨2,by decide⟩
  have i3 : P.getD (pc+3) (.deterministic .halt)=.deterministic (.branch .eq (.constant 0) (.constant 0) pc) := located ⟨3,by decide⟩
  have first : next P b (live pc m t)=live (pc+1) m (t+1) := by
    simp only [next,live,ne_eq,not_true_eq_false,if_false,i0,IntRAM.step,projection i0,IntRAM.read,IntRAM.comparison,p,q];simp [show ¬last ≤ a by omega]
  have draw : next P c (live (pc+1) m (t+1))=live (pc+2) (Function.update m a (c.val:ℤ)) (t+2) := by
    simp only [next,live,ne_eq,not_true_eq_false,if_false,i1,IntRAM.address,p];simp
  let v := Function.update m a (c.val:ℤ)
  have vp : v 0=(a:ℤ) := (Function.update_of_ne (by omega : 0 ≠ a) _ _).trans p
  have advance : next P d (live (pc+2) v (t+2))=live (pc+3) (Function.update v 0 ((a+1:ℕ):ℤ)) (t+3) := by
    simp only [next,live,ne_eq,not_true_eq_false,if_false,i2,IntRAM.step,projection i2,IntRAM.read,IntRAM.address,IntRAM.arithmetic,vp];simp
  rw [first,draw,advance]
  simp only [next,live,ne_eq,not_true_eq_false,if_false,i3,IntRAM.step,projection i3,IntRAM.read,IntRAM.comparison];rfl

private theorem drawPrefix (P : Program) (pc a w t : ℕ) (m : Memory) (lo : 2 ≤ a)
    (p : m 0=(a:ℤ)) (q : m 1=((a+w:ℕ):ℤ)) (loc : Located P pc) (tape : ℕ → Fin 2) (k : ℕ) (hk : k ≤ w) :
    schedule P tape (live pc m t) (4*k)=live pc (written m a (fun i => tape (4*i+1)) k) (t+4*k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let v:=written m a (fun i => tape (4*i+1)) k
    have sub := ih (by omega)
    have c := four P pc loc (a+k) (a+w) (t+4*k) v (by omega) (ptr m a _ k p)
      ((frame m a _ k 1 (by decide) (.inl (by omega))).trans q) (by omega)
      (tape (4*k)) (tape (4*k+1)) (tape (4*k+2)) (tape (4*k+3))
    rw [Nat.mul_succ]
    simpa only [schedule,sub,written,Nat.add_assoc] using c

private theorem haltDraw (P : Program) (pc a w t : ℕ) (m : Memory) (lo : 2 ≤ a)
    (p : m 0=(a:ℤ)) (q : m 1=((a+w:ℕ):ℤ)) (loc : Located P pc) (tape : ℕ → Fin 2) :
    schedule P tape (live pc m t) (4*w+1)=live (pc+4) (written m a (fun i => tape (4*i+1)) w) (t+(4*w+1)) := by
  let v:=written m a (fun i => tape (4*i+1)) w
  have i0 : P.getD pc (.deterministic .halt) = .deterministic (.branch .ge (.direct 0) (.direct 1) (pc+4)) := loc ⟨0,by decide⟩
  have vp : v 0=((a+w:ℕ):ℤ) := ptr m a _ w p
  have vq : v 1=((a+w:ℕ):ℤ) := (frame m a _ w 1 (by decide) (.inl (by omega))).trans q
  rw [schedule,drawPrefix P pc a w t m lo p q loc tape w le_rfl]
  change next P _ (live pc v _) = _
  simp only [next,live,ne_eq,not_true_eq_false,if_false,i0,IntRAM.step,projection i0,IntRAM.read,IntRAM.comparison,vp,vq];simp [v,Nat.add_assoc]

private theorem replay (P : Program) (s : State) (k : ℕ) (tape : ℕ → Fin 2) :
    RandomIntRAM.replayTape (next P) s k (fun i => tape i.val)=schedule P tape s k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change next P (tape k) (RandomIntRAM.replayTape (next P) s k (fun i => tape i.val))=_
    rw [ih];rfl

def digitAt {w : ℕ} (v : Fin (2^w)) (i : ℕ) : Fin 2 :=
  if h : i<w then finFunctionFinEquiv.symm v ⟨i,h⟩ else 0

def result (pc a w t : ℕ) (m : Memory) (v : Fin (2^w)) : State :=
  live (pc+4) (written m a (digitAt v) w) (t+(4*w+1))

/-- Execute the same four-instruction loop at any program location.
Exactly w fair instructions occur, and their joint effect is a uniform
binary integer on the whole range including leading zero digits. -/
theorem draw_law (P : Program) (pc a w t : ℕ) (m : Memory) (no : RandomIntRAM.NoOracle P)
    (lo : 2 ≤ a) (p : m 0=(a:ℤ)) (q : m 1=((a+w:ℕ):ℤ)) (loc : Located P pc) :
    RandomIntRAM.runSegment P (live pc m t) (4*w+1)=
      (PMF.uniformOfFintype (Fin (2^w))).map (result pc a w t m) := by
  let pos (i : Fin w) : Fin (4*w+1) := ⟨4*i.val+1,by have := i.isLt;omega⟩
  apply RandomIntRAM.runSegment_selectedWord P (next P) (one_step P no) _ pos
    (fun i j h => Fin.ext (by have := congrArg Fin.val h;dsimp [pos] at this;omega))
  intro t0
  let tape (i : ℕ) : Fin 2 := if h : i<4*w+1 then t0 ⟨i,h⟩ else 0
  have re : (fun i : Fin (4*w+1) => tape i.val)=t0 := by funext i;simp only [tape,dif_pos i.isLt]
  rw [← re, replay,haltDraw P pc a w t m lo p q loc tape]
  unfold result
  congr 1
  apply written_congr
  intro i hi
  simp [digitAt,hi,pos]

theorem result_spec (pc a w t : ℕ) (m : Memory) (v : Fin (2^w)) (lo : 2 ≤ a) :
    CRT.BitRAM.NaturalWord (result pc a w t m v).core.memory a w v.val ∧
      (∀ j, j ≠ 0 → (j<a ∨ a+w ≤ j) → (result pc a w t m v).core.memory j=m j) := by
  refine ⟨⟨v.isLt,fun i hi => ?_⟩,fun j off away => frame m a (digitAt v) w j off away⟩
  have eq := digits m a (digitAt v) w i lo hi
  change written m a (digitAt v) w (a+i)=_
  rw [eq]
  simp only [digitAt,dif_pos hi]
  rfl

end ANTLocal.Ch15.SEFFairWord
