/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFProposal
import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEFSamplingSafety
open ANTLocal
open ANTLocal.IntRAM (Memory)
open SEFFairWord (State Program next schedule live written Located)
open ANT.Ch4.AdaptiveDivision.StoreSafety (StoreBound)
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

private theorem update_bound {m:Memory} {B i:ℕ} {v:ℤ} (h:StoreBound B m) (hv:v.natAbs≤B):
    StoreBound B (Function.update m i v):=by
  intro j;by_cases same:j=i
  · subst j;simpa using hv
  · rw [Function.update_of_ne same];exact h j

private theorem written_bound (m:Memory) (a B w:ℕ) (bits:ℕ→Fin 2) (safe:StoreBound B m)
    (room:a+w≤B) (one:1≤B):∀k≤w,StoreBound B (written m a bits k):=by
  intro k;induction k with
  | zero => intro _;exact safe
  | succ k ih =>
    intro hk;apply update_bound (update_bound (ih (by omega)) ?_) ?_
    · simpa using (show (bits k).val≤B by have:= (bits k).isLt;omega)
    · simpa only[Int.natAbs_natCast] using (show a+k+1≤B by omega)

private theorem four_prefix (P:Program) (pc a last time B:ℕ) (m:Memory)
    (loc:Located P pc) (lo:2≤a) (p:m 0=(a:ℤ)) (q:m 1=(last:ℤ))
    (go:a<last) (room:last≤B) (safe:StoreBound B m) (b c d:Fin 2):
    StoreBound B (next P b (live pc m time)).core.memory ∧
    StoreBound B (next P c (next P b (live pc m time))).core.memory ∧
    StoreBound B (next P d (next P c (next P b (live pc m time)))).core.memory:=by
  have i0:P.getD pc (.deterministic .halt)=.deterministic (.branch .ge (.direct 0) (.direct 1) (pc+4)):=loc ⟨0,by decide⟩
  have i1:P.getD (pc+1) (.deterministic .halt)=.bit (.indirect 0):=loc ⟨1,by decide⟩
  have i2:P.getD (pc+2) (.deterministic .halt)=.deterministic (.arithmetic .add (.direct 0) (.constant 1) (.direct 0)):=loc ⟨2,by decide⟩
  have first:next P b (live pc m time)=live (pc+1) m (time+1):=by
    simp only [next,live,ne_eq,not_true_eq_false,if_false,i0,IntRAM.step,projection i0,IntRAM.read,IntRAM.comparison,p,q];simp [show ¬last≤a by omega]
  have draw:next P c (live (pc+1) m (time+1))=live (pc+2) (Function.update m a (c.val:ℤ)) (time+2):=by
    simp only [next,live,ne_eq,not_true_eq_false,if_false,i1,IntRAM.address,p];simp
  let v:=Function.update m a (c.val:ℤ)
  have vp:v 0=(a:ℤ):=(Function.update_of_ne (by omega:0≠a) _ _).trans p
  have advance:next P d (live (pc+2) v (time+2))=live (pc+3) (Function.update v 0 ((a+1:ℕ):ℤ)) (time+3):=by
    simp only [next,live,ne_eq,not_true_eq_false,if_false,i2,IntRAM.step,projection i2,IntRAM.read,IntRAM.address,IntRAM.arithmetic,vp];simp
  have sv:StoreBound B v:=update_bound safe (by simpa using(show c.val≤B by have:=c.isLt;omega))
  rw [first,draw];change StoreBound B m ∧ StoreBound B v ∧ _
  rw [advance];exact ⟨safe,sv,update_bound sv (by simpa only[Int.natAbs_natCast] using(show a+1≤B by omega))⟩

theorem schedule_bound (P:Program) (pc a w time B:ℕ) (m:Memory)
    (loc:Located P pc) (lo:2≤a) (p:m 0=(a:ℤ)) (q:m 1=((a+w:ℕ):ℤ))
    (room:a+w≤B) (safe:StoreBound B m) (tape:ℕ→Fin 2) (t:ℕ) (ht:t≤4*w+1):
    StoreBound B (schedule P tape (live pc m time) t).core.memory:=by
  have wb:=written_bound m a B w (fun i=>tape (4*i+1)) safe room (by omega)
  by_cases last:t=4*w+1
  · subst t;rw [haltDraw P pc a w time m lo p q loc tape];exact wb w le_rfl
  · let k:=t/4
    let r:=t%4
    have kr:t=4*k+r:=by dsimp[k,r];omega
    have rk:r<4:=Nat.mod_lt _ (by decide)
    have kw:k≤w:=by omega
    have atK:=drawPrefix P pc a w time m lo p q loc tape k kw
    by_cases stop:k=w
    · have rz:r=0:=by omega
      rw [kr,rz,Nat.add_zero,atK];exact wb k kw
    · have pfx:=four_prefix P pc (a+k) (a+w) (time+4*k) B
        (written m a (fun i=>tape (4*i+1)) k) loc (by omega) (ptr m a _ k p)
        ((frame m a _ k 1 (by decide) (.inl (by omega))).trans q) (by omega) room (wb k kw)
        (tape (4*k)) (tape (4*k+1)) (tape (4*k+2))
      rw [kr]
      interval_cases r
      · rw [Nat.add_zero,atK];exact wb k kw
      · simpa only[schedule,atK]using pfx.1
      · simpa only[schedule,atK]using pfx.2.1
      · simpa only[schedule,atK]using pfx.2.2

theorem sample_bound (P:Program) (pc a w time B:ℕ) (m:Memory)
    (no:RandomIntRAM.NoOracle P) (loc:Located P pc) (lo:2≤a) (p:m 0=(a:ℤ))
    (q:m 1=((a+w:ℕ):ℤ)) (room:a+w≤B) (safe:StoreBound B m):
    ∀t≤4*w+1,∀z∈(RandomIntRAM.runSegment P (live pc m time) t).support,StoreBound B z.core.memory:=by
  intro t ht z hz
  rw [RandomIntRAM.runSegment_eq_uniformTape P (next P) (SEFFairWord.one_step P no)]at hz
  obtain ⟨bits,_,hit⟩:=(PMF.mem_support_map_iff ..).mp hz
  subst z
  let tape:ℕ→Fin 2:=fun i=>if h:i<t then bits ⟨i,h⟩ else 0
  have ext:(fun i:Fin t=>tape i.val)=bits:=by funext i;simp[tape,i.isLt]
  rw [←ext,replay]
  exact schedule_bound P pc a w time B m loc lo p q room safe tape t ht
end ANTLocal.Ch15.SEFSamplingSafety
end
