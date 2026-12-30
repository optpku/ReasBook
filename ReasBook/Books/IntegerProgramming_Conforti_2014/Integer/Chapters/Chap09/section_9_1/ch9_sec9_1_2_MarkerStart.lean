/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SharedMarkers

/-! Starting with raw bits, first reverse them with one tag per bit.
On each return trip put j new markers over the remaining tagged bits.
The sentinel protects the reconstructed suffix. -/
namespace FlatnessBits.MarkerStart
open ProgramChain SharedMarkers

def entry : ℕ → ℕ
  | 0 => 3
  | i+1 => 16+i

def stamps : ℕ → Program
  | 0 => []
  | i+1 => stamps i ++ [.push true false (entry i)]

def pre (j : ℕ) : Program :=
  [.pop false 3 1 2, .push true false 4, .push true true 4,
   .push false true 5, .push true true 0,
   .pop true 14 6 7, .push false false 5, .pop true 7 8 10,
   .pop false 8 9 12, .push true false 8, .pop false 10 11 13, .push true false 10,
   .push false false (entry j), .push false true (entry j),
   .pop false 14 15 (16+j+2), .push true false 14] ++ stamps j

def program (j : ℕ) := pre j ++ code.map (shift (pre j).length)

theorem size (j : ℕ) : (stamps j).length = j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [stamps,List.length_append,ih];rfl

theorem length (j : ℕ) : (pre j).length = 16+j := by
  rw [pre,List.length_append,size];rfl

theorem address {i j : ℕ} (h : i < j) :
    (program j)[entry (i+1)]? = some (.push true false (entry i)) := by
  have aux : (stamps j)[i]? = some (.push true false (entry i)) := by
    induction j with
    | zero => omega
    | succ j ih =>
      rw [stamps]
      by_cases he : i = j
      · rw [List.getElem?_append_right (by rw [size];omega),size,he,Nat.sub_self];rfl
      · rw [List.getElem?_append_left (by rw [size];omega)]
        exact ih (by omega)
  rw [program,entry,List.getElem?_append_left (by rw [length];omega),
    pre,List.getElem?_append_right (by change (16:ℕ) ≤ 16+i;omega)]
  simpa using aux

def tagged : Bits → Bits
  | [] => []
  | b::xs => true :: b :: tagged xs

def work (k : ℕ) (bs : Bits) := zeros k ++ tagged bs

theorem stamp {i j : ℕ} (hi : i ≤ j) (k : ℕ) (bs xs : Bits) :
    Steps (program j) ⟨entry i,xs,work k bs,[]⟩ ⟨3,xs,work (k+i) bs,[]⟩ i := by
  induction i generalizing k with
  | zero => exact stop
  | succ i ih =>
    rw [show k+(i+1)=k+1+i by omega]
    exact step (address hi) rfl (ih (by omega) (k+1))

theorem reverse (j : ℕ) (xs acc : Bits) :
    Steps (program j) ⟨0,xs,tagged acc,[]⟩ ⟨3,[],tagged (xs.reverse ++ acc),[]⟩
      (3*xs.length+1) := by
  induction xs generalizing acc with
  | nil => exact step rfl rfl stop
  | cons b xs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 3*(xs.length+1)+1=3*xs.length+1+3 by omega]
    cases b <;> exact step rfl rfl (step rfl rfl (step rfl rfl (ih _)))

theorem clear (j k u : ℕ) (bs xs : Bits) :
    Steps (program j) ⟨5,hold u xs,work k bs,[]⟩
      ⟨5,hold (u+k) xs,tagged bs,[]⟩ (2*k) := by
  induction k generalizing u with
  | zero => exact stop
  | succ k ih =>
    rw [show 2*(k+1)=2*k+2 by omega,show u+(k+1)=u+1+k by omega]
    exact step rfl rfl (step rfl rfl (ih (u+1)))

theorem recover (j k u : ℕ) (bs xs : Bits) (b : Bool) :
    Steps (program j) ⟨if b then 10 else 8,hold u xs,work k bs,[]⟩
      ⟨entry j,b :: xs,work (k+u) bs,[]⟩ (2*u+2) := by
  induction u generalizing k with
  | zero => cases b <;> exact step rfl rfl (step rfl rfl stop)
  | succ u ih =>
    rw [show 2*(u+1)+2=2*u+2+2 by omega,show k+(u+1)=k+1+u by omega]
    specialize ih (k+1)
    cases b <;> exact step rfl rfl (step rfl rfl ih)

theorem restore (j k : ℕ) (bs xs : Bits) (b : Bool) :
    Steps (program j) ⟨3,xs,work k (b::bs),[]⟩
      ⟨3,b :: xs,work (k+j) bs,[]⟩ (4*k+5+j) := by
  have a : Steps (program j) ⟨3,xs,work k (b::bs),[]⟩
      ⟨5,hold 0 xs,work k (b::bs),[]⟩ 1 := step rfl rfl stop
  have d : Steps (program j) ⟨5,hold k xs,tagged (b::bs),[]⟩
      ⟨if b then 10 else 8,hold k xs,work 0 bs,[]⟩ 2 := by
    cases b <;> exact step rfl rfl (step rfl rfl stop)
  have hc := clear j k 0 (b::bs) xs
  have hr := recover j 0 k bs xs b
  rw [Nat.zero_add] at hc hr
  rw [show 4*k+5+j=1+(2*k+(2+(2*k+2+j))) by omega]
  exact join a (join hc (join d (join hr (stamp le_rfl _ _ _))))

theorem last (j k u : ℕ) (xs : Bits) :
    Steps (program j) ⟨14,hold u xs,zeros k,[]⟩
      (move (pre j).length ⟨2,xs,zeros (k+u),[]⟩) (2*u+1) := by
  induction u generalizing k with
  | zero =>
    rw [length]
    exact step rfl rfl stop
  | succ u ih =>
    rw [show 2*(u+1)+1=2*u+1+2 by omega,show k+(u+1)=k+1+u by omega]
    exact step rfl rfl (step rfl rfl (ih (k+1)))

def restoreCost (j k n : ℕ) := (4*k+5+j)*n+2*j*n*(n+1)+4*k+3

theorem restore_all (j k : ℕ) (bs xs : Bits) :
    Steps (program j) ⟨3,xs,work k bs,[]⟩
      (move (pre j).length ⟨2,bs.reverse ++ xs,zeros (k+j*bs.length),[]⟩)
      (restoreCost j k bs.length) := by
  induction bs generalizing xs k with
  | nil =>
    have hc := clear j k 0 [] xs
    have he := last j 0 k xs
    rw [Nat.zero_add] at hc he
    have a : Steps (program j) ⟨3,xs,work k [],[]⟩ ⟨5,hold 0 xs,work k [],[]⟩ 1 :=
      step rfl rfl stop
    have d : Steps (program j) ⟨5,hold k xs,[],[]⟩ ⟨14,hold k xs,[],[]⟩ 1 :=
      step rfl rfl stop
    simp only [List.reverse_nil,List.nil_append,List.length_nil,Nat.mul_zero,Nat.add_zero]
    rw [show restoreCost j k 0=1+(2*k+(1+(2*k+1))) by unfold restoreCost;ring]
    exact join a (join hc (join d he))
  | cons b bs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show k+j*(bs.length+1)=k+j+j*bs.length by ring,
      show restoreCost j k (bs.length+1)=4*k+5+j+restoreCost j (k+j) bs.length by
        unfold restoreCost;ring]
    exact join (restore j k bs xs b) (ih (k+j) _)

def setup (j n : ℕ) := 3*n+1+restoreCost j 0 n

theorem ready (j : ℕ) (xs : Bits) :
    Steps (program j) {left := xs}
      (move (pre j).length ⟨2,xs,zeros (j*xs.length),[]⟩) (setup j xs.length) := by
  have h := join (reverse j xs []) (restore_all j 0 (xs.reverse ++ []) [])
  simpa only [List.append_nil,List.reverse_reverse,List.length_reverse,Nat.zero_add] using h

def elapsed (j : ℕ) (zs : List ℤ) :=
  charge (j*(input zs).length) zs+2+setup j (input zs).length

theorem execution (j : ℕ) (hj : 0 < j) (zs : List ℤ) :
    run (program j) (input zs) (elapsed j zs) =
      some (output (j*(input zs).length) zs,elapsed j zs) := by
  let w := j*(input zs).length
  have h : (input zs).length ≤ w := Nat.le_mul_of_pos_left _ hj
  have b := batch w zs [] [] h
  rw [List.append_nil,List.append_nil] at b
  have e : execute code 2 ⟨2,[],zeros w,(output w zs).reverse⟩ = some (output w zs,2) := by
    change some ((output w zs).reverse.reverse,2) = _
    rw [List.reverse_reverse]
  have hc := (relocated (pre j) code ⟨2,input zs,zeros w,[]⟩ (2+charge w zs)).trans (b e)
  rw [Nat.add_comm 2 (charge w zs)] at hc
  exact ready j _ hc

open Polynomial
noncomputable def budget (j : ℕ) : Polynomial ℕ :=
  C (7*j)*X^2+C (13+3*j)*X+6

noncomputable def solver (j : ℕ) : Solver := ⟨program j,budget j⟩

theorem counted (j : ℕ) (hj : 0 < j) (zs : List ℤ) :
    elapsed j zs ≤ (budget j).eval (input zs).length := by
  have hb := bound (j*(input zs).length) zs (Nat.le_mul_of_pos_left _ hj)
  simp only [elapsed,setup,restoreCost,budget,eval_add,eval_mul,eval_C,eval_X,
    eval_ofNat,eval_pow]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right hb 2) _)
  exact le_of_eq (by ring)

theorem produces (j : ℕ) (hj : 0 < j) (zs : List ℤ) :
    (solver j).Produces (input zs) (output (j*(input zs).length) zs) :=
  ⟨_,run_mono (execution j hj zs) (counted j hj zs)⟩

end FlatnessBits.MarkerStart

namespace FlatnessBits.MarkerStart
open LiftPath QueuePathWriter ReplayWords
open SharedMarkers (input output)
variable {k n : ℕ}

/-- All entries are serialized in the same order as the path tape,
with the terminal point at its end. -/
def entries (p : LiftPath.Path k n) (z : Fin k → ℤ) := fields p ++ List.ofFn z

theorem encoded (p : LiftPath.Path k n) (z : Fin k → ℤ) :
    SharedMarkers.input (entries p z) = ReplayWords.input p z := by
  rw [SharedMarkers.input,entries,List.flatMap_append,QueuePathWriter.data];rfl

theorem path_run (p : LiftPath.Path k n) (z : Fin k → ℤ) :
    let xs := ReplayWords.input p z
    let t := elapsed n.factorial (entries p z)
    run (program n.factorial) xs t =
      some (output (n.factorial*xs.length) (entries p z),t) ∧ t ≤ (budget n.factorial).eval xs.length := by
  simpa only [encoded] using And.intro (execution n.factorial (Nat.factorial_pos n) (entries p z))
    (counted n.factorial (Nat.factorial_pos n) (entries p z))

theorem halts {xs : Bits} (h : ReplayPack.Valid k n xs) :
    TotalRun.Halts (program n.factorial) xs := by
  obtain ⟨p,z,rfl⟩ := h
  exact ⟨_,_,_,(path_run p z).1⟩

def emit (k n : ℕ) (xs : Bits) (h : ReplayPack.Valid k n xs) :=
  TotalRun.run (program n.factorial) xs (halts h)

theorem emitted (p : LiftPath.Path k n) (z : Fin k → ℤ)
    (h : ReplayPack.Valid k n (ReplayWords.input p z)) :
    let xs := ReplayWords.input p z
    emit k n xs h = (output (n.factorial*xs.length) (entries p z),elapsed n.factorial (entries p z)) :=
  TotalRun.agrees _ (path_run p z).1

end FlatnessBits.MarkerStart
