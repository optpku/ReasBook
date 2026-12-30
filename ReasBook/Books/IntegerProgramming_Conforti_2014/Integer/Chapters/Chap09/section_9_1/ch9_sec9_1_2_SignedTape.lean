/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DirectPath
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CertificateReader

/-! Raw signed words. Neither the magnitude nor the remaining input length is
computed by the scanner. A successful trace determines every consumed bit,
even for nonminimal payloads. -/
namespace FlatnessBits.SignedTape
open Binary ReadSystem
abbrev Word := Bool × Bits

def take : Parser Word := fun xs ↦ do
  let (b :: bs,ys,t) ← DirectPath.signed xs | none
  return ((b,bs),ys,t)

def put (w : Word) := w.1 :: frame w.2

def value (w : Word) : ℤ :=
  let k := (w.2.foldr Nat.bit 0 : ℕ)
  if w.1 then -(k : ℤ) else k

theorem scan_inverse (xs acc : Bits) (i : ℕ) {ds tail : Bits} {t : ℕ}
    (h : Cursor.scan xs acc i = some (ds,tail,t)) :
    ∃ bs : Bits, xs = frame bs ++ tail ∧ ds = acc.reverse ++ bs ∧
      t = i + 3*bs.length + 2 := by
  induction xs,acc,i using Cursor.scan.induct with
  | case1 | case2 => simp [Cursor.scan] at h
  | case3 ys a u =>
    simp only [Cursor.scan,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨[],rfl,(List.append_nil _).symm,by simp⟩
  | case4 b ys a u ih =>
    rw [Cursor.scan] at h
    obtain ⟨bs,rfl,hd,ht⟩ := ih h
    refine ⟨b::bs,rfl,?_,?_⟩
    · simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using hd
    · rw [List.length_cons]; omega

theorem scan_forward (bs tail acc : Bits) (i : ℕ) :
    Cursor.scan (frame bs ++ tail) acc i =
      some (acc.reverse ++ bs,tail,i + 3*bs.length + 2) := by
  induction bs generalizing acc i with
  | nil => simp [frame,Cursor.scan]
  | cons b bs ih =>
    rw [frame,List.cons_append,List.cons_append,Cursor.scan,ih,List.reverse_cons,
      List.append_assoc,List.singleton_append,List.length_cons]
    congr 3
    omega

theorem take_iff (xs : Bits) (w : Word) (ys : Bits) (t : ℕ) :
    take xs = some (w,ys,t) ↔ xs = put w ++ ys ∧ t = 3*w.2.length+4 := by
  constructor
  · intro h
    cases xs with
    | nil => contradiction
    | cons b xs =>
      rw [take,DirectPath.signed] at h
      obtain ⟨⟨ds,zs,j⟩,he,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨bs,rfl,rfl,rfl⟩ := scan_inverse _ _ _ he
      change some ((b,bs),zs,2+3*bs.length+2) = some (w,ys,t) at h
      cases h
      exact ⟨rfl,by dsimp; omega⟩
  · rintro ⟨rfl,rfl⟩
    rw [put,List.cons_append,take,DirectPath.signed,scan_forward]
    rw [show 2+3*w.2.length+2 = 3*w.2.length+4 by omega]
    rfl

def tape {n : ℕ} (ws : Fin n → Word) := (List.ofFn ws).flatMap put
def charge {n : ℕ} (ws : Fin n → Word) := ∑ i, (3*(ws i).2.length + 4)

theorem many_iff {n : ℕ} (xs : Bits) (ws : Fin n → Word) (ys : Bits) (t : ℕ) :
    many take n xs = some (ws,ys,t) ↔ xs = tape ws ++ ys ∧ t = charge ws := by
  induction n generalizing xs t with
  | zero =>
    have e : (Fin.elim0 : Fin 0 → Word) = ws := Subsingleton.elim _ _
    simp [many,e,tape,charge,eq_comm]
  | succ n ih =>
    have split : tape ws ++ ys = put (ws 0) ++ (tape (Fin.tail ws) ++ ys) := by
      rw [tape,List.ofFn_succ,List.flatMap_cons,List.append_assoc]; rfl
    have sum : charge ws = 3*(ws 0).2.length + 4 + charge (Fin.tail ws) :=
      Fin.sum_univ_succ _
    rw [split,sum,many]
    constructor
    · intro h
      obtain ⟨⟨a,m,u⟩,ha,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨v,r,i⟩,hv,h⟩ := Option.bind_eq_some_iff.mp h
      change some (Fin.cons a v,r,u+i) = some (ws,ys,t) at h
      cases h
      obtain ⟨rfl,rfl⟩ := (ih m v i).mp hv
      simpa [Fin.tail_def] using (take_iff _ _ _ _).mp ha
    · rintro ⟨rfl,rfl⟩
      have ht := (take_iff _ (ws 0) (tape (Fin.tail ws) ++ ys) _).mpr ⟨rfl,rfl⟩
      simp only [Option.bind_eq_bind,Option.bind_some,ht,
        (ih _ (Fin.tail ws) _).mpr ⟨rfl,rfl⟩,Fin.cons_self_tail,Option.pure_def]

theorem one_value (xs : Bits) :
    (take xs).map (fun y ↦ (value y.1,y.2)) = DirectPath.int xs := by
  unfold take DirectPath.int
  rcases DirectPath.signed xs with _ | ⟨_ | ⟨b,bs⟩,ys,t⟩ <;> rfl

theorem many_value (n : ℕ) (xs : Bits) :
    (many take n xs).map (fun y ↦ (value ∘ y.1,y.2)) = many DirectPath.int n xs := by
  induction n generalizing xs with
  | zero =>
    have e : value ∘ (Fin.elim0 : Fin 0 → Word) = Fin.elim0 := Subsingleton.elim _ _
    simp [many,e]
  | succ n ih =>
    simp only [many, ← one_value, ← ih,Option.bind_eq_bind]
    rcases take xs with _ | ⟨a,ys,t⟩
    · rfl
    simp only [Option.map_some,Option.bind_some]
    rcases many take n ys with _ | ⟨v,zs,u⟩
    · rfl
    have e : value ∘ Fin.cons a v = Fin.cons (value a) (value ∘ v) := by
      funext i; cases i using Fin.cases <;> simp
    simp [e]

theorem size {n : ℕ} (ws : Fin n → Word) :
    2*charge ws = 3*(tape ws).length + 2*n := by
  induction n with
  | zero => simp [tape,charge]
  | succ n ih =>
    have e : tape ws = put (ws 0) ++ tape (Fin.tail ws) := by
      rw [tape,List.ofFn_succ,List.flatMap_cons];rfl
    have c : charge ws = 3*(ws 0).2.length + 4 + charge (Fin.tail ws) :=
      Fin.sum_univ_succ _
    rw [e,c,List.length_append,put,List.length_cons,SystemFrames.frame_length]
    have := ih (Fin.tail ws)
    omega

end FlatnessBits.SignedTape
