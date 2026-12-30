/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReplaySpace

/-! Field setup in the affine replay of (9.9). The writer takes the width
word and the current unread stack. It serializes one zero per marker, a
delimiter, then the entire unread stack. The next program starts with an
empty right stack, loads the markers and runs the signed digit reader. -/
namespace FlatnessBits.FieldReload
open ProgramChain ReadDigits Binary

def writer : Program :=
  [.pop false 2 1 1, .emit false 0, .emit true 3,
   .pop true 6 4 5, .emit false 3, .emit true 3, .halt]

def zeros (w : ℕ) : Bits := List.replicate w false

def wire (w : ℕ) (xs : Bits) := zeros w ++ (true::xs)

theorem suffix (xs acc : Bits) :
    execute writer (2*xs.length+2) ⟨3,[],xs,acc⟩ =
      some (acc.reverse ++ xs,2*xs.length+2) := by
  induction xs generalizing acc with
  | nil => rw [List.append_nil];rfl
  | cons b xs ih =>
    have h : Steps writer ⟨3,[],b::xs,acc⟩ ⟨3,[],xs,b::acc⟩ 2 := by
      cases b <;> exact step rfl rfl (step rfl rfl stop)
    rw [List.length_cons,show 2*(xs.length+1)+2 = 2*xs.length+2+2 by omega]
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using h (ih _)

theorem serialized (r xs acc : Bits) :
    execute writer (2*(r.length+xs.length)+4) ⟨0,r,xs,acc⟩ =
      some (acc.reverse ++ wire r.length xs,2*(r.length+xs.length)+4) := by
  induction r generalizing acc with
  | nil =>
    have h : Steps writer ⟨0,[],xs,acc⟩ ⟨3,[],xs,true::acc⟩ 2 :=
      step rfl rfl (step rfl rfl stop)
    simpa [wire,zeros,List.append_assoc] using h (suffix xs _)
  | cons b r ih =>
    have h : Steps writer ⟨0,b::r,xs,acc⟩ ⟨0,r,xs,false::acc⟩ 2 := by
      cases b <;> exact step rfl rfl (step rfl rfl stop)
    rw [List.length_cons,show 2*(r.length+1+xs.length)+4 =
      2*(r.length+xs.length)+4+2 by omega]
    simpa [wire,zeros,List.replicate_succ,List.append_assoc] using h (ih _)

def pack (r xs : Bits) : Bits × ℕ :=
  TotalRun.follow writer ⟨0,r,xs,[]⟩ ⟨_,by rw [serialized];rfl⟩

theorem packed (r xs : Bits) :
    pack r xs = (wire r.length xs,2*(r.length+xs.length)+4) :=
  TotalRun.simulation _ (serialized r xs [])

def pre : Program := [.pop false 22 1 2, .push true false 0]
def machine : Program := pre ++ WideSigned.machine.map (shift pre.length)

private def tick (o : Option (Bits × Bits × ℕ)) := do
  let (v,ys,t) ← o
  return (v,ys,t+1)

theorem load (w : ℕ) (xs r out ys : Bits) (t : ℕ)
    (he : trace WideSigned.machine t ⟨0,xs,zeros w ++ r,[]⟩ = some (out,ys,t)) :
    trace machine (t+2*w+1) ⟨0,wire w xs,r,[]⟩ = some (out,ys,t+2*w+1) := by
  induction w generalizing r with
  | zero =>
    have e := QueueBoot.relocated pre WideSigned.machine ⟨0,xs,r,[]⟩ t
    change trace WideSigned.machine t ⟨0,xs,r,[]⟩ = _ at he
    change tick (trace (pre ++ WideSigned.machine.map (shift pre.length)) t
      (move pre.length ⟨0,xs,r,[]⟩)) = _
    rw [e,he];rfl
  | succ w ih =>
    have e : trace machine (t+2*w+1+2) ⟨0,wire (w+1) xs,r,[]⟩ =
        tick (tick (trace machine (t+2*w+1) ⟨0,wire w xs,false::r,[]⟩)) := rfl
    have h : zeros w ++ (false::r) = zeros (w+1) ++ r := by
      rw [zeros,zeros,List.replicate_succ',List.append_assoc,List.singleton_append]
    rw [show t+2*(w+1)+1=t+2*w+1+2 by omega,e,ih _ (by rw [h];exact he)]
    rfl

theorem spare {p : Program} {s : Config} {f g : ℕ} {u : Bits × Bits × ℕ}
    (he : trace p f s = some u) (h : f ≤ g) : trace p g s = some u := by
  induction f generalizing g s u with
  | zero => contradiction
  | succ f ih =>
    cases g with
    | zero => omega
    | succ g =>
      rw [trace] at he ⊢
      cases hi : p[s.pc]? with
      | none => simp [hi] at he
      | some i =>
        simp only [hi,Option.bind_eq_bind,Option.bind_some] at he ⊢
        cases ha : advance s i with
        | none => rwa [ha] at he
        | some v =>
          rw [ha] at he
          cases hv : trace p f v with
          | none => simp [hv] at he
          | some w => simpa only [hv,ih hv (Nat.le_of_succ_le_succ h)] using he

def read (r : Bits) : ReadSystem.Parser Bits := fun xs ↦ do
  let (a,c) := pack r xs
  let (v,ys,t) ← trace machine (3*c) ⟨0,a,[],[]⟩
  return (v,ys,c+t)

def charge (r xs : Bits) := 4*r.length+2*xs.length+5

theorem field_trace (r : Bits) (z : ℤ) (tail : Bits) (h : EncodingSize.integer z ≤ r.length) :
    let t := WideSigned.ticks r z+2*r.length+1
    trace machine t ⟨0,wire r.length (integer z ++ tail),[],[]⟩ =
      some (word r.length z,tail,t) := by
  have e : (zeros r.length).length = r.length := List.length_replicate
  have a := (WideSigned.field z (zeros r.length) tail (by rw [e];exact h)).2
  simp only [WideSigned.ticks,e] at a
  exact load _ _ _ _ _ _ (by rw [List.append_nil];exact a)

theorem field (r : Bits) (z : ℤ) (tail : Bits) (h : EncodingSize.integer z ≤ r.length) :
    read r (integer z ++ tail) = some (word r.length z,tail,
      WideRows.price r 1 (EncodingSize.integer z)+charge r (integer z ++ tail)) := by
  have ht : WideSigned.ticks r z+2*r.length+1 ≤ 3*(2*(r.length+(integer z ++ tail).length)+4) := by
    rw [EncodingSize.integer_eq] at h
    unfold WideSigned.ticks
    omega
  rw [read,packed]
  simp only [spare (field_trace r z tail h) ht,Option.bind_eq_bind,Option.bind_some,
    Option.pure_def,WideRows.price,EncodingSize.integer_eq,charge,WideSigned.ticks]
  congr 3; omega

theorem bound (r : Bits) (z : ℤ) (tail : Bits)
    (h : (integer z ++ tail).length ≤ r.length) :
    charge r (integer z ++ tail) ≤ 3*WideRows.price r 1 (EncodingSize.integer z) := by
  unfold charge WideRows.price
  omega

open Polynomial

noncomputable def solver : Solver := ⟨machine,6*X+6⟩

theorem produces (r : Bits) (z : ℤ) (tail : Bits) (h : EncodingSize.integer z ≤ r.length) :
    solver.Produces (wire r.length (integer z ++ tail)) (word r.length z) := by
  have ht : run machine (wire r.length (integer z ++ tail)) (WideSigned.ticks r z+2*r.length+1) =
      some (word r.length z,WideSigned.ticks r z+2*r.length+1) := by
    rw [run,← projection,field_trace r z tail h];rfl
  refine ⟨_,run_mono ht ?_⟩
  rw [EncodingSize.integer_eq] at h
  simp only [solver,eval_add,eval_mul,eval_ofNat,eval_X,wire,List.length_append,zeros,
    List.length_replicate,WideSigned.ticks]
  omega

end FlatnessBits.FieldReload

namespace FlatnessBits.FieldReload
open ReadSystem WideRows Binary
variable {n : ℕ}

/-- The shrinking unread suffix is included in each serialization.
Both size hypotheses follow from the workspace construction below. -/
theorem batch {α β : Type} (get : Parser β) (put : α → Bits) (out : α → β)
    (size : α → ℕ) (r : Bits) (c : ℕ)
    (h : ∀ a ys, size a ≤ r.length → (put a ++ ys).length ≤ r.length →
      ∃ t, get (put a ++ ys) = some (out a,ys,t) ∧
        price r c (size a) ≤ t ∧ t ≤ 4*price r c (size a))
    (v : Fin n → α) (tail : Bits) (hv : (∑ i, size (v i)) ≤ r.length)
    (hl : ((List.ofFn v).flatMap put ++ tail).length ≤ r.length) :
    ∃ t, many get n ((List.ofFn v).flatMap put ++ tail) = some (out ∘ v,tail,t) ∧
      price r (n*c) (∑ i, size (v i)) ≤ t ∧ t ≤ 4*price r (n*c) (∑ i, size (v i)) := by
  induction n with
  | zero =>
    have e : (Fin.elim0 : Fin 0 → β) = out ∘ v := Subsingleton.elim _ _
    exact ⟨0,by simp [many,e],by simp [price],by simp⟩
  | succ n ih =>
    let w := Fin.tail v
    have s : (∑ i, size (v i)) = size (v 0) + ∑ i, size (w i) := Fin.sum_univ_succ _
    rw [s] at hv
    have e : Fin.cons (out (v 0)) (out ∘ w) = out ∘ v := Fin.cons_self_tail (out ∘ v)
    have u : price r c (size (v 0)) + price r (n*c) (∑ i, size (w i)) =
        price r ((n+1)*c) (∑ i, size (v i)) := by rw [s];unfold price;ring
    rw [List.ofFn_succ,List.flatMap_cons,List.append_assoc] at hl ⊢
    obtain ⟨t,ht,lt,ut⟩ := h (v 0) ((List.ofFn w).flatMap put ++ tail) (by omega) hl
    have hs : ((List.ofFn w).flatMap put ++ tail).length ≤ r.length :=
      le_trans (Nat.le_add_left _ (put (v 0)).length) (by rw [← List.length_append];exact hl)
    obtain ⟨j,hj,lj,uj⟩ := ih w (by omega) hs
    rw [← u,many]
    refine ⟨t+j,?_,by omega,by omega⟩
    change ((get (put (v 0) ++ ((List.ofFn w).flatMap put ++ tail))).bind _) = _
    simp only [ht,hj,Option.bind_some,Option.bind_eq_bind,Option.pure_def,e]

def vec (r : Bits) (n : ℕ) := many (read r) n
def mat (r : Bits) (n k : ℕ) := many (vec r k) n

theorem vector_spec (r : Bits) (z : Fin n → ℤ) (ys : Bits)
    (h : EncodingSize.integerVector z ≤ r.length) (hl : (vector z ++ ys).length ≤ r.length) :
    ∃ t, vec r n (vector z ++ ys) = some (words r z,ys,t) ∧
      price r n (EncodingSize.integerVector z) ≤ t ∧ t ≤ 4*price r n (EncodingSize.integerVector z) := by
  have hc (a : ℤ) (tail : Bits) (ha : EncodingSize.integer a ≤ r.length)
      (he : (integer a ++ tail).length ≤ r.length) :
      ∃ t, read r (integer a ++ tail) = some (word r.length a,tail,t) ∧
        price r 1 (EncodingSize.integer a) ≤ t ∧ t ≤ 4*price r 1 (EncodingSize.integer a) :=
    ⟨_,field r a tail ha,by omega,by have := bound r a tail he;omega⟩
  simpa only [Nat.mul_one] using batch _ _ _ _ _ _ hc z ys h hl

theorem matrix_spec (r : Bits) (D : Matrix (Fin (n+1)) (Fin n) ℤ)
    (ys : Bits) (h : RestoreSize.matrixSize D ≤ r.length)
    (hl : (ResidualPath.rows D ++ ys).length ≤ r.length) :
    ∃ t, mat r (n+1) n (ResidualPath.rows D ++ ys) =
      some (fun i ↦ words r (D i),ys,t) ∧
      price r ((n+1)*n) (RestoreSize.matrixSize D) ≤ t ∧
      t ≤ 4*price r ((n+1)*n) (RestoreSize.matrixSize D) :=
  batch _ _ _ _ _ _ (vector_spec (n:=n) r) (fun i ↦ D i) ys h hl

end FlatnessBits.FieldReload

namespace FlatnessBits.FieldReload
open ReadSystem WideRows Binary
variable {n : ℕ}

/-- Extra instructions for serializing and reloading each signed field,
including all bits still unread at that step. -/
def ledger (r tail : Bits) : List ℤ → ℕ
  | [] => 0
  | a::as => charge r ((a::as).flatMap integer ++ tail) + ledger r tail as

theorem append_cost (r tail : Bits) (xs ys : List ℤ) :
    ledger r tail (xs ++ ys) =
      ledger r (ys.flatMap integer ++ tail) xs + ledger r tail ys := by
  induction xs with
  | nil => simp [ledger]
  | cons a xs ih =>
    simp only [List.cons_append,ledger,ih,List.flatMap_cons,List.flatMap_append,
      List.append_assoc, Nat.add_assoc]

theorem batch_exact {α β : Type} (get : Parser β) (put : α → Bits) (out : α → β)
    (size : α → ℕ) (parts : α → List ℤ) (r : Bits) (c : ℕ)
    (he : ∀ a, (parts a).flatMap integer = put a)
    (h : ∀ a ys, size a ≤ r.length → get (put a ++ ys) =
      some (out a,ys,price r c (size a) + ledger r ys (parts a)))
    (v : Fin n → α) (tail : Bits) (hv : (∑ i, size (v i)) ≤ r.length) :
    many get n ((List.ofFn v).flatMap put ++ tail) =
      some (out ∘ v,tail,price r (n*c) (∑ i, size (v i)) +
        ledger r tail ((List.ofFn v).flatMap parts)) := by
  induction n with
  | zero =>
    have e : (Fin.elim0 : Fin 0 → β) = out ∘ v := Subsingleton.elim _ _
    simp [many,e,price,ledger]
  | succ n ih =>
    let w := Fin.tail v
    have s : (∑ i, size (v i)) = size (v 0) + ∑ i, size (w i) := Fin.sum_univ_succ _
    rw [s] at hv
    have e : Fin.cons (out (v 0)) (out ∘ w) = out ∘ v := Fin.cons_self_tail (out ∘ v)
    have u : price r c (size (v 0)) + price r (n*c) (∑ i, size (w i)) =
        price r ((n+1)*c) (∑ i, size (v i)) := by rw [s];unfold price;ring
    have ht := h (v 0) ((List.ofFn w).flatMap put ++ tail) (by omega)
    have hj := ih w (by omega)
    have hc : ((List.ofFn w).flatMap parts).flatMap integer = (List.ofFn w).flatMap put := by
      simp only [List.flatMap_assoc,he]
    rw [List.ofFn_succ,List.flatMap_cons,List.flatMap_cons,List.append_assoc,
      append_cost,← u,many]
    change ((get (put (v 0) ++ ((List.ofFn w).flatMap put ++ tail))).bind _) = _
    simp only [ht,hj,Option.bind_some,Option.bind_eq_bind,Option.pure_def,e]
    change some (_,_,_) = some (_,_,_ + (ledger r (((List.ofFn w).flatMap parts).flatMap integer ++ tail) _ + _))
    rw [hc, Nat.add_add_add_comm (price r c _)]
    rfl

theorem vector_exact (r : Bits) (z : Fin n → ℤ) (ys : Bits)
    (h : EncodingSize.integerVector z ≤ r.length) :
    vec r n (vector z ++ ys) = some (words r z,ys,
      price r n (EncodingSize.integerVector z) + ledger r ys (List.ofFn z)) := by
  have hc (a : ℤ) (tail : Bits) (ha : EncodingSize.integer a ≤ r.length) :
      read r (integer a ++ tail) = some (word r.length a,tail,
        price r 1 (EncodingSize.integer a) + ledger r tail [a]) := by
    simpa [ledger] using field r a tail ha
  have e : ∀ xs : List ℤ, xs.flatMap (fun a ↦ [a]) = xs := by
    intro xs;induction xs <;> simp_all
  simpa only [Nat.mul_one,e] using
    batch_exact _ _ _ _ (fun a ↦ [a]) r 1 (by simp) hc z ys h

theorem matrix_exact (r : Bits) (D : Matrix (Fin (n+1)) (Fin n) ℤ)
    (ys : Bits) (h : RestoreSize.matrixSize D ≤ r.length) :
    mat r (n+1) n (ResidualPath.rows D ++ ys) =
      some (fun i ↦ words r (D i),ys,price r ((n+1)*n) (RestoreSize.matrixSize D) +
        ledger r ys ((List.ofFn (fun i ↦ D i)).flatMap List.ofFn)) :=
  batch_exact _ _ _ _ List.ofFn r n (fun _ ↦ rfl) (vector_exact (n:=n) r) (fun i ↦ D i) ys h

end FlatnessBits.FieldReload
