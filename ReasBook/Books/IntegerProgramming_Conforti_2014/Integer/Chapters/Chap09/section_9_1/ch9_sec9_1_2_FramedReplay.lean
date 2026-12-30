/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_MarkerStart

/-! Use the machine output without a width or integer supplied to the
decoder. The subtotal counts the front end, frame reads, affine word
operations and the signed output. Dispatch between parsers is external. -/
namespace FlatnessBits.FramedReplay
open Binary LiftPath ReplayWords ReadSystem QueuePathWriter
open WideRows (words)
open QueueUnpack (payload)
open SharedMarkers (output)
variable {n k : ℕ}

theorem group {α β : Type} (get : Parser β) (put : α → Bits) (out : α → β) (c : ℕ)
    (h : ∀ x ys, get (put x ++ ys) = some (out x, ys, c)) (v : Fin n → α) (tail : Bits) :
    many get n ((List.ofFn v).flatMap put ++ tail) = some (out ∘ v, tail, n*c) := by
  induction n with
  | zero =>
    have e : (Fin.elim0 : Fin 0 → β) = out ∘ v := Subsingleton.elim _ _
    simp [many, e]
  | succ n ih =>
    let w := Fin.tail v
    have e : Fin.cons (out (v 0)) (out ∘ w) = out ∘ v := Fin.cons_self_tail (out ∘ v)
    have ht := h (v 0) ((List.ofFn w).flatMap put ++ tail)
    rw [List.ofFn_succ, List.flatMap_cons, List.append_assoc, many, Nat.succ_mul, Nat.add_comm (n*c)]
    change ((get (put (v 0) ++ ((List.ofFn w).flatMap put ++ tail))).bind _) = _
    simp only [ht, ih w, Option.bind_some, Option.bind_eq_bind, Option.pure_def, e]

def price (r : Bits) := 3*r.length+2

theorem vec (r : Bits) (z : Fin n → ℤ) (ys : Bits) :
    many payload n (output r.length (List.ofFn z) ++ ys) =
      some (words r z, ys, n*price r) := by
  have hc (a : ℤ) (tail : Bits) :
      payload ((frame ∘ word r.length) a ++ tail) = some (word r.length a, tail, price r) := by
    simpa [price] using QueueUnpack.raw (word r.length a) tail
  exact group _ _ _ _ hc z ys

theorem mat (r : Bits) (D : Matrix (Fin (n + 1)) (Fin n) ℤ) (ys : Bits) :
    many (many payload n) (n+1)
      (output r.length ((List.ofFn (fun i ↦ D i)).flatMap List.ofFn) ++ ys) =
        some (fun i ↦ words r (D i), ys, (n+1)*(n*price r)) := by
  simp only [output, List.flatMap_assoc]
  exact group _ _ _ _ (vec (n:=n) r) (fun i ↦ D i) ys

def parse (k : ℕ) : (n : ℕ) → Parser (Fin n → Bits)
  | 0 => if k = 0 then many payload 0 else fun _ ↦ none
  | n+1 => fun xs ↦
    if k = n+1 then many payload (n+1) xs
    else do
      let (d, ys, t) ← many (many payload n) (n+1) xs
      let (o, zs, u) ← many payload (n+1) ys
      let (p, bs, v) ← parse k n zs
      let (out, w) ← affine d o p
      let z ← index (n+1) out
      return (z, bs, t+u+v+w)

def cost (r : Bits) : {n : ℕ} → LiftPath.Path k n → ℕ
  | _, .stop => k*price r
  | j+1, .step _ _ p =>
    (j+1)*(j*price r)+(j+1)*price r+cost r p+affineCost (j+1) j r.length

theorem execution (p : LiftPath.Path k n) (z : Fin k → ℤ) (r tail : Bits) :
    parse k n (output r.length (MarkerStart.entries p z) ++ tail) =
      some (words r (p.apply z), tail, cost r p) := by
  induction p with
  | stop =>
    have he : parse k k = many payload k := by cases k <;> simp [parse]
    rw [he, cost]
    exact vec _ _ _
  | @step j D o p ih =>
    have hk : k ≠ j+1 := Nat.ne_of_lt (Nat.lt_succ_of_le p.dimension)
    have ha : affine (fun i ↦ words r (D i)) (words r o) (words r (p.apply z)) =
        some (List.ofFn (words r (Path.apply (.step D o p) z)), affineCost (j+1) j r.length) :=
      affine_word _ _ _ _
    have ht : output r.length (MarkerStart.entries (.step D o p) z) ++ tail =
        output r.length ((List.ofFn (fun i ↦ D i)).flatMap List.ofFn) ++
        (output r.length (List.ofFn o) ++ (output r.length (MarkerStart.entries p z) ++ tail)) := by
      simp only [output, MarkerStart.entries, fields, List.flatMap_append, List.append_assoc]
    simp only [ht, parse, if_neg hk, mat r D, Option.bind_eq_bind, Option.bind_some,
      vec r o, ih, ha, tabulate, cost, Option.pure_def]

theorem price_le (r : Bits) (n s : ℕ) :
    n*price r ≤ 2*WideRows.price r n s := by
  unfold price WideRows.price
  nlinarith

theorem cost_le (r : Bits) (p : LiftPath.Path k n) (z : Fin k → ℤ) :
    cost r p ≤ 2*ReplayWords.cost r z p := by
  induction p with
  | stop => exact price_le _ _ _
  | @step j D o p ih =>
    have hd := price_le r ((j+1)*j) (RestoreSize.matrixSize D)
    have ho := price_le r (j+1) (EncodingSize.integerVector o)
    rw [Nat.mul_assoc] at hd
    rw [cost, ReplayWords.cost]
    omega

open ReplayPack (Valid)
open ReplaySpace (buffer)

def data (k n : ℕ) (xs : Bits) (h : Valid k n xs) : Option ((Fin n → Bits) × ℕ) := do
  let (ys, t) := MarkerStart.emit k n xs h
  let (z, tail, u) ← parse k n ys
  let v ← TagReader.finish tail
  return (z, t+u+v)

theorem computation (p : LiftPath.Path k n) (z : Fin k → ℤ) (h : Valid k n (input p z)) :
    let r := buffer n (input p z)
    data k n (input p z) h = some (words r (p.apply z),
      MarkerStart.elapsed n.factorial (MarkerStart.entries p z)+cost r p+2) := by
  have he := execution p z (buffer n (input p z)) []
  rw [List.append_nil, ReplaySpace.width] at he
  rw [data, MarkerStart.emitted]
  simp only [he, Option.bind_eq_bind, Option.bind_some]
  rfl

theorem produced {xs : Bits} (h : Valid k n xs) : (data k n xs h).isSome := by
  obtain ⟨p, z, rfl⟩ := h
  rw [computation];rfl

def fetch (k n : ℕ) (xs : Bits) (h : Valid k n xs) :=
  (data k n xs h).get (produced h)

theorem fetched (p : LiftPath.Path k n) (z : Fin k → ℤ) (h : Valid k n (input p z)) :
    let r := buffer n (input p z)
    fetch k n (input p z) h = (words r (p.apply z),
      MarkerStart.elapsed n.factorial (MarkerStart.entries p z)+cost r p+2) :=
  Option.get_of_eq_some _ (computation p z h)

theorem same {xs : Bits} (h : Valid k n xs) :
    (fetch k n xs h).1 = (ReplaySpace.fetch k n xs h).1 := by
  obtain ⟨p, z, rfl⟩ := h
  rw [fetched, ReplaySpace.fetched]

theorem legal {xs : Bits} (h : Valid k n xs) : ReplayPack.Good (fetch k n xs h).1 := by
  rw [same h]
  exact ReplaySpace.legal h

def replay (k n : ℕ) (xs : Bits) (h : Valid k n xs) : Bits × ℕ :=
  let a := fetch k n xs h
  let b := ReplayPack.write n a.1 (legal h)
  (b.1, a.2+b.2)

theorem comparison {xs : Bits} (h : Valid k n xs) :
    let a := replay k n xs h
    let b := ReplaySpace.replay k n xs h
    let t := (MarkerStart.emit k n xs h).2
    a.1 = b.1 ∧ t < a.2 ∧ a.2 ≤ t+2*b.2 := by
  have eq : ∀ u v : Fin n → Bits, u = v → ∀ (hu : ReplayPack.Good u) (hv : ReplayPack.Good v),
      ReplayPack.write n u hu = ReplayPack.write n v hv := by
    rintro _ _ rfl _ _
    rfl
  simp only [replay, ReplaySpace.replay, eq _ _ (same h) (legal h) (ReplaySpace.legal h)]
  refine ⟨True.intro, ?_⟩
  obtain ⟨p, z, rfl⟩ := h
  have hc := cost_le (buffer n (input p z)) p z
  simp only [MarkerStart.emitted, fetched, ReplaySpace.fetched]
  omega

open Polynomial

noncomputable def budget (n : ℕ) := MarkerStart.budget n.factorial+2*ReplaySpace.budget n

theorem certified (p : LiftPath.Path k n) (z : Fin k → ℤ) (h : Valid k n (input p z)) :
    ∃ t, replay k n (input p z) h = (vector (p.apply z), t) ∧
      (vector (p.apply z)).length < t ∧ t ≤ (budget n).eval (input p z).length := by
  obtain ⟨t, ht, _, hb⟩ := ReplaySpace.certified p z h
  obtain ⟨he, hl, hu⟩ := comparison h
  have hw := ReplaySpace.fits p z
  rw [ReplaySpace.width] at hw
  have hc := (MarkerStart.path_run p z).2
  have hs : n.factorial*(input p z).length ≤ MarkerStart.elapsed n.factorial
      (MarkerStart.entries p z) := by
    rw [MarkerStart.elapsed, MarkerStart.encoded, MarkerStart.setup, MarkerStart.restoreCost]
    simp only [Nat.mul_zero, Nat.zero_add, Nat.add_mul]
    omega
  simp only [ht, MarkerStart.emitted] at he hl hu
  rw [budget, eval_add, eval_mul, eval_ofNat]
  exact ⟨_, Prod.ext he rfl, (hw.trans hs).trans_lt hl, hu.trans (Nat.add_le_add hc
    (Nat.mul_le_mul_left _ hb))⟩

theorem relative {xs : Bits} (h : Valid k n xs) :
    let a := replay k n xs h
    let b := ReplaySpace.replay k n xs h
    a.1 = b.1 ∧ a.2 ≤ (MarkerStart.budget n.factorial).eval b.2 + 2*b.2 := by
  obtain ⟨he, _, hu⟩ := comparison h
  refine ⟨he, hu.trans (Nat.add_le_add ?_ le_rfl)⟩
  obtain ⟨p, z, rfl⟩ := h
  have ht := ReplaySpace.paid (k:=k) (n:=n) (xs:=input p z) ⟨p, z, rfl⟩
  rw [ReplaySpace.ticks, Nat.add_mul] at ht
  rw [MarkerStart.emitted]
  exact (MarkerStart.path_run p z).2.trans (evalMono _ (by omega))

end FlatnessBits.FramedReplay
