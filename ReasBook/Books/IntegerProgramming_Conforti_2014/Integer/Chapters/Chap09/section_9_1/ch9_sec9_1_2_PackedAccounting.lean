/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PackedEntry
/-! Exact reader totals on arbitrary records, including empty systems and
zero-dimensional substitutions. No fuel proportional to the queue tail
is used by the executable reader. -/
namespace FlatnessBits.PackedAccounting
open ReadSystem LiftPath ResidualStorage Retained
variable {k n : ℕ}

def Sized {α : Type} (get : Parser α) (put : α → Bits) (d : ℕ) :=
  ∀ a tail, ∃ t, get (put a ++ tail) = some (a,tail,t) ∧ 2*t = 3*(put a).length+2*d

theorem field : Sized ReadDigits.int integer 1 := by
  intro z tail
  refine ⟨_,ReadDigits.int_spec z tail,?_⟩
  rw [integer,List.length_cons,natural_length]
  omega

theorem block {α : Type} {get : Parser α} {put : α → Bits} {d : ℕ}
    (h : Sized get put d) (n : ℕ) :
    Sized (many get n) (fun v ↦ (List.ofFn v).flatMap put) (n*d) := by
  intro v tail
  induction n generalizing tail with
  | zero =>
    have e : (Fin.elim0 : Fin 0 → α) = v := Subsingleton.elim _ _
    exact ⟨0,by simp [many,e],by simp⟩
  | succ n ih =>
    let w := fun i : Fin n ↦ v i.succ
    obtain ⟨t,ht,ct⟩ := h (v 0) ((List.ofFn w).flatMap put ++ tail)
    obtain ⟨u,hu,cu⟩ := ih w tail
    dsimp only at hu cu
    have e : Fin.cons (v 0) w = v := Fin.cons_self_tail v
    refine ⟨t+u,?_,?_⟩
    · dsimp only
      rw [List.ofFn_succ,List.flatMap_cons,List.append_assoc,many]
      change ((get (put (v 0) ++ ((List.ofFn w).flatMap put ++ tail))).bind _) = _
      rw [ht]
      simp only [Option.bind_eq_bind,Option.bind_some,hu,e]
      rfl
    · dsimp only
      rw [List.ofFn_succ,List.flatMap_cons,List.length_append,Nat.succ_mul n d]
      unfold w at cu
      omega

theorem path (p : LiftPath.Path k n) (tail : Bits) :
    DirectPath.parse k n (ResidualPath.encode p ++ tail) =
      some (p,tail,3*p.size+PathSlice.count k n) := by
  rw [DirectPath.parse_eq]
  induction p generalizing tail with
  | stop => cases k <;> simp [ResidualPath.parse,ResidualPath.encode,Path.size,PathSlice.count]
  | @step j D o r ih =>
    have h : k ≠ j+1 := Nat.ne_of_lt (Nat.lt_succ_of_le r.dimension)
    obtain ⟨t,ht,ct⟩ := block (block field j) (j+1) (fun i ↦ D i)
      (vector o ++ (ResidualPath.encode r ++ tail))
    obtain ⟨u,hu,cu⟩ := block field (j+1) o (ResidualPath.encode r ++ tail)
    change 2*t = 3*(ResidualPath.rows D).length+2*((j+1)*(j*1)) at ct
    change 2*u = 3*(vector o).length+2*((j+1)*1) at cu
    rw [ResidualPath.rows_length,Nat.mul_one] at ct
    rw [RestoreSize.vector_bits,Nat.mul_one] at cu
    have e : t+u+(3*r.size+PathSlice.count k j) =
        3*(Path.step D o r).size+PathSlice.count k (j+1) := by
      rw [Path.size,PathSlice.count,if_neg h]
      omega
    change many (many ReadDigits.int j) (j+1)
      (ResidualPath.rows D ++ (vector o ++ (ResidualPath.encode r ++ tail))) = _ at ht
    change many ReadDigits.int (j+1) (vector o ++ (ResidualPath.encode r ++ tail)) = _ at hu
    simp only [ResidualPath.encode,List.append_assoc,ResidualPath.parse,
      dif_neg h,Option.bind_eq_bind,ht,hu,Option.bind_some,ih,e]
    rfl

def cost (r : Residual k) :=
  MarkerHeader.cost r.s + (3*r.path.size+PathSlice.count r.s.n k) +
    (3*r.ellipsoid.elim 0 List.length+4)

theorem record_exact (r : Residual k) (tail : Bits)
    (h : MarkerPrefix.Starts k (record r ++ tail)) :
    Retained.read k (record r ++ tail) h = some (r,left r tail,tail,cost r) := by
  simp only [record,List.append_assoc] at h ⊢
  rw [Retained.read,DirectHeader.decode_eq,MarkerPrefix.decoded r.s _ r.path.dimension h]
  simp only [Option.bind_eq_bind,Option.bind_some,path,DirectPath.frame_eq,
    ResidualFrame.exact,Option.pure_def,cost,left]

theorem cost_bound (r : Residual k) : cost r ≤ 15*(record r).length := by
  obtain ⟨t,ht,hb⟩ := DirectPath.reads r []
  have e := record_exact r [] (MarkerPrefix.starts r [])
  rw [Retained.reads,ht] at e
  cases e
  exact hb

end FlatnessBits.PackedAccounting

namespace FlatnessBits.PackedAccounting
open LiftPath BranchTape MarkerQueue PackedLoop Polynomial
variable {k : ℕ}

theorem charge (r : Residual k) (rs : Queue k) (hl : live (r::rs)) :
    MarkerQueue.parse (packet (r::rs) hl) = some (r,ResidualStorage.encode rs,cost r) := by
  obtain ⟨t,ht,_⟩ := MarkerQueue.head r rs hl
  have e := Retained.head hl ht
  have hn : (packet (r::rs) hl).val ≠ [] := ResidualStorage.nonempty r _
  rw [Retained.parse,dif_neg hn] at e
  have eq := (record_exact r (ResidualStorage.encode rs) (MarkerQueue.starts hn)).symm.trans e
  cases eq
  exact ht

def resume (y : BranchStep.Result k) (rs : Queue k) (v : ℕ)
    (h : ∀ ts, y = .next ts → live (ts ++ rs)) : Option (Bits × ℕ) :=
  match y with
  | .found z => some (TapeReplay.encode (some z),v)
  | .next ts => do
    let (bs,t) ← PackedLoop.loop (packet (ts++rs) (h ts rfl))
    return (bs,v+QueueOutput.debit ts rs+t)

/-- All tails use the same head decision and pay the same prefix subtotal.
Only the continuing case charges a write and a recursive call. -/
theorem front (k : ℕ) : ∃ p : Polynomial ℕ, ∀ (r : Residual k), MarkerResidual.Active r →
    ∃ y u, BranchStep.sound r y ∧ (4+cost r+u)+BranchStep.payload y ≤ p.eval r.costSize ∧
    ∀ (rs : Queue k) (hl : live (r::rs)), ∃ h,
      PackedLoop.loop (packet (r::rs) hl) = resume y rs (4+cost r+u) h := by
  obtain ⟨q,hq⟩ := PackedVisit.certified k
  refine ⟨4+C (15*ResidualStorage.factor k)*(X+1)+q,?_⟩
  intro r hr
  obtain ⟨y,u,hu,hs,hg,hb⟩ := hq r (Retained.saved r []) hr
  refine ⟨y,u,hs,?_,?_⟩
  · have h := (cost_bound r).trans (Nat.mul_le_mul_left 15 (ResidualStorage.record_length r))
    rw [← Nat.mul_assoc] at h
    rw [eval_add,eval_add,eval_mul,eval_C,eval_ofNat,eval_add,eval_X,eval_one]
    omega
  · intro rs hl
    have hn : (packet (r::rs) hl).val ≠ [] := ResidualStorage.nonempty r _
    have hv := (PackedVisit.same r (Retained.saved r (ResidualStorage.encode rs))
      (Retained.saved r []) hr).trans hu
    refine ⟨fun ts e ↦ (hg rs ts hl e).1,?_⟩
    rw [PackedLoop.work _ hn,PackedLoop.step_eq hl hn (charge r rs hl) hv hg]
    cases y <;> simp only [resume,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Nat.add_assoc]

end FlatnessBits.PackedAccounting
