/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LowBuffer

/-! Consume the arrays in row-major order. The layout, concatenated
entries and flattened paths occur only on the specification side.
Extracting widths and individual bits of typed numbers is not billed
by this writer. -/
namespace FlatnessBits.LowTable
open LowBuffer Binary LiftPath
open LowField (token)
variable {m n k : ℕ}

def sign (b : Bool) := put [true, true, b]
def mag (a p : ℕ) := enclose (word (a.size+p) a) ∘ put [true, false]
def rat (x : ℚ) := mag x.den (x.num.natAbs.size+1) ∘
  (mag x.num.natAbs (x.den.size+1) ∘ sign (decide (x.num < 0)))
def int (z : ℤ) := mag z.natAbs 0 ∘ sign (decide (z < 0))

theorem sign_ok (b : Bool) : Writes (sign b) (token (.sign b)) := literal _ (by simp)
theorem mag_ok (a p : ℕ) : Writes (mag a p) (token (.mag a p)) :=
  LowBuffer.seq (literal [true, false] (by decide)) (block _)

theorem int_ok (z : ℤ) : Writes (int z) ((ChildPacket.signed z).flatMap token) := by
  simp only [ChildPacket.signed, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact LowBuffer.seq (sign_ok _) (mag_ok _ _)

theorem rat_ok (x : ℚ) : Writes (rat x) ((SystemStream.fields x).flatMap token) := by
  simp only [SystemStream.fields, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [← List.append_assoc]
  exact LowBuffer.seq (LowBuffer.seq (sign_ok _) (mag_ok _ _)) (mag_ok _ _)

def table {α : Type} (f : α → Writer) (A : Matrix (Fin m) (Fin n) α) (b : Fin m → α) :=
  each f b ∘ each (each f) (fun i ↦ A i)

theorem table_ok {α : Type} {f : α → Writer} {g : α → Bits} (h : ∀ x, Writes (f x) (g x))
    (A : Matrix (Fin m) (Fin n) α) (b : Fin m → α) :
    Writes (table f A b)
      (((List.ofFn (fun i ↦ A i)).flatMap List.ofFn ++ List.ofFn b).flatMap g) := by
  rw [List.flatMap_append, List.flatMap_assoc]
  exact LowBuffer.seq (traverse (fun v ↦ traverse h v) _) (traverse h _)

def header (s : SystemReader.Input) :=
  table rat s.A s.b ∘ (mag s.n 0 ∘ mag s.m 0)

theorem header_ok (s : SystemReader.Input) :
    Writes (header s) ((SystemStream.layout s).flatMap token) := by
  rw [SystemStream.layout, List.flatMap_cons, List.flatMap_cons, List.flatMap_assoc,
    ← List.append_assoc]
  exact LowBuffer.seq (LowBuffer.seq (mag_ok _ _) (mag_ok _ _)) (table_ok rat_ok s.A s.b)

def path : {j : ℕ} → LiftPath.Path k j → Writer
  | _, .stop => id
  | _, .step D o rest => path rest ∘ table int D o

theorem path_ok (p : LiftPath.Path k n) :
    Writes (path p) (((QueuePathWriter.fields p).flatMap ChildPacket.signed).flatMap token) := by
  rw [List.flatMap_assoc]
  induction p with
  | stop => exact LowBuffer.identity
  | step D o rest ih =>
    rw [path, QueuePathWriter.fields, List.flatMap_append]
    exact LowBuffer.seq (table_ok int_ok D o) ih

def record (r : Residual k) :=
  enclose (r.ellipsoid.getD []) ∘ (put [false, true, r.ellipsoid.isSome] ∘
    (path r.path ∘ (put [false, false] ∘ header r.s)))

theorem record_ok (r : Residual k) :
    Writes (record r) (LowField.source (ChildPacket.row r)) := by
  have hw := LowBuffer.seq (LowBuffer.seq (LowBuffer.seq (LowBuffer.seq (header_ok r.s)
    (literal [false, false] (by decide))) (path_ok r.path))
    (literal [false, true, r.ellipsoid.isSome] (by simp))) (block (r.ellipsoid.getD []))
  simpa only [record, ChildPacket.row, LowField.source, ResidualFrame.pack, List.append_assoc,
    List.cons_append, List.nil_append] using hw

def rows : BranchTape.Queue k → Writer
  | [] => id
  | r::rs => rows rs ∘ record r

theorem rows_ok (rs : BranchTape.Queue k) : Writes (rows rs) (LowPacket.raw rs) := by
  induction rs with
  | nil => exact LowBuffer.identity
  | cons r rs ih => exact LowBuffer.seq (record_ok r) ih

end FlatnessBits.LowTable
