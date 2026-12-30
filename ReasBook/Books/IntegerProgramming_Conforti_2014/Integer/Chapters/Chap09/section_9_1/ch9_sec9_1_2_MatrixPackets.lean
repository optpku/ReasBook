/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_MatrixProbe
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FiniteShear
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_Staged

/-! A single coefficient and a row-major change matrix. Only positions are
fixed in the code. Each probe restores the input before the next probe. -/
namespace FlatnessBits.MatrixPackets
open MatrixProbe Stream Binary RestoreSize Polynomial
variable {n : ℕ} (U : Conforti96.Change n) (a : ℤ)

def ids (d : ℕ) := List.ofFn (id : Fin d → Fin d)
def cells (d : ℕ) := (ids d).flatMap fun i ↦ (ids d).map fun j ↦ (i,j)
def input := integer a ++ MatrixWrite.enc U
def pos (i j : Fin n) := 1+i.val*n+j.val

theorem count (d : ℕ) : (cells d).length = d*d := by
  have h (l : List (Fin d)) :
      (l.flatMap fun i ↦ (ids d).map fun j ↦ (i,j)).length = l.length*d := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_map,List.length_cons,Nat.succ_mul]
      simp [ids,add_comm]
  rw [cells,h,ids,List.length_ofFn]

theorem flatten :
    MatrixWrite.enc U = (cells n).flatMap (fun c ↦ integer (U c.1 c.2)) := by
  have h {α : Type} (f : Fin n → α) : List.ofFn f = (ids n).map f := by
    rw [ids,List.map_ofFn]; rfl
  rw [cells,List.flatMap_assoc,MatrixWrite.enc,h,List.flatMap_map]
  apply congrArg (fun f : Fin n → Bits ↦ (ids n).flatMap f)
  funext i
  change vector (U i) = ((ids n).map fun j ↦ (i,j)).flatMap _
  rw [vector,h,List.flatMap_map,List.flatMap_map]

theorem at_index {α : Type} (f : Fin n → α) (j : Fin n) :
    ∃ l r, l.length=j.val ∧ List.ofFn f = l ++ f j :: r := by
  refine ⟨(List.ofFn f).take j.val,(List.ofFn f).drop (j.val+1),?_,?_⟩
  · simp
  · have h : j.val < (List.ofFn f).length := by simp
    have e := (List.take_append_drop j.val (List.ofFn f)).symm
    rw [List.drop_eq_getElem_cons h] at e
    simpa using e

theorem read (i j : Fin n) :
    Bounded (field (pos i j)) (input U a) (tags (integer (U i j))) (6*(input U a).length+1) := by
  have hlen (rows : List (Fin n → ℤ)) :
      (rows.flatMap List.ofFn).length = rows.length*n := by
    induction rows with
    | nil => simp
    | cons r rs ih => simp [ih,add_mul,add_comm]
  obtain ⟨rs,rt,hr,he⟩ := at_index (fun s ↦ U s) i
  obtain ⟨cs,ct,hc,hv⟩ := at_index (U i) j
  apply found
  refine ⟨a :: (rs.flatMap List.ofFn ++ cs), ct.flatMap integer ++ rt.flatMap vector,?_,?_⟩
  · rw [List.length_cons,List.length_append,hlen,hr,hc,pos]; omega
  · rw [input,MatrixWrite.enc,he,List.flatMap_append,List.flatMap_cons,vector,hv]
    simp only [List.flatMap_cons,List.flatMap_append,List.flatMap_assoc,List.append_assoc]
    rfl

def datum (j k : Fin n) (c : Fin n × Fin n) :=
  if c.2=j then true :: OperandPad.input (U c.1 c.2) (U c.1 k) a else false :: integer (U c.1 c.2)

def cell (j k : Fin n) (c : Fin n × Fin n) : Block :=
  if c.2=j then
    emitBit true ⊙ₛ emitBit true ⊙ₛ field (pos c.1 c.2) ⊙ₛ field (pos c.1 k) ⊙ₛ
      field 0 ⊙ₛ emitBit false
  else emitBit true ⊙ₛ emitBit false ⊙ₛ field (pos c.1 c.2) ⊙ₛ emitBit false

theorem framed (b : Bool) (xs : Bits) : frame (b::xs) = [true,b] ++ (tags xs ++ [false]) := by
  rw [FramePair.frame_eq]
  rfl

theorem cell_spec (j k : Fin n) (c : Fin n × Fin n) :
    Bounded (cell j k c) (input U a) (frame (datum U a j k c)) (18*(input U a).length+6) := by
  have hx := read U a c.1 c.2
  have hy := read U a c.1 k
  have ha : Bounded (field 0) (input U a) (tags (integer a)) (6*(input U a).length+1) :=
    found ⟨[],MatrixWrite.enc U,rfl,rfl⟩
  by_cases h : c.2=j
  · simp only [cell,datum,if_pos h,OperandPad.input,framed,tags_append,List.append_assoc]
    exact ((stamp true _).seq ((stamp true _).seq (hx.seq (hy.seq (ha.seq (stamp false _)))))).mono
      (by omega)
  · simp only [cell,datum,if_neg h,framed]
    exact ((stamp true _).seq ((stamp false _).seq (hx.seq (stamp false _)))).mono (by omega)

def block (j k : Fin n) := blocks (cell j k) (cells n)
def packet (j k : Fin n) := (cells n).flatMap (frame ∘ datum U a j k)

theorem size : (input U a).length = 2*(matrixSize U + EncodingSize.integer a) := by
  rw [input,List.length_append,MatrixWrite.length,integer,List.length_cons,natural_length,
    EncodingSize.integer_eq]
  omega

theorem square : n*n ≤ matrixSize U := by
  rw [matrixSize]
  calc
    _ = ∑ _i : Fin n, n := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ by
      rw [EncodingSize.integerVector_eq_sum]
      calc
        _ = ∑ _j : Fin n, (1 : ℕ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun j _ ↦ by rw [EncodingSize.integer_eq]; omega

def gather (j k : Fin n) : BitRoutine where
  code := program (block j k)
  fuel := fun l ↦ 1+l*(18*l+6)
  polynomial := ⟨1+X*(18*X+6),fun l ↦ by simp⟩

theorem gathered (j k : Fin n) : (gather j k).Emits (input U a) (packet U a j k) := by
  have h := grouped (cell j k) (frame ∘ datum U a j k) (cells n) (cell_spec U a j k)
  rw [count] at h
  obtain ⟨t,ht,_⟩ := h.finish
  have hn : n*n ≤ (input U a).length := by rw [size]; have := square U; omega
  exact ⟨t,run_mono ht (Nat.add_le_add_left (Nat.mul_le_mul_right _ hn) 1)⟩

theorem code_size (j k : Fin n) :
    (gather j k).code.length ≤ n*n*(27*(n*n)+75)+1 := by
  have hp (i l : Fin n) : pos i l ≤ n*n := by
    have h := Nat.mul_le_mul_right n (show i.val+1 ≤ n from i.isLt)
    rw [Nat.succ_mul] at h
    unfold pos
    omega
  have he (b : Bool) (p : ℕ) : (emitBit b p).length = 1 := rfl
  have h (c : Fin n × Fin n) (p : ℕ) :
      (cell j k c p).length ≤ 27*(n*n)+75 := by
    have h₁ := hp c.1 c.2
    have h₂ := hp c.1 k
    unfold cell
    split <;> simp only [seqB,List.length_append,he,field_size] <;> omega
  have hb := block_size (cells n) h 0
  rw [count] at hb
  rw [gather,program,List.length_append]
  exact Nat.add_le_add_right hb 1

end FlatnessBits.MatrixPackets
