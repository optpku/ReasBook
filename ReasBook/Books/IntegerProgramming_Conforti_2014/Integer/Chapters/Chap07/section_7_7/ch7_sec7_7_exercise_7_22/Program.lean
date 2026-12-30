/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_7.ch7_sec7_7_exercise_7_22.Transport

/-! Two phases of the reduction. Build returns a rational graph plus
private state. Resume consumes only the state and the graph solver's
reply. It does not recompute a single relaxation. -/
namespace Mix722.Machine
open EncodingSize
variable {n : ℕ}

structure Prepared (n : ℕ) where
  image : Image n
  paths : Table n
  bits : ℕ

/-- Input pass: the dimension, rational bits and counter for each bit,
then padding and indexing both vectors on the input tape. -/
def readWork (L : ℕ) := indexBits L + L*(indexBits L + 1) + 2*scan L

/-- Serialize all slots (also the empty ones) plus node count, source,
and target. Labels are positions, so need not be sent separately. -/
def writeWork (n L : ℕ) := 3*indexBits L + (n+n*n)*arcBits L

variable (B : Vector ℚ n) (Y : Vector ℚ (n+1)) (wrap : Bool)

def build : Prepared n × ℕ :=
  let L := size B.get Y.get
  let T := layers B.get Y.get L n
  let g := emit B.get Y.get wrap L T.1
  (⟨g.1,T.1,L⟩,readWork L + T.2 + g.2 + writeWork n L)

def buildWork (L : ℕ) := readWork L + allLayers L + emitWork L + writeWork L L

theorem build_spec :
    let L := size B.get Y.get
    let p := build B Y wrap
    Exact B.get Y.get wrap p.1.image ∧ p.1.bits = L ∧
    (∀ i j, atPair p.1.paths i j = routes B.get Y.get n i j) ∧
    (∀ i j, (atPair p.1.paths i j).length ≤ n+1) ∧ p.2 ≤ buildWork L := by
  obtain ⟨he,ht,hw⟩ := layers_spec B.get Y.get
  refine ⟨emit_exact _ _ _ _ _ he,rfl,he,ht,?_⟩
  have hn := n_le B.get Y.get
  unfold build buildWork
  dsimp only
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hw _)
    (emit_work _ _ _ _ ht)) ?_
  unfold writeWork
  gcongr

theorem emitted_width (l : Label n) (e : Edge n)
    (h : (build B Y wrap).1.image.lookup l = some e) :
    let L := size B.get Y.get
    1 + e.1.val.size + e.2.1.val.size + rational e.2.2 ≤ arcBits L := by
  obtain ⟨a,_,rfl⟩ := (build_spec B Y wrap).1.2.2.2.2 l e h
  have hn := n_le B.get Y.get
  have hs := vertex_width hn (source B.get a)
  have ht := vertex_width hn (target B.get wrap a)
  have hw := weight_width B.get Y.get wrap a
  dsimp only [packet,arcBits]
  omega

/-- One tag and two index fields per returned label, even for starts.
The solver sends either no witness or two labels, in either cycle order. -/
def replyBits (L : ℕ) := 1+2*(1+2*indexBits L)

def reportPair (p : Prepared n) (i j : Fin n) : Option (List (Fin n)) × ℕ :=
  let s := i :: atPair p.paths i j
  (some s,replyBits p.bits + scan p.bits + 1 + (s.length+1)*indexBits p.bits)

def resume (p : Prepared n) : Option (List (Label n)) → Option (List (Fin n)) × ℕ
  | none => (none,2)
  | some [.inl _,.inr (i,j)] => reportPair p i j
  | some [.inr (i,j),.inl _] => reportPair p i j
  | some _ => (none,replyBits p.bits + 1)

def resumeWork (L : ℕ) := replyBits L + scan L + 1 + pathBits L + 2

theorem restore {w : List (Label n)} (h : (build B Y wrap).1.image.Witness wrap w) :
    w.length = 2 ∧ ∃ s, (resume (build B Y wrap).1 (some w)).1 = some s ∧
      Violation B.get Y.get wrap s ∧ s.length ≤ n ∧
      (resume (build B Y wrap).1 (some w)).2 ≤ resumeWork (size B.get Y.get) := by
  obtain ⟨hg,hL,ht,_⟩ := build_spec B Y wrap
  obtain ⟨a,rfl,ha⟩ := (witness_iff hg w).mp h
  refine ⟨by rw [List.length_map,negative_length _ _ _ ha],?_⟩
  obtain ⟨p,hp,he⟩ := negative_shape _ _ _ ha
  have hc := routes_valid B.get Y.get n p.property.2
  have hs : (decode B.get Y.get p).length ≤ n := by
    have := (chain_bounds _ hc).2.1
    simp only [decode,List.length_cons]
    omega
  have hr : resume (build B Y wrap).1 (some (a.map (tag B.get))) =
      reportPair (build B Y wrap).1 p.val.1 p.val.2 := by
    rcases he with rfl|rfl <;> rfl
  rw [hr]
  refine ⟨decode B.get Y.get p,?_,decode_negative _ _ _ _ hp,hs,?_⟩
  · simp only [reportPair,ht,decode]
  · simp only [reportPair,ht,hL,resumeWork]
    have hw := path_width (n_le B.get Y.get) (decode B.get Y.get p) (hs.trans (by omega))
    unfold decode at hw
    omega

def Correct (b : Fin n → ℚ) (y : Fin (n+1) → ℚ) (wrap : Bool) : Option (List (Fin n)) → Prop
  | none => ¬ ∃ s, Violation b y wrap s
  | some s => Violation b y wrap s ∧ s.length ≤ n

theorem resume_spec (reply : Option (List (Label n)))
    (h : (build B Y wrap).1.image.Answer wrap reply) :
    let out := resume (build B Y wrap).1 reply
    Correct B.get Y.get wrap out.1 ∧ out.2 ≤ resumeWork (size B.get Y.get) := by
  cases reply with
  | none =>
    refine ⟨fun he => h ((reduction (build_spec B Y wrap).1).mp he),?_⟩
    exact Nat.le_add_left 2 _
  | some w =>
    obtain ⟨_,s,he,hs,hl,hw⟩ := restore B Y wrap h
    dsimp only
    rw [he]
    exact ⟨⟨hs,hl⟩,hw⟩

end Mix722.Machine
