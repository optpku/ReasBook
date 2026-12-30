/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FractionTape

/-! One simultaneous column-product update. The first tape contains
all accumulators, followed by all original products. The second
uses exactly three signed integers per output position. -/
namespace FlatnessBits.ColumnTape
open Binary FractionTape MatrixProbe Stream Polynomial MatrixPackets FractionExpr BasisTerms
open BasisProducts (raw)
open RawAdd (Has Job request response paired single pair_spec single_spec)
open FractionStages (mid)

variable {n : ℕ}

def pack (a : Cell n → Expr) := (cells n).flatMap (raw ∘ a)
def source (x : Place n → Expr) (a : Cell n → Expr) :=
  pack a ++ (places n).flatMap (raw ∘ x)

def triple (x y : Expr) : List Job :=
  [.binary (num x) (den y),.binary (num y) (den x),.binary (den x) (den y)]
def double (x y : Expr) : List Job :=
  [.binary (num x * den y) (num y * den x),.copy (den x * den y)]

def firstBlock (k : ℕ) (c : Cell n) :=
  let i := (n*n + (pos c*n+k))*2
  let j := pos c*2
  paired i (j+1) ⊙ₛ paired j (i+1) ⊙ₛ paired (i+1) (j+1)

def lastBlock (c : Cell n) :=
  let i := pos c*3
  paired i (i+1) ⊙ₛ single (i+2)

def front (d k : ℕ) := blocks (firstBlock k) (cells d)
def back (d : ℕ) := blocks lastBlock (cells d)

variable (x : Place n → Expr) (a : Cell n → Expr) (k : Fin n)

def partials := (cells n).flatMap fun c ↦ mid (x (c,k)) (a c)
def update (c : Cell n) := Expr.add (x (c,k)) (a c)

theorem load_one (c : Cell n) :
    Bounded (firstBlock k.val c) (source x a)
      ((triple (x (c,k)) (a c)).flatMap (frame ∘ request)) (36*(source x a).length+27) := by
  have he : source x a = ((cells n).map a ++ (places n).map x).flatMap raw := by
    rw [List.flatMap_append,List.flatMap_map,List.flatMap_map]
    rfl
  obtain ⟨ha,hb⟩ := read (left (mapped (cell c) a) ((places n).map x))
  obtain ⟨hc,hd⟩ := read (right (mapped (place c k) x) ((cells n).map a))
  rw [List.length_map,MatrixPackets.count] at hc hd
  rw [he]
  simp only [triple,List.flatMap_cons,List.flatMap_nil,List.append_nil,Function.comp_apply,request]
  apply ((pair_spec hc hb).seq ((pair_spec ha hd).seq (pair_spec hd hb))).mono
  omega

def pieces (u v : Expr) := [num u * den v,num v * den u,den u * den v]

theorem load_two (c : Cell n) :
    Bounded (lastBlock c) (partials x a k)
      ((double (x (c,k)) (a c)).flatMap (frame ∘ request)) (36*(partials x a k).length+27) := by
  let f := fun c : Cell n ↦ pieces (x (c,k)) (a c)
  have he : partials x a k = ((cells n).flatMap f).flatMap integer := by
    simp only [List.flatMap_assoc,f,pieces,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rfl
  have hw : ∀ b, (f b).length = 3 := fun _ ↦ rfl
  have hr := cell c
  have ha := probe (locate (j := 0) (y := num (x (c,k))*den (a c)) hr hw
    ⟨[],(f c).drop 1,rfl,rfl⟩)
  have hb := probe (locate (j := 1) (y := num (a c)*den (x (c,k))) hr hw
    ⟨[num (x (c,k))*den (a c)],(f c).drop 2,rfl,rfl⟩)
  have hc := probe (locate (j := 2) (y := den (x (c,k))*den (a c)) hr hw
    ⟨(f c).take 2,[],rfl,rfl⟩)
  rw [he]
  simp only [double,List.flatMap_cons,List.flatMap_nil,List.append_nil,Function.comp_apply,request]
  apply ((pair_spec ha hb).seq (single_spec hc)).mono
  omega

theorem first :
    ((loader (front n k.val)).seq RawAdd.products).Emits (source x a) (partials x a k) := by
  have h := RawAdd.batch_spec BasisProducts.multiply (· * ·) BasisProducts.multiply_spec
    ((cells n).flatMap fun c ↦ triple (x (c,k)) (a c))
  rw [List.flatMap_assoc,List.flatMap_assoc] at h
  have hl : (cells n).length ≤ (source x a).length := by
    rw [source,List.length_append]
    exact (lower _ (raw ∘ a) (by intro c; simp [raw,integer])).trans (Nat.le_add_right _ _)
  have hg := loaded (cells n) hl (load_one x a k)
  apply BitRoutine.chain hg
  simpa only [triple,List.flatMap_cons,List.flatMap_nil,List.append_nil,Function.comp_apply,
    response,partials,mid,RawAdd.products] using h

theorem second :
    ((loader (back n)).seq RawAdd.finish).Emits (partials x a k) (pack (update x a k)) := by
  have h := RawAdd.batch_spec RawAdd.add (· + ·) RawAdd.add_spec
    ((cells n).flatMap fun c ↦ double (x (c,k)) (a c))
  rw [List.flatMap_assoc,List.flatMap_assoc] at h
  have hl : (cells n).length ≤ (partials x a k).length := by
    unfold partials
    apply lower
    intro c
    simp [mid,integer]
  have hg := loaded (cells n) hl (load_two x a k)
  apply BitRoutine.chain hg
  simpa only [double,List.flatMap_cons,List.flatMap_nil,List.append_nil,Function.comp_apply,
    response,pack,raw,Function.comp_def,update,num,den,RawAdd.finish] using h

end FlatnessBits.ColumnTape

namespace FlatnessBits.ColumnTape
open Polynomial Stream FractionTape BasisTerms FractionExpr
open FractionStages (both stage_eq)
open RawAdd (batch switch)

theorem uniform (b d : BitRoutine) :
    ∃ p : Polynomial ℕ, ∀ (l r : Block) (xs ys zs : Bits),
    ((loader l).seq (batch (switch b))).Emits xs ys →
    ((loader r).seq (batch (switch d))).Emits ys zs →
    ∃ t, both (loader l) b (loader r) d xs = some (zs,t) ∧ zs.length < t ∧
      t ≤ p.eval xs.length := by
  obtain ⟨p,hp⟩ := ((loader nilB).seq (batch (switch b))).polynomial
  obtain ⟨q,hq⟩ := ((loader nilB).seq (batch (switch d))).polynomial
  refine ⟨p+q.comp p,?_⟩
  intro l r xs ys zs h k
  obtain ⟨u,hu,h₁,h₂⟩ := IndexedCode.measured h
  obtain ⟨v,hv,h₃,h₄⟩ := IndexedCode.measured k
  refine ⟨u+v,?_,h₃.trans_le (Nat.le_add_left _ _),?_⟩
  · simp only [both,stage_eq,hu,hv,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  · rw [eval_add,eval_comp]
    have h₂' : u ≤ p.eval xs.length := by rw [hp]; exact h₂
    have h₄' : v ≤ q.eval ys.length := by rw [hq]; exact h₄
    exact Nat.add_le_add h₂' (h₄'.trans (evalMono q (h₁.le.trans h₂')))

def step (n k : ℕ) :=
  both (loader (front n k)) BasisProducts.multiply (loader (back n)) RawAdd.add

attribute [local irreducible] RawAdd.add BasisProducts.multiply

theorem measured : ∃ p : Polynomial ℕ, ∀ {n : ℕ} (x : Place n → Expr)
    (a : Cell n → Expr) (k : Fin n), ∃ t,
    step n k.val (source x a) = some (pack (update x a k),t) ∧
    (pack (update x a k)).length < t ∧ t ≤ p.eval (source x a).length := by
  obtain ⟨p,h⟩ := uniform BasisProducts.multiply RawAdd.add
  exact ⟨p,fun x a k ↦ h _ _ _ _ _ (first x a k) (second x a k)⟩

end FlatnessBits.ColumnTape
