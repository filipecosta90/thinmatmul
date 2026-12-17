import Adaptive
import LiveBank
import LiveKept

/-! Reserve one copy digit for every possible root position at
every clock step. The same inventory works for either output dot,
including positions skipped by all branches. -/
namespace ThinMatmul.LiveCap.Inventory
open Population (ell r)
open ThinMatmul.Dyadic (level Pair)
open PackedBranch (Job Shapes Dots Plan Layout Pooled returned inputs outputs events events_spec)
open PackedBranch.Parallel (Flow Relabel Frame Method)
open IntegralAlgebra (K)
open IntegralAlgebra.VectorBranch
open Adaptive (cfg)
section
variable {m n d s : ℕ} {hm : 0 < m} {jobs : List Job} {F G : Shapes s}
  {V W D : Dots} {q : Plan s jobs F G} {z : Adaptive} {j : Job}
open PackedBranch.Parallel (capacity cash Split Mark)
open ReaderSwap (Digit rounded width)
open PackedHistory (Rank)
variable {P : Type} {t b c v : ℕ}
open BlockVariance (Move tuples blockMoves pairMoves parts)
variable {e : Stamp} {es : List Stamp} {l : List ℕ} {a : RunClock.Config}

def glyph (e : Stamp) : Move := ⟨e.1.u-2,e.2.1⟩

def Deck (s : ℕ) : List Stamp → Type
  | [] => Unit
  | e :: es => (Fin s → (glyph e).Slot) × Deck s es

instance deckFinite (s : ℕ) (es : List Stamp) : Fintype (Deck s es) := by
  induction es with
  | nil => exact inferInstanceAs (Fintype Unit)
  | cons e es ih =>
    have : Fintype (Deck s es) := ih
    exact inferInstanceAs (Fintype ((Fin s → (glyph e).Slot) × Deck s es))

def gather (s : ℕ) (es : List Stamp) : List Move :=
  es.flatMap (fun e => List.replicate s (glyph e))

theorem slot_card (m : Move) : Fintype.card m.Slot = ReaderSwap.mass m.second m.n := by
  have E := number m.rows.entries m.rows_nd m.rows.covers m.rows_size
  exact (Fintype.card_congr E).trans (Fintype.card_fin _)

theorem deck_card (s : ℕ) (es : List Stamp) :
    Fintype.card (Deck s es) = (tuples (gather s es)).size := by
  induction es with
  | nil => exact Fintype.card_unit
  | cons e es ih =>
    let eq : Deck s (e::es) ≃ (Fin s → (glyph e).Slot) × Deck s es := Equiv.refl _
    rw [Fintype.card_congr eq,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
      slot_card,ih,BlockVariance.tuples_size,BlockVariance.tuples_size]
    simp only [gather,List.flatMap_cons,List.map_append,List.map_replicate,
      List.prod_append,List.prod_replicate]

theorem pair_axes (s : ℕ) (p : Pair) : gather s (steps p) = pairMoves s p := by
  simp only [gather,steps,List.flatMap_cons,List.flatMap_nil,glyph,pairMoves,
    two_mul,List.replicate_add,List.append_nil,List.append_assoc]

def stamps (n : ℕ) (l : List ℕ) := (ZeroTilt.pairs n l).flatMap steps

theorem axes (s n : ℕ) (l : List ℕ) :
    (gather s (stamps n l)).Perm (blockMoves s (level n) l) := by
  have perm : (ZeroTilt.pairs n l).Perm (l.flatMap (SingleRun.Trace.bandPairs n)) :=
    (List.reverse_perm _).flatMap (fun _ _ => List.reverse_perm _)
  rw [stamps,gather,List.flatMap_assoc]
  change ((ZeroTilt.pairs n l).flatMap (fun p => gather s (steps p))).Perm _
  simp only [pair_axes]
  have e := perm.flatMap_right (pairMoves s)
  rw [List.flatMap_assoc] at e
  exact e

abbrev baseWidths (n s : ℕ) : Fin s → ℕ := fun _ => n^92
abbrev Shared (n s k : ℕ) := Fin k → Fields (baseWidths n s)
abbrev Pending (s n k : ℕ) (es : List Stamp) := Deck s es × Shared n s k

theorem shared_count (n s k : ℕ) : Fintype.card (Shared n s k) = (n^92)^(s*k) := by
  simp [Shared,Fields,baseWidths,Fintype.card_pi,← pow_mul,Nat.mul_assoc]

def windows (n : ℕ) (l : List ℕ) := (parts (ell n) l).length

theorem inventory_size (s n : ℕ) (l : List ℕ) :
    Fintype.card (Shared n s (windows n l) × Pending s n (windows n l) (stamps n l))
      = footprint s n l := by
  rw [Fintype.card_prod,Fintype.card_prod,deck_card,tuple_perm (axes ..),
    shared_count,footprint,volume,shared]
  rw [show 2*s*(parts (ell n) l).length = s*windows n l+s*windows n l by unfold windows; ring,
    pow_add]
  ac_rfl

abbrev Extra (u : Site n d s jobs V) (i : Fin 3) :=
  Fin (V i/u.space) × Shared n s (windows n u.chunk)

/-- A mixed-radix address, with its size carried explicitly to avoid
enumerating the dependent product when evaluating the size. -/
structure Numeral (A : Type) where
  size : ℕ
  code : A ≃ Fin size

namespace Numeral
variable {A B : Type}

def fin (n : ℕ) : Numeral (Fin n) := ⟨n,Equiv.refl _⟩
def prod (a : Numeral A) (b : Numeral B) : Numeral (A × B) :=
  ⟨a.size*b.size,pair a.code b.code⟩

def pi (s : ℕ) (a : Numeral A) : Numeral (Fin s → A) :=
  ⟨_,tuple s (Z:=fun _ => A) (w:=fun _ => a.size) (fun _ => a.code)⟩

def fields {s : ℕ} (w : Fin s → ℕ) : Numeral (Fields w) :=
  ⟨_,tuple s (w:=w) (Z:=fun i => Fin (w i)) (fun _ => Equiv.refl _)⟩

def move (m : Move) : Numeral m.Slot :=
  ⟨_,number _ m.rows_nd m.rows.covers m.rows_size⟩

def digit (b : Bool) : (n : ℕ) → 0 < n → Numeral (Digit b n)
  | 0, h => (Nat.not_lt_zero _ h).elim
  | n+1, _ => move ⟨n,b⟩

def deck (s : ℕ) : (es : List Stamp) → Numeral (Deck s es)
  | [] => ⟨1,⟨fun _ => 0,fun _ => (),fun _ => rfl,fun _ => Subsingleton.elim _ _⟩⟩
  | e :: es => prod (pi s (move (glyph e))) (deck s es)

def banks (n s k : ℕ) : Numeral (Shared n s k) :=
  pi k (fields (baseWidths n s))

def pending (s n k : ℕ) (es : List Stamp) : Numeral (Pending s n k es) :=
  prod (deck s es) (banks n s k)

def spare (u : Site n d s jobs V) (i : Fin 3) : Numeral (Extra u i) :=
  prod (fin (V i/u.space)) (banks n s (windows n u.chunk))

theorem card [Fintype A] (a : Numeral A) : a.size = Fintype.card A :=
  (Fintype.card_congr a.code).trans (Fintype.card_fin _) |>.symm

def reindex (a : Numeral A) {c : ℕ} (h : a.size = c) : A ≃ Fin c :=
  a.code.trans (finCongr h)

end Numeral

def stocked (u : Site n d s jobs V) (i : Fin 3) :
    Extra u i × Pending s n (windows n u.chunk) (stamps n u.chunk) ≃ Fin (u.kept i) :=
  (Equiv.prodAssoc ..).trans (pair (Equiv.refl _)
    ((Numeral.prod (Numeral.banks n s (windows n u.chunk))
      (Numeral.pending s n (windows n u.chunk) (stamps n u.chunk))).reindex (by
        rw [Numeral.card]; exact inventory_size s n u.chunk)))

theorem width_stamp {u : Method (K hm) j} (h : Fits a e j)
    (second : u.second = e.2.1) (parameter : u.n = e.1.u-1) :
    (glyph e).Slot = Glyph u := by
  have pos := h.valid.1
  have eq : (glyph e).n = u.n := by rw [parameter]; unfold glyph Move.n; dsimp; omega
  unfold Move.Slot Glyph
  rw [eq,second]
  rfl

def point {u : Method (K hm) j} (h : Fits a e j)
    (second : u.second = e.2.1) (parameter : u.n = e.1.u-1) :
    (glyph e).Slot ≃ Glyph u := Equiv.cast (width_stamp h second parameter)

def openDigit {u : Method (K hm) j} (s n k : ℕ) (es : List Stamp)
    (h : Fits a e j) (second : u.second = e.2.1) (parameter : u.n = e.1.u-1) :
    Pending s n k (e::es) ≃ (Fin s → Glyph u) × Pending s n k es :=
  (Equiv.prodAssoc ..).trans (Equiv.prodCongr
    (Equiv.arrowCongr (Equiv.refl _) (point h second parameter)) (Equiv.refl _))

end
end ThinMatmul.LiveCap.Inventory
