import AddressChartAddress
import HistoryScheduleActual
import WindowXSelected
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4800
set_option cleanup.letToHave false
namespace ThinMatmul.ChainRows.Prefix.Outer
open IntegralAlgebra
open IntegralAlgebra.VectorBranch (On Fixed Selected)
open IntegralAlgebra.Initial.Replay.GradeMeter (Bill)
open PackedHistory (History Batch)
open PackedBranch (Job batches)
open HistoryCost
open SingleRun (ranks)
open Cascade.Compile (Poly)
variable {A X Y Z U S : Type} {N B H I d m r n t R K w v : ℕ}
  {xs : List X} {ys : List Y} {l : List Batch} {bs : List (List Job)}

/-- The executable lookup and its charge never evaluate the reference embedding. -/
structure Built (p : X ↪ Y) (limit : ℕ) where
  read : X → Bill Y
  ok : ∀ x, (read x).out = p x
  bound : ∀ x, (read x).fee ≤ limit

def Built.widen {p : X ↪ Y} (b : Built p N) (le : N ≤ B) : Built p B :=
  ⟨b.read,b.ok,fun x => (b.bound x).trans le⟩

def rank [DecidableEq X] (x : X) : List X → Bill ℕ
  | [] => ⟨0,1⟩
  | y::ys =>
    if x = y then ⟨0,4⟩
    else let b := rank x ys; ⟨b.out+1,b.fee+4⟩

theorem rank_ok [DecidableEq X] (x : X) (l : List X) :
    (rank x l).out = l.idxOf x ∧ (rank x l).fee ≤ 4*l.length + 1 := by
  induction l with
  | nil => simp [rank]
  | cons y ys ih =>
    by_cases h : x = y
    · subst x; simp [rank]; omega
    · simp [rank,h,Ne.symm h,ih.1];omega

def search [DecidableEq X] (x : X) (xs : List X) (ys : List Y)
    (inX : x ∈ xs) (room : xs.length ≤ ys.length) : Bill Y :=
  let i := rank x xs
  have h : i.out < ys.length := by
    rw [show i.out = _ from (rank_ok x xs).1]
    exact (List.idxOf_lt_length_of_mem inX).trans_le room
  ⟨ys[i.out],i.fee+2*i.out+4⟩

theorem search_bound [DecidableEq X] (x : X) (xs : List X) (ys : List Y)
    (inX : x ∈ xs) (room : xs.length ≤ ys.length) :
    (search x xs ys inX room).fee ≤ 6*ys.length+5 := by
  have h := List.idxOf_lt_length_of_mem inX
  have g := (rank_ok x xs).2
  simp only [search,(rank_ok x xs).1]
  omega

theorem serial_room (a : Schedule X) (b : Schedule Y) (nd : a.entries.Nodup)
    (ok : Nonempty (X ↪ Y)) : a.entries.length ≤ b.entries.length := by
  obtain ⟨e⟩ := ok
  simpa only [List.length_map] using (nd.map e.injective).length_le_of_subset
    (show a.entries.map e ⊆ b.entries from fun z _ => b.covers z)

def ordered [DecidableEq X] [DecidableEq Y]
    (a : Schedule X) (b : Schedule Y) (nd : a.entries.Nodup) (nb : b.entries.Nodup)
    (ok : Nonempty (X ↪ Y)) : Built (serial a b ok) (6*b.entries.length+5) where
  read x := search x a.entries b.entries (a.covers x) (serial_room a b nd ok)
  ok x := by
    simp only [search,(rank_ok x a.entries).1,serial,Function.Embedding.coeFn_mk,
      normalized a nd,normalized b nb]
  bound x := search_bound ..
end ThinMatmul.ChainRows.Prefix.Outer
