import OuterCompare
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

open HistoryCost.WireCost
open PackedDigit (cross cross_length)
open MultiState (schedule Coord)
open PackedRestriction (Eval points Wire wires tags Tag Dimensions)
open SingleRun (radix)


/-- An independent implementation of a lookup with bit-priced tests.
Writing and advancing ordinal indices are billed at the uniform margin. -/
structure Meter (n B : ℕ) (v : Bill X) where
  work : Bill X
  eq : work.out = v.out
  fee : work.fee ≤ margin n B * v.fee

def Meter.read [DecidableEq X] (q : Compare xs (control n B))
    (x : X) (h : x ∈ xs) : Meter n B (rank x xs) :=
  let t := rank_bits q x h (control_le n B)
  ⟨runRank q.run x xs,t.1.trans (rank_ok x xs).1.symm,t.2⟩

def Meter.seek [DecidableEq X] (q : Compare xs (control n B))
    (x : X) (h : x ∈ xs) (room : xs.length ≤ ys.length) :
    Meter n B (search x xs ys h room) := by
  let z := Meter.read q x h
  have eq := z.eq
  have fit : z.work.out < ys.length := by
    rw [eq,(rank_ok x xs).1]
    exact (List.idxOf_lt_length_of_mem h).trans_le room
  refine ⟨⟨ys[z.work.out],z.work.fee+margin n B*(2*z.work.out+4)⟩,?_,?_⟩
  · dsimp only [search]
    simp only [eq]
  · dsimp only [search]
    rw [eq,Nat.add_assoc (rank x xs).fee,Nat.mul_add (margin n B) (rank x xs).fee]
    exact Nat.add_le_add_right z.fee _

def Meter.order [DecidableEq X] [DecidableEq Y]
    (a : Schedule X) (b : Schedule Y) (nd : a.entries.Nodup) (nb : b.entries.Nodup)
    (ok : Nonempty (X ↪ Y)) (p : Compare a.entries (control n B)) (x : X) :
    Meter n B ((ordered a b nd nb ok).read x) :=
  Meter.seek p x (a.covers x) (serial_room a b nd ok)

def Meter.pack [DecidableEq X] (I : ℕ) (l : List X) (i : Fin (I/l.length)) (x : X) (h : x ∈ l)
    (q : Compare (cross (List.finRange (I/l.length)) l) (control n B)) :
    Meter n B (ticket I l i x h) := by
  let z := Meter.read q (i,x) (MultiTensor.mem_pair (List.mem_finRange i) h)
  let len := (cross (List.finRange (I/l.length)) l).length
  have fit : z.work.out < I := by
    rw [z.eq,(rank_ok ..).1]
    exact (List.idxOf_lt_length_of_mem (MultiTensor.mem_pair (List.mem_finRange i) h)).trans_le
      (PackedBranch.alloc_size I l)
  refine ⟨⟨⟨z.work.out,fit⟩,z.work.fee+margin n B*(8*len+8)⟩,Fin.ext z.eq,?_⟩
  change _ ≤ margin n B * ((rank (i,x) _).fee+8*len+8)
  rw [Nat.add_assoc _ (8*len),Nat.mul_add (margin n B) (rank _ _).fee]
  exact Nat.add_le_add_right z.fee _

variable {f : Fin t → ℕ}

def Meter.pickRow [DecidableEq X] [DecidableEq (Coord I w v t)]
    (ok : Room l xs (schedule I w v f))
    (nx : xs.Nodup) (ny : (schedule I w v f).Nodup)
    (x : History l) (r : Selected 0 x) (y : On (schedule I w v f))
    (small : t ≤ 2*extent n B) (size : (schedule I w v f).length ≤ B)
    (e : height l ≤ extent n B) : Meter n B (pick ok nx ny x r y) := by
  let s := sigmaSchedule (localOrder x r) (fun _ => keys (schedule I w v f))
  have nd : s.entries.Nodup := by
    unfold s
    rw [localOrder_eq]
    exact columns_nd x ny
  let eq : Compare s.entries (control n B) := {
    run := fun i j => ⟨(pairEq i j).value,(pairEq i j).bits⟩
    law := pairEq_ok
    price := fun i _ j _ => (historyCompare x small size e).price i ((columns x _).covers i)
      j ((columns x _).covers j) }
  let z := Meter.order s (keys xs) nd nx.attach (ok x) eq ⟨r,y⟩
  let cost := LiveCap.Computed.Unrank.tariff (table r.val)+10*(ranks l+xs.length+1)
  refine ⟨⟨z.work.out,margin n B * cost + z.work.fee⟩,z.eq,?_⟩
  change _ ≤ margin n B * (cost + _)
  exact (Nat.add_le_add_left z.fee (margin n B * cost)).trans_eq (Nat.mul_add _ _ _).symm
end ThinMatmul.ChainRows.Prefix.Outer
