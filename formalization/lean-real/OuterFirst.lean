import OuterAdvance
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

open PackedRestriction (tags Wire wires Dimensions)
open MultiState (Coord schedule schedule_nd)
open PackedDigit (cross)
open MultiTensor (mem_pair)
open PackedReserve (wires_all)
variable {L : Dimensions} {a : Fin t → ℕ} {base : ℕ}

def ticket [DecidableEq X] (I : ℕ) (l : List X)
    (i : Fin (I/l.length)) (x : X) (hx : x ∈ l) : Bill (Fin I) :=
  let f := cross (List.finRange (I/l.length)) l
  let k := rank (i,x) f
  have h : k.out < I := by
    rw [show k.out = _ from (rank_ok _ _).1]
    exact (List.idxOf_lt_length_of_mem (mem_pair (List.mem_finRange i) hx)).trans_le
      (PackedBranch.alloc_size I l)
  ⟨⟨k.out,h⟩,k.fee+8*f.length+8⟩

theorem ticket_ok [DecidableEq X] (I : ℕ) (l : List X)
    (i : Fin (I/l.length)) (x : X) (hx : x ∈ l) :
    (ticket I l i x hx).out = PackedBranch.label I l i x ∧
    (ticket I l i x hx).fee ≤ 12*I+9 := by
  have mem := mem_pair (List.mem_finRange i) hx
  have h := (rank_ok (i,x) (cross (List.finRange (I/l.length)) l))
  have a := PackedBranch.alloc_size I l
  simp only [ticket,h.1,PackedBranch.label,BatchCanonical.pack,dite_eq_left mem,true_and]
  omega

def reindex {J : Type} [DecidableEq (J × Wire L d)] {js : List J}
    (z : BlockAddr H (schedule (I/(cross js (wires L d)).length) w v a) js L d) :
    Bill (Fin H × On (schedule I w v a)) :=
  let data := cross js (wires L d)
  let row := z.2.1.val
  let u := ticket I data row.1 (z.2.2.1.val,z.2.2.2)
    (mem_pair z.2.2.1.property (wires_all ..))
  let x : Coord I w v t := (u.out,row.2)
  have valid : x ∈ schedule I w v a :=
    MultiState.scheduled.mpr ((MultiState.scheduled (x:=z.2.1.val)).mp z.2.1.property)
  ⟨(z.1,⟨x,valid⟩),u.fee+12⟩

theorem reindex_ok {J : Type} [DecidableEq (J × Wire L d)] {js : List J}
    (src : Ports H (schedule I w v a) S)
    (z : BlockAddr H (schedule (I/(cross js (wires L d)).length) w v a) js L d) :
    src (reindex z).out = subarray js src z ∧ (reindex z).fee ≤ 12*I+21 := by
  constructor
  · apply congrArg src
    refine Prod.ext rfl ?_
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    exact (ticket_ok I (cross js (wires L d)) z.2.1.val.1 (z.2.2.1.val,z.2.2.2) (mem_pair z.2.2.1.property (wires_all ..))).1
  · exact Nat.add_le_add_right (ticket_ok I (cross js (wires L d)) z.2.1.val.1 (z.2.2.1.val,z.2.2.2) (mem_pair z.2.2.1.property (wires_all ..))).2 12

def entryCost (B I : ℕ) := (6*B+5)+(12*I+21)+10

def firstFile [DecidableEq S] [DecidableEq (On (schedule I w v a))]
    [DecidableEq (PackedRestriction.Tag l × Wire L d)]
    (s : Schedule S) (nd : s.entries.Nodup)
    (ok : Nonempty (Ports (H*N) (schedule I w v a) S)) (base : ℕ) :
    let q := serial ((Schedule.fin _).pair (keys _)) s ok
    Built (rearrange (N:=H) (u:=N) (R:=L) (d:=d) (subarray (tags base l) q))
      (entryCost s.size I) := by
  let b := ordered ((Schedule.fin (H*N)).pair (keys (schedule I w v a))) s
    (Dense.distinct_pair _ _ (List.nodup_finRange _) (List.Nodup.attach (schedule_nd ..))) nd ok
  let q := serial ((Schedule.fin _).pair (keys _)) s ok
  intro addr
  refine {
    read := fun z =>
      let r := reindex (I:=I) (js:=tags base l) (L:=L) (d:=d) (a:=a) (w:=w) (v:=v)
        (finProdFinEquiv (z.1,z.2.1.1),z.2.2,z.2.1.2)
      let v := b.read r.out
      ⟨v.out,v.fee+r.fee+10⟩
    ok := fun z => (b.ok _).trans (reindex_ok q _).1
    bound := fun z => Nat.add_le_add_right (Nat.add_le_add (b.bound _) (reindex_ok q _).2) _ }
end ThinMatmul.ChainRows.Prefix.Outer
