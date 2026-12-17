import RamWireFreezeRaw

/-! A first-order source language for grouped stages. The names are
materialized once per occurrence, with no dependency on equality or
port functions of the source network. The physical pass charges the
typed dimension, first-key and port fields. -/
namespace ThinMatmul.WordRAM.Flat.Freeze
open Straight
open Physical (Bits)
open GroupedCopies (Target)
open IntegralList (ListForm)
open GroupedRect.Combine (Batch Keys)
variable {A B : Type} {n I x y k r e a b c d u v N M : ℕ}

namespace Raw

def index (r : Raw A B) (i : Bits) :=
  (search Test.bits i r.labels).1.length

theorem small (r : Raw A B) (z : Bits) (le : r.size ≤ n) :
    r.index z < 2*n+1 := by
  have p : load r.labels ≤ n := (Nat.le_add_left ..).trans le
  have h : r.labels.length ≤ n := (Nat.le_add_left ..).trans p
  rw [index,ordinal,Physical.num_size]
  have u (α : Type) [DecidableEq α] (l : List α) (x : α) : l.idxOf x ≤ l.length :=
    List.idxOf_le_length ..
  exact Nat.lt_succ_of_le ((u Bits r.labels z).trans (by omega))

theorem bounded (r : Raw A B) (le : r.size ≤ n) : r.read.1.Bounded (2*n+1) := by
  simp only [read,Listing.Bounded,scan_map,List.forall_mem_map]
  refine ⟨fun i _ => r.small i.2 le,?_,fun j _ => r.small j.2 le⟩
  intro g _
  cases g with
  | clear z => exact r.small z le
  | add z w | sub z w => exact max_lt (r.small z le) (r.small w le)
  | nop => exact Nat.succ_pos _

theorem shrinks (r : Raw A B) : r.read.1.size ≤ r.size :=
  r.sized.trans_le (Nat.le_add_right ..)

end Raw

structure Leaf (I x y k r e u v : ℕ) where
  keys : List (Keys I x y e)
  length : keys.length = r
  first : Raw (Grid u v × Copy I x y) (Grid u v × Keys I x y e)
  right : Raw (Copy I y k) (Fin r)
  decode : Raw (Fin r) (Copy I x k)

namespace Leaf
variable (L : Leaf I x y k r e u v)

def frame : Frame I x y k r e u v :=
  ⟨L.keys,L.length,L.first.read.1,L.right.read.1,L.decode.read.1⟩

def size := 1+I+x+y+k+r+e+u+v+L.keys.length+L.first.size+L.right.size+L.decode.size

def cost := L.first.cost+L.right.cost+L.decode.cost+64*(L.size+1)

theorem shrinks : L.frame.size ≤ L.size := by
  unfold frame Frame.size size
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl L.first.shrinks)
    L.right.shrinks) L.decode.shrinks

theorem room (le : L.size ≤ n) : L.frame.Bounded n := by
  unfold size at le
  exact ⟨L.shrinks.trans le,L.first.bounded (by omega), L.right.bounded (by omega),
    L.decode.bounded (by omega)⟩

theorem budget (le : L.size ≤ n) : L.cost ≤ 512*(n+1)^2 := by
  have ls : L.first.size ≤ n := by unfold size at le;omega
  have rs : L.right.size ≤ n := by unfold size at le;omega
  have os : L.decode.size ≤ n := by unfold size at le;omega
  have a := (L.first.bound ls).2.2
  have b := (L.right.bound rs).2.2
  have c := (L.decode.bound os).2.2
  have z : n+1 ≤ (n+1)^2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
  unfold cost
  omega

end Leaf

inductive Source : ℕ → ℕ → ℕ → ℕ → Type where
  | start (a b : ℕ) : Source a b 1 0
  | step {a b c d N M I x y k r e u v : ℕ} (prev : Source a b c d)
    (L : Leaf I x y k r e u v)
    (hi : 0<I) (hx : 0<x) (hk : 0<k) (hu : 0<u) (hv : 0<v)
    (rows : N≤a*x*u) (inner : M≤b*y*v) : Source N M (c*k) (d+1)

namespace Source

def archive : {a b c d : ℕ} → Source a b c d → Archive a b c d
  | _,_,_,_,.start i j => .start i j
  | _,_,_,_,.step p L hi hx hk hu hv rows inner =>
    .step p.archive L.frame hi hx hk hu hv rows inner

def size : {a b c d : ℕ} → Source a b c d → ℕ
  | _,_,_,_,.start i j => 1+i+j
  | a,b,_,_,.step p L .. => a+b+L.size+p.size

def cost : {a b c d : ℕ} → Source a b c d → ℕ
  | _,_,_,_,.start .. => 0
  | _,_,_,_,.step p L .. => p.cost+L.cost

theorem shrinks (z : Source a b c d) : z.archive.size ≤ z.size := by
  induction z with
  | start => exact le_rfl
  | step p L _ _ _ _ _ _ _ ih =>
    rw [archive,size,Archive.size]
    exact Nat.add_le_add (Nat.add_le_add le_rfl L.shrinks) ih

theorem bounded (z : Source a b c d) (le : z.size ≤ n) :
    Archive.Bounded n z.archive ∧ z.cost ≤ d*(512*(n+1)^2) := by
  induction z with
  | start => exact ⟨le,Nat.zero_le _⟩
  | step p L _ _ _ _ _ _ _ ih =>
    rw [size] at le
    obtain ⟨h,g⟩ := ih (by omega)
    rw [archive,Archive.Bounded,cost,Nat.succ_mul]
    exact ⟨⟨by omega,by omega,L.room (by omega),h⟩,Nat.add_le_add g (L.budget (by omega))⟩

theorem setup (z : Source a b c d) (le : z.size ≤ n) :
    z.cost + z.archive.physicalSetup ≤ d*(2^47*(n+1)^3) ∧
    z.archive.physicalProbe ≤ 2^30*(n+1)^2 := by
  obtain ⟨h,g⟩ := z.bounded le
  obtain ⟨pre,probe⟩ := Archive.physical_le _ _ h
  refine ⟨(Nat.add_le_add g pre).trans ?_,probe⟩
  rw [←mul_add]
  apply Nat.mul_le_mul_left
  have p : (n+1)^2 ≤ (n+1)^3 := Nat.pow_le_pow_right (by omega) (by decide)
  omega

end Source
end ThinMatmul.WordRAM.Flat.Freeze
