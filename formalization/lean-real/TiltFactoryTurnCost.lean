import TiltFactoryTurns

/-! The counts in the four batches of a pair sum to at most a
constant multiple of their starting population. In particular the
denominator and numerator of each rounding division fit the payment. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4800
namespace ThinMatmul.BudgetTransfer.Flat.Tilt.Balance
open ThinMatmul.Dyadic (Pair level)
open RunClock (Counts)
open Sweep.Trial (unitCost divCost)
open Cascade.Compile (Poly)
variable {n M u v s j N q : ℕ}

theorem div_mono (p : u ≤ v) : divCost u ≤ divCost v := by
  unfold divCost
  have e := unit_mono p
  gcongr

theorem div_poly {f : ℕ → ℕ} (h : Poly f) : Poly (fun x => divCost (f x)) :=
  let c := Poly.constant
  ((h.add (c 1)).mul ((unit_poly h).add (c 2))).add (c 1)

def one (N : ℕ) := 128*divCost ((2*N+2*N+2*N+N+N+16)^2)
def oneRun (N : ℕ) := N*N*one N+4

theorem oneRun_poly {f : ℕ → ℕ} (h : Poly f) : Poly (fun z => oneRun (f z)) :=
  let c := Poly.constant
  let e := (c 2).mul h
  let k := ((((e.add e).add e).add h).add h).add (c 16)
  ((h.mul h).mul ((c 128).mul (div_poly (k.power 2)))).add (c 4)

theorem walk_cost (l : Tape) (c : Counts) (work : mass c ≤ 2*N)
    (hn : n ≤ N) (hm : M ≤ N)
    (size : ∀ z ∈ l, z.1.u ≤ N ∧ z.1.h ≤ N) :
    (walk n M l c).2 ≤ l.length*one N+4 := by
  induction l generalizing c with
  | nil => simp [walk]
  | cons z l ih =>
    obtain ⟨p,y⟩ := z
    have le : range n M p c ≤ 2*N+2*N+2*N+N+N+16 := by
      obtain ⟨a,b⟩ := size _ List.mem_cons_self
      unfold range;dsimp only at a b;omega
    have bound := ih ((fixed n M y).advance p c) ((mass_advance ..).trans_le work)
      (fun z hz => size z (List.mem_cons_of_mem _ hz))
    simp only [walk,List.length_cons]
    rw [Nat.succ_mul l.length,Nat.add_comm (l.length*_ ),Nat.add_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (div_mono (Nat.pow_le_pow_left le 2))) bound

theorem replay_cost (a : Admitted n j q N) (hm : M^2 ≤ n) (small : s ≤ 2*N) :
    (replay n j M s).2 ≤ oneRun N := by
  have m : M ≤ N := ((Nat.le_self_pow (by decide : 2 ≠ 0) M).trans hm).trans a.small
  unfold replay
  rw [tagged]
  have b := walk_cost
    (((ActualGains.pairs n).map fun p => (p,IntegerChoice.binary j n n p)).reverse)
    ⟨s,0,0⟩ small a.small m (fun z hit => by
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hit)
      obtain ⟨u,v⟩ := pair_size p hp
      exact ⟨u.trans a.length,v.trans a.length⟩)
  rw [List.length_reverse,List.length_map] at b
  exact b.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ a.many) _)

def buildLimit (N : ℕ) := 16+N*N*(64*unitCost (Admitted.span N))

theorem buildLimit_poly {f : ℕ → ℕ} (h : Poly f) : Poly (fun z => buildLimit (f z)) :=
  let c := Poly.constant
  let a := (c 2).mul h
  let e := a.mul h
  let w := (((((((a.add h).add a).add h).add a).add e).add e).add (c 8))
  (c 16).add ((h.mul h).mul ((c 64).mul (unit_poly w)))

end ThinMatmul.BudgetTransfer.Flat.Tilt.Balance
