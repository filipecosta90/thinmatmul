import ThinMatmul.PanelFastRead
import ThinMatmul.PanelShared
import ThinMatmul.PanelRank

/-!
# A shared-scan implementation of a panel plan

A fast plan supplies one packet code for each digit length. The
arithmetic outside the scans consists of layout input sums, one
product and one scatter per wire, signed recoveries, and additions
of the answers for successive inner tiles.
-/

namespace ThinMatmul.Panel
open Lean.Grind ThinMatmul.DisjointRecovery ThinMatmul.Universal
universe u
variable {K : Type u} [CommRing K] {a b n Q s : Nat}

namespace Batch
variable (B : Batch Q s n)

structure Ready : Prop where
  alphaSize : B.alpha.size = 2^32
  width : 16 ≤ B.t
  size : B.d = 512*B.t
  room : n ≤ 2^B.t
  far : ∀ j h, h ≠ j → B.d ≤ 8 * card (diff (B.C j) (B.C h))
  budget : B.cost * n ≤ Q*s*s*(n+3)

structure Pair (K : Type u) [CommRing K] where
  first : MarkedRows.Code K 1 8 B.t
  second : MarkedRows.Code K 1 8 B.d

variable {B} (P : B.Pair K)

def Pair.small := sharedScanner B.alpha B.nd (indices B.alpha B.d).length P.first

def Pair.big := sharedScanner B.alpha B.nd (storage B.alpha B.t).length P.second

def Pair.Valid := P.small.Valid 1000000000 ∧ P.big.Valid 1000000000

def Pair.run (X : Fin Q → Fin s → Fin s → K) (Y : Fin Q → Fin s → Fin n → K) :=
  let T := fastProducts B.alpha B.z B.ss B.C P.small P.big
    Plan.ringProduct (B.left X) (B.right Y)
  let R := fastRead B.alpha B.z B.C P.big T
  fun (j : Fin Q) (r : Fin s) (k : Fin n) =>
    let h := pick (indices B.alpha B.t) B.enough j
    let row := selectRow B.alpha B.z B.ps (B.C h) r
    linear (fun key => R key h row)
      (recover (indices B.alpha B.t) h (pick B.ss B.room k))

theorem Pair.run_eq (ready : B.Ready) (ok : P.Valid) :
    P.run = B.run (Plan.ringProduct (K := K)) := by
  funext X Y j r k
  unfold Pair.run Batch.run Batch.table fromTable
  dsimp only
  rw [fastProducts_eq B.alpha B.nd _ _ _ _ _ _ _ _ ok.1 ok.2 B.half ready.far]
  have hk := B.sep.2.1 (pick B.ss B.room k) (List.getElem_mem _)
  refine only_congr _ (recovery_in_storage B.alpha _ _ _ hk) _ _ ?_
  intro key hkey
  exact fastRead_eq B.alpha B.nd B.z _ P.big ok.2 B.half _ key hkey _ _ (free_clip ..)

def Pair.tiled (X : Fin a → Fin b → K) (Y : Fin b → Fin n → K) :=
  let T := (tileList a b Q s).map fun p => (p,P.run (xTile X p.1 p.2) (yTile Y p.2))
  fun (i : Fin a) (k : Fin n) => total (List.range (count b s)) (fun y =>
    ScanCircuit.lookup (i.val / s / Q,y) (fun _ _ _ => 0) T
      ⟨i.val / s % Q, Nat.mod_lt _ B.pq⟩ ⟨i.val % s, Nat.mod_lt _ B.ps⟩ k)

theorem Pair.tiled_eq (ready : B.Ready) (ok : P.Valid) (X : Fin a → Fin b → K)
    (Y : Fin b → Fin n → K) :
    P.tiled X Y = B.tiled Plan.ringProduct X Y := by
  unfold Pair.tiled
  rw [P.run_eq ready ok]
  rfl

end Batch

inductive Fast (K : Type u) [CommRing K] {a b n : Nat} : Plan a b n → Type (max 1 u) where
  | direct : Fast K .direct
  | tiled {Q s : Nat} (B : Batch Q s n) (P : B.Pair K) : Fast K (.tiled B)

namespace Fast
variable {R : Plan a b n} (F : Fast K R)

def eval (X : Fin a → Fin b → K) (Y : Fin b → Fin n → K) : Fin a → Fin n → K :=
  match F with
  | .direct => (Plan.direct : Plan a b n).eval X Y
  | .tiled _ P => P.tiled X Y

def Valid : Prop :=
  match F with
  | .direct => True
  | .tiled B P => B.Ready ∧ P.Valid

theorem eval_eq (h : F.Valid) : F.eval = R.eval (K := K) := by
  cases F with
  | direct => rfl
  | tiled B P =>
    funext X Y
    exact P.tiled_eq h.1 h.2 X Y

end Fast
end ThinMatmul.Panel
