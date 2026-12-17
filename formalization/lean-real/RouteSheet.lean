import RouteAxes
namespace ThinMatmul.PackedBranch.Parallel
open Lean.Grind ThinMatmul.MultiTensor ThinMatmul.MultiState
open PackedHistory (Batch Rank Active)
open PackedRestriction (Siblings Node)
open ScanCircuit (sumOn)
universe u
variable {K : Type u} [CommRing K] {X Y Z R : Type} {s t l I Q U V W v a b c r n : Nat}
  {T D A B : Tensor K} {w : Batch} {e : Bool}
noncomputable section
open scoped Classical

namespace Test

def board {T : Fin l → Tensor K} {D : Fin l → Bool → Tensor K}
    (f : ∀ i, Fork (T i) (D i)) (q : Fin l → Bool) : Maps (product K l T) (outcome D q) :=
  ⟨packedX f q,packedY f q,packedZ f q⟩

theorem board_eq {T : Fin l → Tensor K} {D : Fin l → Bool → Tensor K}
    (f : ∀ i, Fork (T i) (D i)) (q : Fin l → Bool) : (batch _ f q).maps = board f q :=
  maps_ext (batch_eq_left f q) (batch_eq_right f q) (batch_eq_out f q)

variable [DecidableEq R] (S : Parallel.Split K (n+1) (ReaderSwap.p e n) a b c r)
  (hn : 0 < n) (A : Active R w) (u : Fin w.s → Nat)
  (room : Q*(List.ofFn (fun i => capacity e n (u i))).prod ≤ V)

def give (e : Bool) (n : Nat) (A : Active R w) (u : Fin w.s → Nat) (q : Rank w) :=
  (List.ofFn (fun i => cash e (Parallel.Split.bits A q i) n (u i))).prod

def lane (I : Nat) (_room : Q*(List.ofFn (fun i => capacity e n (u i))).prod ≤ V)
    (q : Rank w) : Maps (BatchCanonical.roots K I V w.s a b r)
      (Stack.base K I (Q*give e n A u q) (MultiState.child a b c (A.labels q))) :=
  ((before (t:=w) K e hn a b r u).accept (before_closed (t:=w) ..) I _room).repack
    ((after K e n a b c u A q).release (after_closed ..) I Q)
    ((board (fun i => S.routed hn (u i)) (Parallel.Split.bits A q)).prod
      (Restriction.pass (A:=PackedBranch.reserve K I Q) (PackedBranch.reserve_nd I Q)).maps)

theorem lane_eq (I : Nat) (q : Rank w) :
    ((canonical S hn I Q A u room).step q).maps = lane S hn A u I room q := by
  let g := before (t:=w) K e hn a b r u
  let h := after K e n a b c u A q
  let m := batch _ (fun i => S.routed hn (u i)) (Parallel.Split.bits A q)
  let k := (m.keep (C:=PackedBranch.reserve K I Q) (PackedBranch.reserve_nd I Q))
  have p := Rails.repack_eq _ _ (g.distinct.prod (PackedBranch.reserve_nd I Q))
    (h.distinct.prod (PackedBranch.reserve_nd I Q))
    (g.accept_ok (before_closed (t:=w) ..) I room) (h.release_ok (after_closed ..) I Q) k.maps
  refine p.trans ?_
  unfold k m Restriction.keep Restriction.parallel
  dsimp only
  rw [board_eq]
  rfl

def sheet (I U W : Nat) (_room : Q*(List.ofFn (fun i => capacity e n (u i))).prod ≤ V)
    (π : MultiState.Split s w.s l) (rest : Fin l → Shape) (q : Rank w) :
    Maps ((π.config I U V W (MultiState.parent w.s a b r) rest).tensor K)
      ((π.config I U (Q*give e n A u q) W (MultiState.child a b c (A.labels q)) rest).tensor K) :=
  (axes π _ _ _ _ _ _).repack (axes π _ _ _ _ _ _)
    ((lane S hn A u I _room q).prod
      (Restriction.pass (A:=remaining K U W rest) (remaining_nd U W rest)).maps)

theorem sheet_eq (I U W : Nat) (π : MultiState.Split s w.s l)
    (rest : Fin l → Shape) (q : Rank w) :
    ((configurations S hn I U Q W A u room π rest).step q).maps =
      sheet S hn A u I U W room π rest q := by
  let k := ((canonical S hn I Q A u room).step q).keep
    (C:=remaining K U W rest) (remaining_nd U W rest)
  have p := Rails.repack_eq _ _
    (separated_nd I U V W (MultiState.parent w.s a b r) rest)
    (separated_nd I U (Q*give e n A u q) W (MultiState.child a b c (A.labels q)) rest)
    (isolate π ..) (restore π ..) k.maps
  refine p.trans ?_
  unfold k Restriction.keep Restriction.parallel
  dsimp only
  rw [lane_eq]
  rfl

end Test
end
end ThinMatmul.PackedBranch.Parallel
