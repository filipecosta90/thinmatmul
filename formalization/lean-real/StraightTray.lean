import StraightSim

namespace ThinMatmul.Straight
open MultiTensor (delta pick pair_sum mul_sum sum_mul congr_sum)
open ScanCircuit (sumOn)
open PacketRecovery (packet_swap)
open GroupedCopies (Target)
open IntegralList (ListForm)
open GroupedRect.Combine (Batch Keys blocks blocks_nd)
open FiniteFormula (grid grid_nd)
open Copies (major minor join_split sum_blocks)
open scoped Classical
variable {I x y k r e a b c u v : Nat}
local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (Copy I x y))

structure Tray (W : Type) (I d : Nat) where
  read : Fin d → Fin I → W
  index : W → Fin d × Fin I
  loaded : ∀ w, read (index w).1 (index w).2 = w

noncomputable def place (P : MM a b c) (hp : 0 < P.products) (hi : 0 < I) :
    Tray P.W I (ScanCost.cutoff P.products I) := by
  let read := fun q : Nat => P.wires.entries.get (if h : q<P.products then ⟨q,h⟩ else ⟨0,hp⟩)
  let slot := fun w : P.W => Panel.number _ w (P.wires.covers w)
  let fit : P.products ≤ ScanCost.cutoff P.products I * I :=
    (ScanCost.cutoff_le_iff hi).mp (Nat.le_refl _)
  refine ⟨fun i j => read (i.val * I + j.val),fun w =>
    (⟨(slot w).val / I,(Nat.div_lt_iff_lt_mul hi).mpr (Nat.lt_of_lt_of_le (slot w).isLt fit)⟩,
     ⟨(slot w).val % I,Nat.mod_lt _ hi⟩),?_⟩
  intro w
  simp only [read,Nat.div_add_mod',dite_eq_left (show (slot w).val<P.products from (slot w).isLt)]
  exact Panel.get_number _ _ (P.wires.covers w)

namespace Tray
variable {d : Nat} (P : MM a b c) (T : Tray P.W I d) (F : ListForm Int (Target I x y k) r e)
  (B : Batch F u v)

abbrev Tags (W : Type) (d x y e : Nat) := W × Grid x y ⊕ Fin d × Fin e

def inject {W : Type} (T : Tray W I d) (l : Fin d) :
    Keys I x y e → Tags W d x y e
  | .inl j => .inl (T.read l j.1,j.2)
  | .inr i => .inr (l,i)

def pair {a b x y : Nat} (i : Grid a b) (j : Grid x y) : Grid (a*x) (b*y) :=
  (Copies.combine i.1 j.1,Copies.combine i.2 j.2)

def projection {a b x y : Nat} {W : Type} (f : Add (Grid a b) W)
    (X : Input (Grid (a*x) (b*y))) (w : W × Grid x y) :=
  f.eval (fun i => X (pair i w.2)) w.1

def lift {W : Type} (T : Tray W I d) (X : Input (W × Grid x y))
    (l : Fin d) (j : Copy I x y) := X (T.read l j.1,j.2)

def keep {W : Type} (T : Tray W I d) (F : ListForm Int (Target I x y k) r e)
    (X : Input (W × Grid x y)) : Input (Tags W d x y e)
  | .inl j => X j
  | .inr p => copyForm F (T.lift X p.1) (.inr p.2)

theorem lookup {W : Type} (T : Tray W I d) (F : ListForm Int (Target I x y k) r e)
    (X : Input (W × Grid x y)) (l : Fin d) (j : Keys I x y e) :
    T.keep F X (T.inject l j) = copyForm F (T.lift X l) j := by
  cases j with
  | inl j => exact (form_entry F (T.lift X l) j).symm
  | inr j => rfl

def stages (hx : 0<x) (hk : 0<k) :
    Batched (a*x) (b*y) (c*k) (Tags P.W d x y e) (Fin d × Fin r) where
  pool := (P.wires.pair (grid x y)).either ((Schedule.fin d).pair (Schedule.fin e))
  no_keys := Dense.distinct_sum _ _ (Dense.distinct_pair _ _ P.nd grid_nd)
    (Dense.distinct_pair _ _ (List.nodup_finRange _) (List.nodup_finRange _))
  wires := (Schedule.fin d).pair (Schedule.fin r)
  distinct := Dense.distinct_pair _ _ (List.nodup_finRange _) (List.nodup_finRange _)
  key p := T.inject p.1 (F.choose p.2)
  first X := T.keep F (projection P.x X)
  right Y p := B.right.eval (T.lift (projection P.y Y) p.1) p.2
  out Z o := P.z.eval (fun w =>
    B.decode.eval (fun i => Z ((T.index w).1,i))
      ((T.index w).2,minor hx o.1,minor hk o.2))
      (major hx o.1,major hk o.2)

theorem valid (hx : 0<x) (hk : 0<k) (ok : P.Correct) (good : F.multiple id 1) :
    (stages P T F B hx hk).Correct := by
  intro X Y o
  have eq (w : P.W) : B.decode.eval (fun i =>
      T.keep F (projection P.x X) (T.inject (T.index w).fst (F.choose i)) *
        B.right.eval (T.lift (projection P.y Y) (T.index w).fst) i)
          ((T.index w).snd,minor hx o.1,minor hk o.2) =
      prodAt (fun i => projection P.x X (w,i)) (fun i => projection P.y Y (w,i))
        (minor hx o.1,minor hk o.2) := by
    refine Eq.trans ?_ ((list_product F good B (T.lift (projection P.x X) (T.index w).fst)
      (T.lift (projection P.y Y) (T.index w).fst)
      ((T.index w).snd,minor hx o.1,minor hk o.2)).trans ?_)
    · apply congrArg (fun z => B.decode.eval z _)
      funext i
      exact congrArg (· * _) (T.lookup F _ _ (F.choose i))
    simp only [lift,loaded]
  simp only [stages,eq]
  simp only [prodAt]
  rw [P.z.total P.wires P.nd]
  refine Eq.trans ?_ (sum_blocks (fun j => X (o.1,j) * Y (j,o.2)))
  rw [packet_swap]
  apply Panel.total_congr
  intro j _
  have v := ok (fun i => X (pair i (minor hx o.1,j)))
    (fun i => Y (pair i (j,minor hk o.2))) (major hx o.1,major hk o.2)
  simpa only [projection,Bilinear.calcZ,pair,join_split,sumOn] using v

end Tray
end ThinMatmul.Straight
