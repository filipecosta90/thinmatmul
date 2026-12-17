import StraightAnswerCode
import StraightMasks

namespace ThinMatmul.Straight
open Panel Batch
open FiniteFormula (grid grid_nd)
variable {Q s c : Nat} (a b : Nat) (B : Batch Q s c) (g : B.Ready)

namespace Add
def padTilesX (Q s : Nat) : Add (Grid a b) (Tile a b Q s × source Q s) :=
  load fun u =>
    let t := (tileList a b Q s).get u.1
    let i := (t.1*Q + u.2.1.val)*s + u.2.2.1.val
    let j := t.2*s + u.2.2.2.val
    if h : i < a then if k : j < b then some (⟨_,h⟩,⟨_,k⟩) else none else none

def padTilesY (Q s c : Nat) : Add (Grid b c) (Tile a b Q s × columns Q s c) :=
  load fun u =>
    let t := (tileList a b Q s).get u.1
    let j := t.2*s + u.2.2.1.val
    if k : j < b then some (⟨_,k⟩,u.2.2.2) else none

def gatherInput : Add (Tile a b Q s × columns Q s c) (Grid a c × Nat) :=
  load fun p =>
    if h : (p.1.1.val / s / Q,p.2) ∈ tileList a b Q s then
      some (number _ _ h,⟨p.1.1.val / s % Q,Nat.mod_lt _ B.pq⟩,
        ⟨p.1.1.val%s,Nat.mod_lt _ B.ps⟩,p.1.2)
    else none

def collectTiles : Add (Tile a b Q s × columns Q s c) (Grid a c) :=
  (gatherInput a b B).seq
    (((totalCode (List.range (count b s))).par (grid a c)).select (fun i => (i,())))

theorem collectTiles_eval (v : Input (Tile a b Q s × columns Q s c)) :
    (collectTiles a b B).eval v = gather B v := by
  funext i
  rw [collectTiles,seq_eval,select_eval,par_eval,totalCode_eval]
  unfold gather Panel.total
  congr 2
  funext j
  simp only [gatherInput,load_eval,readTile]
  split <;> rfl

def tilesLeft := (padTilesX a b Q s).seq ((leftCode B g).par (Schedule.fin (tileList a b Q s).length))
def tilesRight := (padTilesY a b Q s c).seq ((rightCode B g).par (Schedule.fin (tileList a b Q s).length))
def tilesAnswer := ((answerCode B g).par (Schedule.fin (tileList a b Q s).length)).seq
    (collectTiles a b B)

theorem tilesLeft_eval (x : Input (Grid a b)) (t : TileGates a b B) :
    (tilesLeft a b B g).eval x t = left B (tileX x t.1) t.2 := by
  rw [tilesLeft,seq_eval,par_eval,(leftCode_spec B g).2]
  apply congrArg (fun v => left B v t.2)
  funext i
  simp only [padTilesX,load_eval,tileX,xTile]
  split <;> try split
  all_goals rfl

theorem tilesRight_eval (y : Input (Grid b c)) (t : TileGates a b B) :
    (tilesRight a b B g).eval y t = right B (tileY y t.1) t.2 := by
  rw [tilesRight,seq_eval,par_eval,(rightCode_spec B g).2]
  apply congrArg (fun v => right B v t.2)
  funext i
  simp only [padTilesY,load_eval,tileY,yTile]
  split <;> rfl

theorem tilesAnswer_eval (v : Input (TileGates a b B)) (o : Grid a c) :
    (tilesAnswer a b B g).eval v o =
      gather B (fun t => answer B (fun j => v (t.1,j)) t.2) o := by
  rw [tilesAnswer,seq_eval,collectTiles_eval]
  apply congrArg (fun w => gather B w o)
  funext p
  rw [par_eval,answerCode_eval B g]

end Add

namespace Bilinear
open ThinMatmul.Straight.Add

def panelsCode : MM a b c :=
  package ((Schedule.fin (tileList a b Q s).length).pair (Schedule.fin (keys B).length))
    (Dense.distinct_pair _ _ (List.nodup_finRange _) (List.nodup_finRange _))
    (tilesLeft a b B g) (tilesRight a b B g) (tilesAnswer a b B g)

instance panelsCode_eq : DecidableEq (panelsCode a b B g).W :=
  inferInstanceAs (DecidableEq (TileGates a b B))

theorem panelsCode_spec (ha : Q*s ≤ a) (hb : s ≤ b) :
    let P := panelsCode a b B g
    P.Correct ∧ P.products = (tileList a b Q s).length * B.cost ∧
      P.work ≤ 100000000000*a*b := by
  have pr : (panelsCode a b B g).products = (tileList a b Q s).length * B.cost := by
    simp only [panelsCode,package,products,Schedule.size_pair,Schedule.size_fin]
    rfl
  refine ⟨?_,pr,?_⟩
  · intro x y o
    rw [panelsCode,package_eval,tilesAnswer_eval]
    simp only [tilesLeft_eval,tilesRight_eval]
    let X := fun i j => x (i,j)
    let Y := fun i j => y (i,j)
    refine Eq.trans ?_ (B.tiled_correct multiply X Y o.1 o.2)
    apply total_congr
    intro j hj
    have mem := index_tile (Q:=Q) (s:=s) o.1 j hj
    simp only [readTile,dite_eq_left mem,allTiles]
    rw [ScanCircuit.lookup_map _ (fun p => B.run multiply (xTile X p.1 p.2)
      (yTile Y p.2)) _ mem]
    dsimp only
    unfold tileX tileY
    simp only [get_number]
    exact calc_batch B (xTile X (o.1.val / s / Q) j) (yTile Y j) _
  let l := tileList a b Q s
  rw [work,pr]
  simp only [panelsCode,package,tilesLeft,tilesRight,tilesAnswer,collectTiles,gatherInput,
    padTilesX,padTilesY,seq_size,load_size,par_size,select_size,totalCode_size,List.length_range,
    size_grid,Schedule.size_fin,Nat.zero_add]
  have tilesRoom : l.length * (Q*s*s) ≤ (2*a)*(2*b) := by
    rw [show l.length = _ from tileList_length]
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul (pad_le_two ha) (pad_le_two hb))
    ac_rfl
  have add : a*c*count b s ≤ a*(2*b) := by
    rw [Nat.mul_assoc,Nat.mul_comm c]
    exact Nat.mul_le_mul_left a (Nat.le_trans
      (Nat.mul_le_mul_left _ g.dims.2.2.2.1) (pad_le_two hb))
  have w := Nat.mul_le_mul_left l.length g.products
  have x := Nat.mul_le_mul_left l.length (leftCode_spec B g).1
  have y := Nat.mul_le_mul_left l.length (rightCode_spec B g).1
  have z := Nat.mul_le_mul_left l.length (answerCode_size B g)
  unfold l at *
  grind

end Bilinear
end ThinMatmul.Straight
