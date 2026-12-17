import StraightDecode

namespace ThinMatmul.Straight
open Panel Batch
open FiniteFormula (grid grid_nd)
variable {a b c Q s : Nat}

theorem size_grid (a b : Nat) : (grid a b).size = a*b := by simp [grid]

theorem Can.box {I J O A : Type} {F : Input I → Input O} {n : Nat}
    (h : Can n F) (p : Schedule J) (f : Input A → J → Input I)
    (ok : ∀ j, Can 0 (fun x => f x j)) :
    Can (p.size*n) (fun x => fun w : J × O => F (f x w.1) w.2) := by
  intro T r x z hx
  have t := Spent.each (r:=r) (n:=n) p.entries
    (fun j u => Available u (fun t => F (f (x t) j)))
    (fun _ _ _ up g i => up (g i))
    (fun j _ _ up => by
      have bound := (ok j) T _ x (up z) (fun i => up (hx i))
      exact (bound.seq (fun _ keep u => h T _ _ (keep (up z)) u)).relax (by omega))
  exact t.post (fun _ _ val w => val _ (p.covers w.1) w.2)

section
variable (B : Batch Q s c)
abbrev Tile (a b Q s : Nat) := Fin (tileList a b Q s).length
abbrev TileGates (a b : Nat) (B : Batch Q s c) := Tile a b Q s × Fin (keys B).length

def tileX (x : Input (Grid a b)) (i : Tile a b Q s) (j : source Q s) :=
  let t := (tileList a b Q s).get i
  xTile (fun u v => x (u,v)) t.1 t.2 j.1 j.2.1 j.2.2

def tileY (y : Input (Grid b c)) (i : Tile a b Q s) (j : columns Q s c) :=
  let t := (tileList a b Q s).get i
  yTile (fun u v => y (u,v)) t.2 j.1 j.2.1 j.2.2

def readTile (p : Input (Tile a b Q s × columns Q s c)) (i : Grid a c) (j : Nat) :=
  if h : (i.1.val / s / Q,j) ∈ tileList a b Q s then
    p (number _ _ h,⟨i.1.val / s % Q,Nat.mod_lt _ B.pq⟩,⟨i.1.val%s,Nat.mod_lt _ B.ps⟩,i.2)
  else 0

def gather (p : Input (Tile a b Q s × columns Q s c)) (i : Grid a c) :=
  total (List.range (count b s)) (readTile B p i)

theorem gather_cost : Can (a*c*count b s) (gather (a:=a) (b:=b) B) := by
  intro A r x z h
  have val := Spent.each (r:=r) (n:=(List.range (count b s)).length) (grid a c).entries
    (fun i u => u (fun j => gather B (x j) i)) (fun _ _ _ up g => up g)
    (fun i _ _ up => Spent.total _ (fun k => readTile B (x k) i) (up z) (by
      intro j _
      simp only [readTile,dite_eq_left (index_tile i.1 j (by assumption))]
      exact up (h _)))
  have eq : (grid a c).entries.length = a*c := size_grid a c
  rw [eq,List.length_range] at val
  exact val.post (fun _ _ p i => p i ((grid a c).covers _))

theorem tiles (ready : B.Ready) (ha : Q*s ≤ a) (hb : s ≤ b) :
    ∃ P : MM a b c, P.Correct ∧ P.products = (tileList a b Q s).length * B.cost ∧
      P.work ≤ 100000000000*a*b := by
  let l := tileList a b Q s
  let sched := Schedule.fin l.length
  let gates := sched.pair (Schedule.fin (keys B).length)
  have X := (left_cost B ready).box sched tileX (by
    intro j A r x z hx
    refine Spent.pure ?_
    intro o
    simp only [tileX,xTile]
    split
    · split <;> first | exact hx _ | exact z
    exact z)
  have Y := (right_cost B ready).box sched tileY (by
    intro j A r x z hx
    refine Spent.pure ?_
    intro o
    simp only [tileY,yTile]
    split <;> first | exact hx _ | exact z)
  have Z := ((answer_cost B ready).par sched).seq (gather_cost (a:=a) (b:=b) B)
  have valid : ∀ (x : Input (Grid a b)) (y : Input (Grid b c)) (o : Grid a c),
      gather B (fun t : Tile a b Q s × columns Q s c => answer B
        (fun j => left B (tileX x t.1) j * right B (tileY y t.1) j) t.2)
          o = prodAt x y o := by
    intro x y o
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
  obtain ⟨P,ok,p,w⟩ := package gates (Dense.distinct_pair _ _ (List.nodup_finRange _)
    (List.nodup_finRange _)) _ _ _ X Y Z valid
  have eq : gates.size = l.length * B.cost := by
    simp only [gates,sched,Schedule.size_pair,Schedule.size_fin]
    rfl
  refine ⟨P,ok,p.trans eq,Nat.le_trans w ?_⟩
  rw [eq,show sched.size = l.length from Schedule.size_fin _]
  have tilesRoom : l.length * (Q*s*s) ≤ (2*a)*(2*b) := by
    rw [show l.length = _ from tileList_length]
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul (pad_le_two ha) (pad_le_two hb))
    ac_rfl
  have add : a*c*count b s ≤ a*(2*b) := by
    rw [Nat.mul_assoc,Nat.mul_comm c]
    exact Nat.mul_le_mul_left a (Nat.le_trans
      (Nat.mul_le_mul_left _ ready.dims.2.2.2.1) (pad_le_two hb))
  have w := Nat.mul_le_mul_left l.length ready.products
  grind

end
end ThinMatmul.Straight
