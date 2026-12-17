import WindowInterface
set_option maxHeartbeats 650000
set_option maxRecDepth 4600
namespace ThinMatmul.ChainRows
open IntegralAlgebra
open IntegralLayers (raw)
open PackedRestriction (Slot Dimensions Wire wires)
open PackedReserve (Within embed wires_all)
open MultiTensor (mem_pair)
open MultiState (Coord schedule)
open PackedBranch (allocate allocate_mem label_eq)
open PackedDigit (cross)
open Panel (total total_congr)
open IntegralAlgebra.BodyColumns (Grid)
variable {m n D C P B H d b c I u v t : ℕ} {hm : 0 < m}
  {S X Y J : Type} {xs : List X} {ys : List Y} {js : List J} {s : Schedule S}
  {matrix : Bool} {w w' : Limit} {A L M R : Dimensions} {cap : Within d M R}
  {side : Fin 3} {f : Slot → Wire M d → K hm}

variable {a : Fin t → ℕ}

def keys (xs : List X) : Schedule {x // x ∈ xs} := ⟨xs.attach, fun _ => List.mem_attach ..⟩

def blocksOn (H : ℕ) (xs : List X) (js : List J) (R : Dimensions) (d : ℕ) :
    Schedule (BlockAddr H xs js R d) :=
  (Schedule.fin H).pair ((keys xs).pair ((keys js).pair ⟨wires R d,wires_all R d⟩))

def remain [DecidableEq S] (cap : Within d M R) (dst : BlockAddr H xs js R d ↪ S)
    (z : S) : Bool :=
  (blocksOn H xs js M d).entries.any (fun i =>
    decide (dst (i.1,i.2.1,i.2.2.1,embed cap i.2.2.2) = z))

theorem remain_iff [DecidableEq S] [DecidableEq (J × Wire R d)]
    (p : Ports H (schedule I u v a) S) (i : Fin H) (x : Coord I u v t)
    (hx : x ∈ schedule I u v a) :
    remain cap (subarray js p) (atPort p i x hx) = true ↔
      ∃ h ∈ schedule (I/(cross js (wires R d)).length) u v a, ∃ j ∈ js, ∃ z : Wire M d,
        allocate I (cross js (wires R d)) (h,j,embed cap z) = x := by
  rw [remain,List.any_eq_true]
  constructor
  · rintro ⟨⟨i',⟨h,hh⟩,⟨j,hj⟩,z⟩,_,e⟩
    exact ⟨h,hh,j,hj,z,congrArg (fun t => t.2.val) (p.injective (of_decide_eq_true e))⟩
  · rintro ⟨h,hh,j,hj,z,rfl⟩
    exact ⟨(i,⟨h,hh⟩,⟨j,hj⟩,z),Schedule.covers _ _,decide_eq_true rfl⟩

@[macro_inline] def assembleRibbon [DecidableEq S] [DecidableEq (J × Wire R d)]
    (p : Ports H (schedule I u v a) S) (q : Ports H ys S)
    (grid : Grid hm c b d A L M R cap side f)
    (stage : Coord (I/(cross js (wires R d)).length) u v t → J → (Y → K hm) → Slot → K hm)
    (coef : Y → Coord I u v t → K hm)
    (load : ∀ x ∈ schedule (I/(cross js (wires R d)).length) u v a,
      ∀ j ∈ js, ∀ z : Wire M d, ∀ data : Y → K hm,
      Layer.run (raw grid.fs) (grid.load (stage x j data)) (embed cap z) =
      total ys (fun y => coef y (allocate I (cross js (wires R d)) (x,j,embed cap z)) * data y))
    (zero : ∀ y ∈ ys, ∀ x,
      (∀ h ∈ schedule (I/(cross js (wires R d)).length) u v a, ∀ j ∈ js, ∀ z : Wire M d,
        allocate I (cross js (wires R d)) (h,j,embed cap z) ≠ x) → coef y x = 0)
    (first : RunRibbon n D C P B s matrix w (subarray js p) q grid stage)
    (second : ColumnRibbon n D C P B s matrix w' (subarray js p) grid) :

    Executes n D C P B s matrix (wiring+(w'+w)) p q coef := by
  let F := first.val
  let G := second.val
  let line := fun z => if remain cap (subarray js p) z then some z else none
  let W := Ribbon.wire hm P line
  refine ⟨W.seq (G.seq F),(Ribbon.wire_rated _).seq (second.property.1.seq first.property.1),?_⟩
  intro v data hv i x hx
  change Layer.run (raw ((F.fs ++ G.fs) ++ (Graded.wire hm n D C P s line).fs)) v _ = _
  rw [show raw ((F.fs ++ G.fs) ++ (Graded.wire hm n D C P s line).fs) =
      raw (F.fs ++ G.fs) ++ raw (Graded.wire hm n D C P s line).fs from List.map_append,
    Layer.run_append,Graded.wire_eval]
  simp only [line]
  have hit := remain_iff (cap:=cap) (js:=js) p i x hx
  split
  · rename_i act
    obtain ⟨h,hh,j,hj,z,rfl⟩ := hit.mp act
    change Layer.run (raw (F.fs ++ G.fs)) v (subarray js p (i,⟨h,hh⟩,⟨j,hj⟩,embed cap z)) = _
    rw [show raw (F.fs ++ G.fs) = raw F.fs ++ raw G.fs from List.map_append,Layer.run_append,
      second.property.2 _ i ⟨h,hh⟩ ⟨j,hj⟩ (stage h j (data i))
        (first.property.2 v data hv i ⟨h,hh⟩ ⟨j,hj⟩), load h hh j hj]
    exact total_congr _ (fun _ _ => Lean.Grind.CommSemiring.mul_comm ..)
  · rename_i no
    refine Eq.trans (Panel.total_zero ys).symm ?_
    apply total_congr
    intro y hy
    rw [zero y hy x (fun h hh j hj z e => no (hit.mpr ⟨h,hh,j,hj,z,e⟩)), Lean.Grind.Semiring.mul_zero]

end ThinMatmul.ChainRows
