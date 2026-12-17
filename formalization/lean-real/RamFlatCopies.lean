import RamFlatRepeat

/-! All twelve parallel replication sites in a grouped frame:
three projections, three listing decoders, the extra first-grid
axis, two vector axes, and three copies of the panel maps. -/
namespace ThinMatmul.WordRAM.Flat
open Straight Panel
open FiniteFormula (grid)
open ScanCost (cutoff cutoff_le_iff)
variable {I x y k r e u v a b c : ℕ}
set_option exponentiation.threshold 262144

theorem Listing.gates {I O : Type} [DecidableEq O] (L : Listing I O) :
    L.lower.gates.length ≤ L.size := by
  rw [← L.compiled]
  exact L.process_ok.2.1.trans (Nat.le_add_right ..)

namespace Frame
variable (L : Frame I x y k r e u v) (P : MM a b c) [DecidableEq P.W]
    (hp : 0 < P.products) (hi : 0<I) (hx : 0<x) (hk : 0<k) (hu : 0<u) (hv : 0<v)

/-- Reserve q output probes per replication site in addition to
building every gate list. -/
def repeatCost (q : ℕ) :=
  let T := arrange P hp hi
  let h := span_spec hu hv
  let C := panelCode h.2.1 h.2.2.1 h.1
  let F := L.plan P T hx hk hu hv
  let s := Schedule.fin (F.tasks (span u v)).length
  let z := Schedule.fin (cutoff P.products I)
  Repeat.cost P.x (grid x y) q +
  Repeat.cost P.y (grid y k) q +
  Repeat.cost P.z (grid x k) q +
  Repeat.cost L.first.lower z q +
  Repeat.cost L.right.lower z q +
  Repeat.cost L.decode.lower z q +
  Repeat.cost (Tray.project P.x x y) (grid u v) q +
  Repeat.cost (L.next P T) (Schedule.fin v) q +
  Repeat.cost (L.out P T hx hk) (Schedule.fin u) q +
  Repeat.cost C.x s q +
  Repeat.cost C.y s q +
  Repeat.cost C.z s q

def repLimit (n q : ℕ) := 72*(100000000000*n^3+q+1)^3

set_option maxHeartbeats 350000 in
theorem repeat_bound (q : ℕ) :
    L.repeatCost P hp hi hx hk hu hv q ≤ repLimit (L.localScale P) q := by
  let n := L.localScale P
  let Z := 100000000000*n^3+q
  let T := arrange P hp hi
  let F := L.plan P T hx hk hu hv
  let w := span_spec hu hv
  let C := panelCode w.2.1 w.2.2.1 w.1
  have npos : 1 ≤ n := by unfold n localScale;omega
  have le : n ≤ n^3 := Nat.le_self_pow (by decide) _
  have sqle := Nat.pow_le_pow_right npos (by decide : 2 ≤ 3)
  have height : n ≤ Z := by unfold Z;omega
  have qle : q ≤ Z := Nat.le_add_left ..
  have pw : P.work ≤ n := by unfold n localScale;omega
  have px : P.x.gates.length ≤ n := by unfold Bilinear.work at pw;omega
  have py : P.y.gates.length ≤ n := by unfold Bilinear.work at pw;omega
  have pz : P.z.gates.length ≤ n := by unfold Bilinear.work at pw;omega
  have pf : L.first.lower.gates.length ≤ n :=
    L.first.gates.trans (by unfold n localScale size;omega)
  have pr : L.right.lower.gates.length ≤ n :=
    L.right.gates.trans (by unfold n localScale size;omega)
  have po : L.decode.lower.gates.length ≤ n :=
    L.decode.gates.trans (by unfold n localScale size;omega)
  have cut : cutoff P.products I ≤ n := (cutoff_le_iff hi).mpr
    ((show P.products ≤ n by unfold Bilinear.work at pw;omega).trans (Nat.le_mul_of_pos_right _ hi))
  have ux : u ≤ n := by unfold n localScale size;omega
  have vx : v ≤ n := by unfold n localScale size;omega
  have xx : x ≤ n := by unfold n localScale size;omega
  have yy : y ≤ n := by unfold n localScale size;omega
  have kk : k ≤ n := by unfold n localScale size;omega
  have p2 {i j : ℕ} (a : i ≤ n) (b : j ≤ n) : i*j ≤ n^2 := by rw [sq];exact Nat.mul_le_mul a b
  have p3 {i j k : ℕ} (a : i ≤ n) (b : j ≤ n) (c : k ≤ n) : i*j*k ≤ n^3 := by
    rw [pow_succ];exact Nat.mul_le_mul (p2 a b) c
  have grid1 := p2 xx yy
  have grid2 := p2 yy kk
  have grid3 := p2 xx kk
  have grid4 := p2 ux vx
  have xc := p3 xx yy px
  have yc := p3 yy kk py
  have zc := p3 xx kk pz
  have rc := p2 cut pr
  have oc := p2 cut po
  have gt : (F.tasks (span u v)).length ≤ Z := by
    apply (Routes.groups F w.1).trans
    apply le_trans _ ((L.table_size P hp hi hx hk hu hv).trans
      (show 5*n^3 ≤ Z by unfold Z;omega))
    exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have cw : C.work ≤ Z := by
    apply (panelCode_spec w.2.1 w.2.2.1 w.1).2.2.trans
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left _ (grid4.trans sqle)).trans (Nat.le_add_right ..)
  unfold Bilinear.work at cw
  let price := 6*(Z+1)^3
  have equal : repLimit n q = price+price+price+price+price+price+price+price+price+price+price+price :=
    by unfold repLimit price Z;ring
  have lift {i : ℕ} (h : i ≤ n^2) : i ≤ Z := h.trans (sqle.trans (by unfold Z;omega))
  have xG : (Tray.project P.x x y).gates.length ≤ Z := by
    rw [Tray.project,Straight.Add.route_size,Straight.Add.par_size,size_grid]
    exact xc.trans (by unfold Z;omega)
  have yG : (L.next P T).gates.length ≤ Z := by
    rw [next,Straight.Add.seq_size,Tray.project,Straight.Add.route_size,Straight.Add.route_size,
      Straight.Add.par_size,Straight.Add.par_size,size_grid,Schedule.size_fin]
    exact (Nat.add_le_add yc rc).trans (by unfold Z;omega)
  have zG : (L.out P T hx hk).gates.length ≤ Z := by
    rw [out,Tray.outgoing,Straight.Add.seq_size,Straight.Add.route_size,Straight.Add.par_size,
      Straight.Add.par_size,size_grid,Schedule.size_fin]
    exact (Nat.add_le_add oc zc).trans (by unfold Z;omega)
  have gridOK (i j : ℕ) (h : i*j ≤ n^2) : (grid i j).size ≤ Z :=
    (size_grid i j).le.trans (lift h)
  have finOK (i : ℕ) (h : i ≤ Z) : (Schedule.fin i).size ≤ Z := (Schedule.size_fin _).le.trans h
  have pX : C.x.gates.length ≤ Z := by omega
  have pY : C.y.gates.length ≤ Z := by omega
  have pZ : C.z.gates.length ≤ Z := by omega
  rw [equal,repeatCost]
  refine Nat.add_le_add ?_ (Repeat.cost_bound _ _ (finOK _ gt) pZ qle)
  refine Nat.add_le_add ?_ (Repeat.cost_bound _ _ (finOK _ gt) pY qle)
  refine Nat.add_le_add ?_ (Repeat.cost_bound _ _ (finOK _ gt) pX qle)
  refine Nat.add_le_add ?_ (Repeat.cost_bound _ _ (finOK _ (ux.trans height)) zG qle)
  refine Nat.add_le_add ?_ (Repeat.cost_bound _ _ (finOK _ (vx.trans height)) yG qle)
  refine Nat.add_le_add ?_ (Repeat.cost_bound _ _ (gridOK _ _ grid4) xG qle)
  refine Nat.add_le_add ?_ (Repeat.cost_bound _ _ (finOK _ (cut.trans height)) (po.trans height) qle)
  refine Nat.add_le_add ?_ (Repeat.cost_bound _ _ (finOK _ (cut.trans height)) (pr.trans height) qle)
  refine Nat.add_le_add ?_ (Repeat.cost_bound _ _ (finOK _ (cut.trans height)) (pf.trans height) qle)
  refine Nat.add_le_add ?_ (Repeat.cost_bound _ _ (gridOK _ _ grid3) (pz.trans height) qle)
  exact Nat.add_le_add (Repeat.cost_bound _ _ (gridOK _ _ grid1) (px.trans height) qle)
    (Repeat.cost_bound _ _ (gridOK _ _ grid2) (py.trans height) qle)

end Frame
end ThinMatmul.WordRAM.Flat

namespace ThinMatmul.WordRAM.Flat.Archive
open Straight
set_option exponentiation.threshold 262144

def copies {a b c d : ℕ} (q : ℕ) : Archive a b c d → ℕ
  | .start .. => 0
  | .step prev L hi hx hk hu hv _ _ =>
    let p := replay prev
    letI := p.eq
    copies q prev + if hp : 0 < p.P.products then L.repeatCost p.P hp hi hx hk hu hv q else 0

def allotment (q d s : ℕ) := Frame.repLimit (envelope d s + s + 1) q

theorem more {s t q : ℕ} (le : s ≤ t) : Frame.repLimit s q ≤ Frame.repLimit t q := by
  unfold Frame.repLimit;gcongr

theorem copies_bound {a b c d : ℕ} (q : ℕ) (s : Script a b c d) :
    copies q (extract s) ≤ d * allotment q d (extract s).size := by
  induction s with
  | vector => simp [extract,copies]
  | @stage a b c d N M I x y k r e u v prev F B ok left right out hi hx hk hu hv rows inner ha hb hc ih =>
    rw [extract,copies,replay_exact]
    have hp := positive prev.emit.P prev.emit.ok ha hb hc
    rw [dite_eq_left (show 0 < (named prev.emit).P.products from hp),Nat.succ_mul,size]
    have small : (extract prev).size ≤ N+M+(frame F B).size+(extract prev).size := Nat.le_add_left ..
    have big := envelope_next d small
    apply Nat.add_le_add
    · exact ih.trans (Nat.mul_le_mul_left _ (more
        (Nat.add_le_add_right (Nat.add_le_add big small) _)))
    · let _ : DecidableEq (named prev.emit).P.W := (named prev.emit).eq
      apply ((frame F B).repeat_bound (named prev.emit).P hp hi hx hk hu hv q).trans
      exact more (Nat.add_le_add_right (Nat.add_le_add ((expanded prev).trans big) (by omega)) _)

end ThinMatmul.WordRAM.Flat.Archive
