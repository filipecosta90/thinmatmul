import TiltMeshWalk
import TiltMeshUnroll
import TiltMeshRoots

/-! The root rows, route, terminal projection and gate list at one order. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5300
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Scale
open SmoothOrders SingleRun IntegralPlain IntegralList GroupedCopies ShortListScale
open Population (ell ell_lower ell_pos)
open GroupedRect.Combine (Batch)
namespace Engine
variable {n I x y k C d : ℕ} {gs : Lists}
local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

open IntegralAlgebra ChainRows
open MultiTensor (Restriction Rank diag)
open MultiState (Leg Config)
open PackedBranch (config)
open PackedFourier (initial terminal)
open Population (r)
open OuterBlocks (simultaneous)
open Loan (trace roll)
open scoped ThinMatmul.ChainRows.MoverEq

attribute [local csimp] Runtime.updates refund_eq withdraw_eq balance_eq
  seed_eq capital_eq index_eq amount_eq stretch_eq

variable {s : Size} {A m p H : ℕ}

private theorem axis_sizes {q : MultiState.Shape} {B : ℕ}
    (h : GroupSize.Exact q) (pos : 0 < q.x ∧ 0 < q.y ∧ 0 < q.z)
    (cap : q.need ≤ B) :
    q.x ≤ B ∧ q.y ≤ B ∧ q.z ≤ B := by
  cases q with
  | mk x y z side =>
    cases side <;> simp only [GroupSize.Exact,MultiState.Shape.need] at * <;> omega

def dataSpace {m : ℕ} (hm : 0 < m) (r : ℕ) : Arrays (K hm) :=
  ⟨Fin r,Fin r,Fin r,Schedule.fin r,Schedule.fin r,Schedule.fin r,
    List.nodup_finRange _,List.nodup_finRange _,List.nodup_finRange _,1,false⟩

theorem dataSpace_eq : @arena = @dataSpace := rfl
attribute [local csimp] dataSpace_eq

local instance dec₁ {m r : ℕ} {hm : 0 < m} : DecidableEq (arena hm r).X := inferInstanceAs (DecidableEq (Fin r))
local instance dec₂ {m r : ℕ} {hm : 0 < m} : DecidableEq (arena hm r).Y := inferInstanceAs (DecidableEq (Fin r))
local instance dec₃ {m r : ℕ} {hm : 0 < m} : DecidableEq (arena hm r).Z := inferInstanceAs (DecidableEq (Fin r))

variable (u : Itinerary s C A n d)
set_option maxRecDepth 6400
set_option maxHeartbeats 2400000
def sheet (hn : 513 ≤ n) (hd : Φ n ≤ d)
    {w : needed n (trace u.ts) → ℕ}
    (R : Reserved n H (lengthAt n (trace u.ts)) p m w) (small : m ≤ 2^commonBits n)
    (supply : Handles R d (BodyColumns.width d) (arena R.1 (resources C n d))) :
    Layers R.1 u.num (u.width .y) (u.width .z) (u.width .x) (resources C n d)
      (BodyColumns.width d) (n^29) (resources C n d * expense d^5) (expense d) := by
  let a := resources C n d
  have bits := small.trans (Nat.pow_le_pow_right (by decide) ((Initial.common_bits hn).trans
    (Nat.pow_le_pow_right (by omega) (by decide : 4 ≤ 29))))
  let arr := arena R.1 a
  let O := config (seed C n d) (capital C d) u.F
  let D := config u.num (roll n (capital C d) u.ts) u.G
  have unit := BudgetTransfer.Packed.nonzero R.1
  have pos : GroupSize.Positive O :=
    GroupSize.positive ((u.route.play (by omega) u.admissible (padded_group R) (seed C n d) (capital C d) (Recover.Direct.reader R.1)).thenDo (terminal D (K:=K R.1) le_rfl le_rfl le_rfl le_rfl u.live)) unit u.num_pos (u.width_pos .y) (u.width_pos .z) (u.width_pos .x)
  have fit : ∀ i, (O.factors i).need ≤ (root R).n := fun i => (u.cap i).trans (root_le R)
  have ax := fun i => axis_sizes (u.regular i) (pos.live i) (fit i)
  have terms : (initial O (fun _ => root R) fit).terms = a := by
    rw [show (initial O (fun _ => root R) fit).terms = _ from PackedFourier.initial_terms O (fun _ => root R) fit]
    change seed C n d * 2^(C*d) * 2^(C*d) * 2^(C*d) * (capacity n)^(2*d) =
      seed C n d * (2^(C*d))^3 * (capacity n)^(2*d)
    ring
  have eq : (O.wires (fun _ => capacity n)).length = a := terms
  let l := O.wires (fun _ => capacity n)
  let wire : Ports 1 l (Fin a) := put l (Schedule.fin a) (List.nodup_finRange _) (by
    rw [Schedule.size_fin,one_mul]
    exact eq.le)
  let i : arr.Placed (diag (K R.1) l) := ⟨wire,wire,wire⟩
  have le := GroupSize.sizes (initial O (fun _ => root R) fit).formula unit u.regular pos
  let j := Arrays.allocate arr (O.tensor (K R.1)) (by
    change 1 * (GroupSize.xs O).length ≤ (Schedule.fin a).size ∧
      1 * (GroupSize.ys O).length ≤ (Schedule.fin a).size ∧
      1 * (GroupSize.zs O).length ≤ (Schedule.fin a).size
    simp only [one_mul,Schedule.size_fin]
    exact ⟨le.1.trans terms.le,le.2.1.trans terms.le,le.2.2.trans terms.le⟩)
  let start := rootRun (d:=d) R O fit ax arr rfl rfl i j (Itinerary.cap_le hn hd) bits
  let mid := walk R arr u.admissible hn (u.jobs_fit hn hd)
    u.num_pos (u.width_pos .y) (u.width_pos .z) (u.width_pos .x)
    supply u.route u.regular (fun l h => h) (seed C n d) (capital C d) ⟨(terminal D (K:=K R.1) le_rfl le_rfl le_rfl le_rfl u.live)⟩ j
  let last := Arrays.endRun (n:=n) (d:=d) (C:=7)
    (P:=BodyColumns.width d) (Q:=BodyColumns.width d) (B:=n^29)
    D le_rfl le_rfl le_rfl le_rfl u.live mid.1
  have costs := u.cost hn hd a
  let rows := (start.1.seq mid.2.1).seq last.2.1
  let addr := fun p : Fin a => wire (0,⟨l.get (Fin.cast eq.symm p),List.get_mem ..⟩)
  refine {
    X := Fin a, Y := Fin a, Z := Fin a
    sx := Schedule.fin a, sy := Schedule.fin a, sz := Schedule.fin a
    nx := List.nodup_finRange _, ny := List.nodup_finRange _, nz := List.nodup_finRange _
    ax := rows.x.fs, ay := rows.y.fs, az := rows.z.fs
    lx := fun i => atPort last.1.x (0 : Fin 1) i ((GroupedRect.Combine.blocks _ _ _).covers _)
    ly := fun i => atPort last.1.y (0 : Fin 1) i ((GroupedRect.Combine.blocks _ _ _).covers _)
    lz := fun i => atPort last.1.z (0 : Fin 1) i ((GroupedRect.Combine.blocks _ _ _).covers _)
    ports := fun p => (addr p,addr p,addr p)
    valid := ?_, bx := ?_, by' := ?_, bz := ?_
    power := ?_, wx := ?_, wy := ?_, wz := ?_ }
  all_goals
    let ok := unroll (((initial O (fun _ => root R) fit).restrict (u.route.play (by omega) u.admissible (padded_group R) (seed C n d) (capital C d) (Recover.Direct.reader R.1))).restrict (terminal D (K:=K R.1) le_rfl le_rfl le_rfl le_rfl u.live)) terms l rfl
      ((start.1.seq mid.2.1).seq last.2.1)
      ((start.2.seq mid.2.2).seq last.2.2) costs.1 costs.2
  · exact ok.valid
  · exact ok.bx
  · exact ok.by'
  · exact ok.bz
  · exact ok.power
  · exact ok.wx
  · exact ok.wy
  · exact ok.wz

end Engine
end ThinMatmul.Aspect.Scale
