import MeshReplayRun
import MeshResult

/-! A finite input for the actual charged circuit. Each serialized page
contains the clearing exponent and modulus in addition to the addresses,
rows and integer coordinates. The price allows a scan for each bit. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6300
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh.Trace.Replay
open Scale SmoothOrders IntegralPlain ShortListScale
variable {n d C A r I x y k : ℕ} {z : Size}

def Page.bits (t : Page r) := t.rows.size + (t.modulus.log2+2) + (t.exponent.log2+2)

def imageBits (l : List (Page r)) := (l.map Page.bits).sum

def scans (l : List (Page r)) := imageBits l + imageBits l * imageBits l

theorem writes_pos (v : Connections I x y k r) (hr : 0 < r) :
    1 ≤ writeBits (assignments v.X v.Y v.Z v.port) := by
  have len : 0 < (assignments v.X v.Y v.Z v.port).length := by
    simp only [assignments,List.length_append,List.length_map,List.length_finRange]
    omega
  generalize assignments v.X v.Y v.Z v.port = l at *
  cases l with
  | nil => simp at len
  | cons i l => simp only [writeBits,List.map_cons,List.sum_cons]; omega

theorem scan_reserve (N : ℕ) : 1+(N+2)+(N+2) ≤ scanPrice N := by
  apply le_trans _ (Nat.le_mul_of_pos_left _ (show 0<cells N by unfold cells;positivity))
  nlinarith

variable (u : Itinerary z C A n d) (hn : 513≤n) (hd : Φ n≤d)
attribute [local csimp] Engine.amount_eq Engine.stretch_eq

theorem write_bound (i : choices n) :
    (write u hn hd i).bits ≤ (plate u hn hd i).size * scanPrice (fuel C n d) := by
  let a := Engine.scripts u hn hd i
  let v : Connections u.num (u.width .y) (u.width .z) (u.width .x) (resources C n d) :=
    ⟨a.lx,a.ly,a.lz,a.ports⟩
  have hw : 1 ≤ writeBits (plate u hn hd i).writes :=
    writes_pos v (JointTable.resource_pos C n d)
  have h : 0 < (plate u hn hd i).size := by unfold Table.size;omega
  have hm := (Nat.log2_le_self _).trans ((room u hn hd).selected u i).2
  have he := (Nat.log2_le_self _).trans
    ((JointTable.degree_cap u hn (Engine.scripts u hn hd) i).trans (room u hn hd).exp_le)
  apply le_trans _ (Nat.mul_le_mul_left _ (scan_reserve (fuel C n d)))
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one]
  exact Nat.add_le_add (Nat.add_le_add le_rfl
    ((Nat.add_le_add_right hm 2).trans (Nat.le_mul_of_pos_left _ h)))
    ((Nat.add_le_add_right he 2).trans (Nat.le_mul_of_pos_left _ h))

theorem bytes :
    imageBits (pages u hn hd) ≤ pageBits u hn hd * scanPrice (fuel C n d) := by
  unfold imageBits pages pageBits
  induction indices n with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons,List.sum_cons,Nat.add_mul]
    exact Nat.add_le_add (write_bound u hn hd i) ih

theorem price : scans (pages u hn hd) ≤ Trace.charge u hn hd := by
  have b : imageBits (pages u hn hd) ≤ spectral u hn hd :=
    (bytes u hn hd).trans (Nat.le_add_left ..)
  unfold scans
  apply le_trans (b := (1+spectral u hn hd)^2)
  · nlinarith
  exact Nat.pow_le_pow_left (by omega) 2

variable (T : Tariff) (paid : Measured T)

include paid in
theorem funded (w : Itinerary z 150001 A n d) (ok : Issued w)
    (big : 513≤n) (many : Φ n≤d) :
    engine w big many = Engine.circuit w big many ∧
    scans (pages w big many) ≤ T.localBill w ok big many := by
  rw [paid w ok big many]
  exact ⟨collected w big many,price w big many⟩

end ThinMatmul.Aspect.Mesh.Trace.Replay
