import RamProbeTiles

/-! Charge the starts, packet dispatch and shared row lookup of
a concrete marginal. The packet encoder and each repair template are
the bottom-level tables in this pass. -/
namespace ThinMatmul.WordRAM.Flat.Probe
open Straight Panel
open Straight.Add ScanCircuit PacketRecovery ScanCost CyclicScans WeightedRows
variable {I J : Type} [DecidableEq I] [DecidableEq J]
    (N : Transpose.Network Int J I) (mark : I → Bool) (positive : 0 < N.cost)
    (d : ℕ)

def layer (i : ℕ) : Probe (advance N mark d i)
    (2+(ScanCircuit.keys N mark 1 8 d i).length+1) := by
  unfold advance
  exact (uniform _ _ (fun _ => (leaf _).route _ _) _).trim _

def prefixPrice (i : ℕ) :=
  ((List.range i).map fun j => (ScanCircuit.keys N mark 1 8 d j).length*N.cost).sum +
    3*i+1

def layers : (i : ℕ) → Probe (scanLayers N mark d i) (prefixPrice N mark d i)
  | 0 => leaf _
  | i+1 => by
    rw [scanLayers]
    have h := Nat.le_mul_of_pos_right (ScanCircuit.keys N mark 1 8 d i).length positive
    exact ((layers i).seq (layer N mark d i)).relax (by
      simp only [prefixPrice,List.range_succ,List.map_append,List.sum_append,List.map_cons,
        List.map_nil,List.sum_cons,List.sum_nil]
      omega)

variable {d : ℕ} (C : Coded d)

def dispatch : Probe (batchCode N mark C)
    (3+(1+(prefixPrice N mark d d+1)+(symbols d C.D).entries.length) +
      (2+(requested N.outputs.entries mark 1 8 d).length)) := by
  unfold batchCode
  exact ((((leaf _).par _).route _ _).seq
    (uniform _ _ (fun j => (leaf _).seq
      ((layers N mark positive d d).route _ _)) _)).seq
    (uniform _ _ (fun _ => (leaf _).route _ _) _)

def scansPrice (B : ℕ) := 1+
    (3+(1+(prefixPrice N mark d d+1)+(symbols d C.D).entries.length) +
      (2+(requested N.outputs.entries mark 1 8 d).length)) + (List.range (cutoff B C.w)).length + 1

def scanned (B : ℕ) : Probe (scansCode N mark C B) (scansPrice N mark C B) := by
  unfold scansCode
  exact (uniform _ _ (fun _ => (leaf _).seq (dispatch N mark positive C)) _).select _

variable {D : Type} [DecidableEq D] (α : Schedule D) (nd : α.entries.Nodup)
    (hd : 0 < d) (B : ℕ) (large : 16^8 ≤ α.size) (many : d ≤ B)

include large in
theorem digit_positive : 0 < (digitNetwork α nd Int).cost := by
  rw [digit_cost]
  omega

include large many in
theorem room : 1+scansPrice (digitNetwork α nd Int) Option.isNone (coded hd) B + 1 ≤
    40000*B*α.size^d := by
  let N := digitNetwork α nd Int
  let C := coded hd
  obtain ⟨hm,hr⟩ := option_letters α
  have gap : 16^8 * (options α).entries.countP Option.isNone ^ 1 ≤ α.size ^ 1 := by
    simpa [hr] using large
  have start : costStart N Option.isNone 1 8 d ≤ 2*(α.size^d*2) :=
    Nat.le_of_mul_le_mul_left (ScanCircuit.cost_le N Option.isNone 1 8 d
      2 (Nat.le_of_eq (digit_cost α nd)) (by decide) (by decide) hm gap) hd
  have req : (requested N.outputs.entries Option.isNone 1 8 d).length ≤ α.size^d := by
    rw [requested_size]
    change ScanCost.count (options α).entries Option.isNone 1 8 d ≤ _
    rw [←extra_count]
    exact (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 8))).trans
      (extra_bound _ large _)
  have cut : cutoff B C.w ≤ B :=
    (cutoff_le_iff C.pos).mpr (Nat.le_mul_of_pos_right _ C.pos)
  have sc : (symbols d C.D).entries.length ≤ d*(4609*8) := by
    change (symbols d C.D).size ≤ _
    rw [symbols,Schedule.size_pair,Schedule.size_fin,Schedule.size_fin]
    exact Nat.mul_le_mul_left _ (by have := C.size;omega)
  have one := hd.trans_le many
  have pow : 0 < α.size^d := Nat.pow_pos (by omega)
  have b := Nat.le_mul_of_pos_right B pow
  have a := Nat.le_mul_of_pos_left (α.size^d) one
  change 1+scansPrice N Option.isNone C B + 1 ≤ _
  rw [scansPrice,List.length_range,prefixPrice,mul_assoc 40000]
  unfold costStart at start
  omega

def digit (large : 16^8 ≤ α.size) (many : d ≤ B) :
    Probe (digitCode α nd hd B) (40000*B*α.size^d) := by
  unfold digitCode
  exact (((leaf _).seq (scanned _ _ (digit_positive α nd large) (coded hd) B)).trim _).relax
    (room α nd hd B large many)

end ThinMatmul.WordRAM.Flat.Probe
