import RamProbeScan

/-! Compilation passes for the recursive sparse code. A single
repair uses its list of known terms via the explicit summing pass. -/
namespace ThinMatmul.WordRAM.Flat.Probe
open Straight Straight.Add
open PacketPeeling RecursivePacket PacketRecovery ScanCost
variable {I O : Type} {w d : ℕ}

def encoder : {I : Type} → (c : Adder O I) → Probe (Straight.Add.encode c) (c.cost+1)
  | _, .finish _ => leaf _
  | _, .step i j t => by
    rw [Straight.Add.encode]
    exact ((leaf _).seq (encoder t)).relax (by simp only [Adder.cost];omega)

variable [DecidableEq I] [DecidableEq O]

def repair (g : Repair I O) : Probe (patch g) 4 := by
  unfold patch
  exact ((leaf _).pair (diff true (leaf _) ((summing g.sources).route _ _))).select _

def repairs : (l : List (Repair I O)) → Probe (peel l) (4*work l+1)
  | [] => leaf _
  | g::l => by
    rw [Straight.Add.peel]
    exact ((repair g).seq (repairs l)).relax
      (by simp only [PacketPeeling.work,List.map_cons,List.sum_cons];omega)

theorem nonzero : {w : ℕ} → (p : Plan w) → 0 < w
  | _, .one => by decide
  | _, .join _ p _ => Nat.mul_pos (by decide) (nonzero p)

def fix : {w : ℕ} → (p : Plan w) → Probe (fixPacket p) (4*p.cost + 3*w)
  | _, .one => (leaf _).relax (by decide)
  | _, .join y p x => by
    rw [fixPacket]
    have := nonzero p
    exact (((leaf _).pair (((repairs y).route _ _).seq (fix p))).seq (repairs x)).relax
      (by rw [Plan.cost];omega)

def actual (hd : 0<d) (g : ℕ → Bool) :
    Probe ((coded hd).readBack g) (1+(4*((coded hd).readBack g).gates.length + 3*(coded hd).w)) := by
  unfold coded
  dsimp only
  refine Probe.seq (leaf _) ?_
  erw [seq_size,load_size,zero_add,fix_size]
  exact fix _

def encoded (hd : 0<d) :
    Probe (Straight.Add.encode (coded hd).E) (96*d+1) :=
  (encoder _).relax (Nat.succ_le_succ (coded hd).cost)

def decode {hd : 0<d} (g : ℕ → Bool)
    (good : cutoff (1*d) (2*8) ≤ (List.range d).countP g) :
    Probe ((coded hd).readBack g) (388*d+1) :=
  (actual hd g).relax (by
    have h := (coded hd).smallRun g good
    have small := (coded hd).small
    omega)

end ThinMatmul.WordRAM.Flat.Probe
