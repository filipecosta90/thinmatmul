import MeshBatch
import TiltMeshCompiler
import StraightBatch
import StraightTileCode
import RamWide

/-! A recipe is a sequence of explicit transformations on signed
circuits. The only large input to a batch is its geometric itinerary.
The same interpreter supplies the named wires used by the RAM compiler. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6000
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh
open Scale Straight WordRAM ShortListScale
variable {a b c d e f i j k n C B : ℕ} {s : Size} {ad : Filtered C}

structure Built (a b c : ℕ) extends Named a b c where
  valid : P.Correct

namespace Built
attribute [local csimp] Engine.amount_eq Engine.stretch_eq

def direct (a b c : ℕ) : Built a b c :=
  ⟨⟨Bilinear.directCode a b c,inferInstance⟩,(Bilinear.directCode_spec a b c).1⟩

def tile (w : Built d e f)
    (hd : 0 < d) (hf : 0 < f) (rowFits : i ≤ a*d) (innerFits : j ≤ b*e) (colFits : k ≤ c*f) :
    Built i j k :=
  letI : DecidableEq w.P.W := w.eq
  ⟨⟨w.P.tileCode hd hf rowFits innerFits colFits,inferInstanceAs (DecidableEq ((Bilinear.directCode a b c).W × w.P.W))⟩,
    (w.P.tileCode_spec w.valid hd hf rowFits innerFits colFits).1⟩

def batch (w : Built a b c) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (u : Itinerary s C B n d) (hn : 513 ≤ n) (hd : Φ n ≤ d) :
    Built (a*u.width .y) (b*u.width .z) (c*u.width .x) := by
  letI := w.eq
  have hp := Straight.positive w.P w.valid ha hb hc
  have valid := (Tray.together_spec w.P (Engine.circuit u hn hd) w.valid (Engine.circuit_spec u hn hd).1
    hp u.num_pos (u.width_pos .y) (u.width_pos .x)).1
  exact ⟨⟨Tray.together w.P (Engine.circuit u hn hd) hp u.num_pos (u.width_pos .y) (u.width_pos .x),
    inferInstanceAs (DecidableEq (Fin (ScanCost.cutoff w.P.products u.num) × Fin _))⟩,valid⟩

def orient (w : Built a b c) (p : [i,j,k].Perm [a,b,c]) : Built i j k :=
  letI := w.eq
  let u := w.P.orient w.valid p
  ⟨⟨u.program,u.eq⟩,u.ok⟩

end Built

inductive Script (C : ℕ) (ad : Filtered C) : ℕ → ℕ → ℕ → Type 1 where
  | direct (a b c : ℕ) : Script C (@ad) a b c
  | tile {a b c d e f i j k : ℕ} (child : Script C (@ad) d e f)
      (hd : 0 < d) (hf : 0 < f) (rowFits : i ≤ a*d) (innerFits : j ≤ b*e) (colFits : k ≤ c*f) :
      Script C (@ad) i j k
  | batch {a b c n d B : ℕ} {s : Size} (child : Script C (@ad) a b c)
      (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
      (u : Itinerary s C B n d) (allowed : ad u) (hn : 513 ≤ n) (hd : Φ n ≤ d) :
      Script C (@ad) (a*u.width .y) (b*u.width .z) (c*u.width .x)
  | orient {a b c i j k : ℕ} (child : Script C (@ad) a b c)
      (p : [i,j,k].Perm [a,b,c]) : Script C (@ad) i j k

namespace Script
def run : {a b c : ℕ} → Script C (@ad) a b c → Built a b c
  | _,_,_, .direct a b c => Built.direct a b c
  | _,_,_, .tile w hd hf rowFits innerFits colFits => w.run.tile hd hf rowFits innerFits colFits
  | _,_,_, .batch w ha hb hc u _ hn hd => w.run.batch ha hb hc u hn hd
  | _,_,_, .orient w p => w.run.orient p

def tape (w : Script C (@ad) a b c) := w.run.toNamed.tape

theorem exact (w : Script C (@ad) a b c) :
    w.run.P.Correct ∧ Tape.read w.tape = some (machine w.run.P) ∧ w.run.toNamed.emit.Fits a b c :=
  ⟨w.run.valid,w.run.toNamed.loaded,w.run.toNamed.fits⟩
end Script
end ThinMatmul.Aspect.Mesh
