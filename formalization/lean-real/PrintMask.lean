import ColumnXGrid
import PrintShort

/-! Enumerating the active wires gives a mask, including zeroes for
the unused positions of the ambient grid. -/
namespace ThinMatmul.IntegralAlgebra.ColumnX
open Initial (radius reserve width)
open SpareCopies
open Population (ell)
open SingleRun.Spare (reserved)
open IntegralLayers (exponent raw)
open Layer (Layout Support)
open WindowPower (budget)
open PackedFourier.X (stripe)
open Initial.Replay
open ChainRows (Ribbon)
set_option maxRecDepth 6000
set_option maxHeartbeats 900000
set_option cleanup.letToHave false
section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n D N b k : ℕ} {hm : 0 < m} {B S T : Type}

open PackedRestriction (Wire Dimensions wires wires_nd positions)
open PackedReserve (Within embed embed_inj wires_all)
open BodyColumns (Ready Grid hit)
open BodyColumns.Ready (Room valid)
open PackedFourier (Table)
variable {P A L R : Dimensions} {d C c : ℕ} {q : Table (K hm) P d}




def mask (cap : Within d P R) (e : B ≃ Fin b) (out : GridAddr B n D R d ↪ Fin N) (z : Fin N) :=
  (List.finRange b).any fun i => (List.finRange (reserved n D)).any fun j =>
    (wires P d).any fun t => decide (out (e.symm i,j,embed cap t) = z)

theorem mask_eq (cap : Within d P R) (e : B ≃ Fin b) (out : GridAddr B n D R d ↪ Fin N) :
    mask cap e out = keep cap out := by
  funext z
  apply Bool.eq_iff_iff.mpr
  simp only [mask,keep,List.any_eq_true,List.mem_finRange,true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨i,j,t,_,h⟩
    exact ⟨_,_,_,h⟩
  · rintro ⟨i,j,t,h⟩
    exact ⟨e i,j,t,wires_all ..,by rw [Equiv.symm_apply_apply]; exact h⟩

def lastStep (n : ℕ) (a : BodyColumns.Action.Entry hm k) (f : Fin N → Bool) :
    Ribbon hm (Fin N) (width n) :=
  ⟨[finish a f],[⟨0,1,1,by decide,fun _ => 0,fun _ => true⟩]⟩

theorem lastStep_ok (n D : ℕ) (a : BodyColumns.Action.Entry hm k) (f : Fin N → Bool) :
    Replays (lastStep n a f) (normal n D a f) :=
  ⟨rfl,by simp [lastStep,normal,RationalStop.real]⟩

end
end ThinMatmul.IntegralAlgebra.ColumnX
