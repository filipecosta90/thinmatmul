import RawPacket
import RawEncoder
import RawPeel
import RawScanSize
import RawBaseInputs

/-! A common allowance for the prefix, its query lists, and
the erasure code. The adder is materialized once per scale. -/
set_option autoImplicit false
set_option maxHeartbeats 490000
set_option cleanup.letToHave false
namespace ThinMatmul.RawPort
open Cascade.Compile (Poly)
open Std PlainPacket GroupedRect
universe u v
variable {A : Type v} [Lean.Grind.CommRing A] [LE A] [LT A] [LawfulOrderLT A] [Std.IsLinearOrder A]
    [Lean.Grind.OrderedRing A] [DecidableLE A] {γ R : A} {t M : ℕ} {K : Type u} [Lean.Grind.CommRing K]

def common (M : ℕ) := M + M*M + (M+1)*128 + (Repair.price M + Repair.planPrice M) + Repair.encoderPrice M

theorem common_poly {f : ℕ → ℕ} (p : Poly f) : Poly (fun i => common (f i)) :=
  ((((p.add (p.mul p)).add ((p.add (Poly.constant 1)).mul (Poly.constant 128))).add
    ((Repair.price_poly p).add (Repair.planPrice_poly p))).add (Repair.encoderPrice_poly p))

theorem common_le (M : ℕ) : M ≤ common M ∧ M*M ≤ common M ∧ (M+1)*128 ≤ common M ∧
    (Repair.price M + Repair.planPrice M) ≤ common M ∧ Repair.encoderPrice M ≤ common M := by
  unfold common
  omega

def coded (ok : K → Prop) (pos : 0 < γ) (hγ : γ ≤ R) (hd : 0 < t)
    (up : 2 ≤ M) (bound : 2304*t ≤ M) :
    let c := Computed.construct ok pos hγ hd
    Spec c.1 c.2 (common M) := by
  obtain ⟨le,sq,_,read,write⟩ := common_le M
  obtain ⟨ec,ns,w,_⟩ := Repair.packet_bounds ok pos hγ hd up bound
  have small : t ≤ M := by omega
  exact ⟨Repair.Encoder.reprice _ (Repair.encoder ok pos hγ hd up bound) write,
    ec.trans le,ns.trans sq,w.trans le,small.trans le,fun good =>
      (Repair.paidDecoder ok pos hγ hd up bound good).widen read⟩

end ThinMatmul.RawPort
