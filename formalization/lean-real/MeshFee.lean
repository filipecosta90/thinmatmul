import MeshReaderTotal
import MeshLayout
import MeshEmit

/-! Charge every stage of one simultaneous construction. The square
allows a full scan of the records at each charged request. The separate
enumeration factor in Script.fee applies also to rejected itineraries. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5700
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh
open Scale ShortListScale
open Cascade.Compile (Poly)
variable {C : ℕ} {ad : Filtered C}

namespace Trace
attribute [local csimp] Engine.amount_eq Engine.stretch_eq
def charge {z : Size} {A n d : ℕ}
    (u : Itinerary z C A n d) (hn : 513≤n) (hd : Φ n ≤ d) :=
  (1 + layoutFee u hn hd + digitFee u hn hd + spectral u hn hd +
     pageBits u hn hd + stations u hn hd + jointFee u hn hd + emitFee u hn hd)^2

theorem charge_poly :
    ∃ k : ℕ, ∀ {z : Size} {C A n d : ℕ} (u : Itinerary z C A n d)
      (hn : 513 ≤ n) (hd : Φ n ≤ d),
      charge u hn hd + (n*d+2)^24 ≤ (fuel C n d + 2)^k := by
  obtain ⟨l,lay⟩ := layoutFee_poly
  obtain ⟨s,split⟩ := digitFee_poly
  obtain ⟨h,fourier⟩ := spectral_poly
  obtain ⟨t,table⟩ := stations_poly
  obtain ⟨b,bez⟩ := jointFee_poly
  obtain ⟨e,emit⟩ := emitFee_poly
  have x := Poly.linear
  have y := x.add (Poly.constant 2)
  have p := (((Poly.constant 1).add (y.power l)).add (y.power s)).add (y.power h)
  have v := (((p.add (x.mul page_poly)).add (y.power t)).add (y.power b)).add (y.power e)
  obtain ⟨k,total⟩ := (v.power 2).add (((x.mul x).add (Poly.constant 2)).power 24)
  refine ⟨k,?_⟩
  intro z C A n d u hn hd
  let r := room u hn hd
  have l₁ := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (lay u hn hd) 1)
    (split u hn hd)) (fourier u hn hd)
  have l₂ := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add l₁
    (pageBits_le u hn hd)) (table u hn hd)) (bez u hn hd)) (emit u hn hd)
  have ar := Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul r.n_le r.d_le) 2) 24
  exact (Nat.add_le_add (Nat.pow_le_pow_left l₂ 2) ar).trans (total _)

end Trace

def Measured (M : Meter C ad) : Prop :=
  ∀ {z : Size} {A n d : ℕ} (u : Itinerary z C A n d)
    (ok : ad u) (hn : 513 ≤ n) (hd : Φ n ≤ d),
    M.localBill u ok hn hd = Trace.charge u hn hd

def instrument (ad : Filtered C) (k : ℕ)
    (h : ∀ {z : Size} {A n d : ℕ} (u : Itinerary z C A n d)
      (hn : 513 ≤ n) (hd : Φ n ≤ d),
      Trace.charge u hn hd + (n*d+2)^24 ≤ (fuel C n d+2)^k) : Meter C ad :=
  ⟨k,fun u _ hn hd => Trace.charge u hn hd,fun u _ hn hd => h u hn hd⟩

theorem billing (ad : Filtered C) : ∃ M : Meter C ad, Measured M := by
  obtain ⟨k,h⟩ := Trace.charge_poly
  exact ⟨instrument ad k (fun u hn hd => h u hn hd),fun _ _ _ _ => rfl⟩

end ThinMatmul.Aspect.Mesh
