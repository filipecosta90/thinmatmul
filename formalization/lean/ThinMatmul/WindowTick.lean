import ThinMatmul.WindowBands

/-! Timing and charges of an interval, independent of its slot type and grade. -/
namespace ThinMatmul.WindowPower
universe v

structure Tick where
  lo : Nat
  hi : Nat
  τ : Nat
  charge : Nat → Bool

def Band.tick {S : Type} {A : Type v} (b : Band S A) : Tick :=
  ⟨b.lo,b.hi,b.τ,b.charge⟩

end ThinMatmul.WindowPower
