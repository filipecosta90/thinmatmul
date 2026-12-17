import StraightSourceDebitBank
import StraightSourceDebitRepair

/-! Each encoded array, scan and decoded output row uses compact
register blocks. This includes both signs of the cutoff test. -/
set_option autoImplicit false
set_option maxHeartbeats 175000
set_option maxRecDepth 4000
namespace ThinMatmul.SourceDebit
open Addressed Lean.Grind Std Transpose ScanCircuit WeightedScan GroupedRect
open BoundedBank (Allowed)
open PacketRecovery (Symbol)
universe w v
variable {K : Type w} [CommRing K] {ok : K → Prop} {U I J : Type} (A : Safe ok U)
variable [DecidableEq I] [DecidableEq J] {F : Type v} [CommRing F] [LE F] [DecidableLE F]
  {γ R : F} {d B : Nat} (N : Network K J I) (s : I → F)

section
variable (d : Nat) (X : (U → K) → List J → K) (ins : ∀ w, A.Has (fun x => X x w))
  (safe : Allowed ok N.gates)

theorem layers (k : Nat) (start : ready A) (h : compact N) :
    ready (A.scan_layers N s d X ins safe k).dest := by
  induction k with
  | zero => rw [Safe.scan_layers]; exact start
  | succ k ih =>
    rw [Safe.scan_layers]
    apply calls
    · exact ih
    exact h

theorem scan (i : Nat) (start : ready A) (h : compact N) :
    ready (A.scan N s d X ins safe i).dest := by
  unfold Safe.scan
  dsimp only
  apply layers _ _ _ _ _ _ _ _ start h

end

variable (c : Code K γ R d) (safe : Allowed ok N.gates) (dec : Decoders ok c)
  (small : ∀ good, compact (dec good).val)

omit [DecidableLE F] in
theorem unpack (good : Nat → Bool)
    (Y : (U → K) → Symbol d c.D → K) (input : ∀ i, A.Has (fun x => Y x i))
    (start : ready A) (h : ∀ g, compact (dec g).1) :
    ready (A.decoder c dec good Y input).dest := by
  exact call A (dec good).1 Y input (dec good).2.1 start (h good)

include small

theorem packet (X : (U → K) → Fin c.w → List J → K)
    (ins : ∀ j w, A.Has (fun x => X x j w)) (start : ready A) (h : compact N) :
    ready (A.packet N s c safe dec X ins).dest := by
  unfold Safe.packet
  dsimp only
  apply repeated
  · apply repeated
    · apply repeated _ _ _ _ _ start
      intro i hi V av v
      apply adder _ _ _ _ v
    intro i hi V av v
    apply scan _ _ _ _ _ _ _ _ v h
  intro i hi V av v
  apply unpack _ _ _ _ _ _ v small

attribute [local instance] Semiring.natCast
variable (X : (U → K) → Fin B → List J → K) (ins : ∀ i w, A.Has (fun x => X x i w))

theorem batches (start : ready A) (h : compact N) :
    ready (A.batches N s c safe dec X ins).dest := by
  unfold Safe.batches
  dsimp only
  apply repeated _ _ _ _ _ start
  intro i hi V av v
  dsimp only
  exact packet V N s c safe dec small (fun x => PacketRecovery.block (X x) i) _ v h

theorem cutoff (start : ready A) (h : compact N) :
    ready (A.cutoff_scan N s c safe dec X ins).dest := by
  unfold Safe.cutoff_scan
  split
  · apply kept
    · rw [Cutoff.cost,ite_eq_left (by assumption)]
    apply calls _ _ _ _ _ safe start h
  · have r := batches A N (Cutoff.score s γ true) c safe dec small X ins start h
    generalize A.batches N (Cutoff.score s γ true) c safe dec X ins = v at r ⊢
    apply kept
    · rw [Cutoff.cost,ite_eq_right (by assumption)]
    exact batches v.dest N (Cutoff.score s γ false) c safe dec small X
      (fun i w => v.saves _ (ins i w)) r h

end ThinMatmul.SourceDebit
