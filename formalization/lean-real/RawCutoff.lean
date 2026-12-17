import RawBatch

/-! A singleton goes straight through the network. All other words
require at most two packet runs and one sign test. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 5000
namespace ThinMatmul.RawPort
open Addressed Lean.Grind Std Transpose ScanCircuit WeightedScan GroupedRect
open BoundedBank (Allowed)
open PacketRecovery (Symbol symbols decode batchCost positions Position block batch_lt)
universe w v
variable {K : Type w} [Lean.Grind.CommRing K] {ok : K → Prop} {U I J : Type} (A : Safe ok U)
variable [DecidableEq I] [DecidableEq J] {F : Type v} [Lean.Grind.CommRing F] [LE F] [DecidableLE F]
  {γ R : F} {d B : Nat} (N : Network K J I) (s : I → F) {p M : ℕ}

variable (c : Code K γ R d) (safe : Allowed ok N.gates) (dec : Decoders ok c)

open ScanCost WeightedRows
attribute [local instance] Lean.Grind.Semiring.natCast
variable (X : (U → K) → Fin B → List J → K) (ins : ∀ i w, A.Has (fun x => X x i w))


def cutoffFee (M : ℕ) := (blockFee M+(M+1))+batchesFee M+batchesFee M+(M+8)

def runBoth {k : ℕ} (Y : (U → K) → Fin B → List I → K)
    (b : A.Builds k (fun D => ∀ i w, D.Has (fun x => Y x i w))) (p M : ℕ) :=
  Built b p M × (∀ i w, Read (b.result i w).val (p+M))

def budgetChange {j k : ℕ} {A : Safe ok U} {Y : (U → K) → Fin B → List I → K}
    (h : j = k) (b : A.Builds j (fun D => ∀ i w, D.Has (fun x => Y x i w)))
    (e : A.Builds j (fun D => ∀ i w, D.Has (fun x => Y x i w)) =
      A.Builds k (fun D => ∀ i w, D.Has (fun x => Y x i w)))
    (v : runBoth A Y b p M) : runBoth A Y (e.mp b) p M := by subst k;exact v

def cutoffScan (bank : State A p) (get : ∀ i w, Read (ins i w).val p)
    (g : RawCode N M)
    (sz : ∀ b, ∀ j < d, (WeightedScan.keys N (Cutoff.score s γ b) d j).length ≤ M)
    (lo : (positions N.inputs.entries d).entries.length ≤ M)
    (hi : ∀ b, (requested (Cutoff.score s γ b) N.outputs.entries γ d).length ≤ M)
    (spec : Spec c dec M) (room : B ≤ M) :
    runBoth A (fun x => Cutoff.evaluate s γ N c (X x))
      (A.cutoff_scan N s c safe dec X ins) p (cutoffFee M) := by
  unfold Safe.cutoff_scan
  split
  · apply budgetChange
    · rw [Cutoff.cost,ite_eq_left (by assumption)]
    have hd : d = 1 := by assumption
    let l := List.finRange B
    let Y := fun x i j => X x i [j]
    let b := A.calls l N Y (fun _ _ _ => ins _ _) safe
    let z := calls A l N Y (fun _ _ _ => ins _ _) safe bank g (fun _ _ _ => get _ _)
    let q := l.length*(M+1+1)
    have little : l.length ≤ M := by simpa [l] using room
    have pay : q ≤ blockFee M := Nat.mul_le_mul_right _ little
    have fee : p+q+(l.length+1)+(M+8) ≤ p+cutoffFee M := by unfold cutoffFee; omega
    dsimp only [runBoth]
    refine ⟨z.1.widen (show q ≤ cutoffFee M by omega),?_⟩
    intro i w
    cases w with
    | nil =>
      dsimp only
      erw [mpr_val _ _ (by simp only [Cutoff.evaluate,ite_eq_left hd,Cutoff.direct])]
      exact (z.1.state.zero.spend 1).widen (show p+q+1 ≤ p+cutoffFee M by omega)
    | cons j l' =>
      cases l' with
      | nil =>
        dsimp only
        erw [mpr_val _ _ (by simp only [Cutoff.evaluate,ite_eq_left hd,Cutoff.direct])]
        let y := look b.dest l (fun x i => N.eval (Y x i)) b.result i j
          z.1.state (fun z' hz' => z.2 z' hz' j)
        exact (y.spend (M+8)).widen fee
      | cons =>
        dsimp only
        erw [mpr_val _ _ (by simp only [Cutoff.evaluate,ite_eq_left hd,Cutoff.direct])]
        exact (z.1.state.zero.spend 1).widen (show p+q+1 ≤ p+cutoffFee M by omega)
  · have hd : d ≠ 1 := by assumption
    have yes := batches A N (Cutoff.score s γ true) c safe dec X ins bank get
      g (sz true) lo (hi true) spec room
    simp (config := {iota := false, proj := false}) only [WireNames.unpack_build]
    generalize A.batches N (Cutoff.score s γ true) c safe dec X ins = b at yes ⊢
    have no := batches b.dest N (Cutoff.score s γ false) c safe dec X
      (fun i w => b.saves _ (ins i w)) yes.1.state
      (fun i w => yes.1.keep (get i w)) g (sz false) lo (hi false) spec room
    generalize b.dest.batches N (Cutoff.score s γ false) c safe dec X
      (fun i w => b.saves _ (ins i w)) = r at no ⊢
    apply budgetChange
    · rw [Cutoff.cost,ite_eq_right hd]
    have fee : p+batchesFee M+batchesFee M+(M+8) ≤ p+cutoffFee M :=
      by unfold cutoffFee; omega
    dsimp only [runBoth]
    refine ⟨⟨no.1.state.widen (by omega),Carry.widen (chain yes.1.keep no.1.keep)
      (by omega),yes.1.inputs.trans no.1.inputs⟩,?_⟩
    intro i w
    by_cases high : (d:F)*γ ≤ value (Cutoff.score s γ true) w
    · simp only [high,↓reduceDIte]
      erw [mpr_val _ _ (by simp only [Cutoff.evaluate,ite_eq_right hd])]
      erw [mpr_val _ _ (by simp [high])]
      exact ((no.1.keep (yes.2 i w)).spend (M+8)).widen fee
    · simp only [high,↓reduceDIte]
      erw [mpr_val _ _ (by simp only [Cutoff.evaluate,ite_eq_right hd])]
      erw [mpr_val _ _ (by simp [high])]
      exact ((no.2 i w).spend (M+8)).widen fee

end ThinMatmul.RawPort
