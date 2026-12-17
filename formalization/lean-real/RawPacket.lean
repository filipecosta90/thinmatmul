import RawLayers

/-! Each packet has three sweeps. The inputs of the middle sweep
are fetched from the encoder output or from the zero register. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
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


def decoder (good : Nat → Bool)
    (Y : (U → K) → Symbol d c.D → K) (ready : ∀ i, A.Has (fun x => Y x i))
    (bank : State A p) (get : ∀ i, Read (ready i).val p)
    (g : RawCode (dec good).val M) :
    Block A (fun x => decode (c.C good) good (Y x)) (A.decoder c dec good Y ready) p (M+1) := by
  unfold Safe.decoder
  dsimp only
  let a := call A (dec good).val Y ready (dec good).property.1 bank g get
  refine ⟨a.1,?_⟩
  intro j
  rw [mp_val _ _ (by simp only [(dec good).property.2.2])]
  exact a.2 j

def encFee (M : ℕ) := 4*M+M+1

def packetFee (M : ℕ) :=
  M*(encFee M+1) + (M+1) + M*(scanFee M+1) + (M+1) + M*(M+1+1)

structure Spec (dec : Decoders ok c) (M : ℕ) where
  enc : Terminal M c.E
  cost : c.E.cost ≤ M
  sym : (symbols d c.D).size ≤ M
  wide : c.w ≤ M
  length : d ≤ M
  repair : ∀ good, RawCode (dec good).val M

def packet (X : (U → K) → Fin c.w → List J → K)
    (ins : ∀ j w, A.Has (fun x => X x j w))
    (bank : State A p) (get : ∀ j w, Read (ins j w).val p)
    (g : RawCode N M) (sz : ∀ j < d, (WeightedScan.keys N s d j).length ≤ M)
    (lo : (positions N.inputs.entries d).entries.length ≤ M)
    (hi : (requested s N.outputs.entries γ d).length ≤ M)
    (spec : Spec c dec M) :
    Bundle A (requested s N.outputs.entries γ d) (fun x => oneBatch N s c (X x))
      (A.packet N s c safe dec X ins) p (packetFee M) := by
  let rows := requested s N.outputs.entries γ d
  let cols := positions N.inputs.entries d
  let enc (x : U → K) (j : Position N.inputs.entries d) :=
    c.E.eval (fun i => X x i j.val)
  let encStep := fun (j : Position N.inputs.entries d) (_ : j ∈ cols.entries)
      (V : Safe ok U) (av : A.Keeps V) =>
    Safe.adder V c.E (fun x i => X x i j.val) (fun i => av _ (ins i j.val))
  let b := A.repeatCalls cols.entries c.E.cost enc encStep
  let pay := repeated A cols.entries c.E.cost enc encStep bank
    (q:=4*c.E.cost+M+1) (fun j _ V av _ lift s =>
      adder V c.E (fun x i => X x i j.val) (fun i => av _ (ins i j.val))
        s (fun i => lift (get i j.val)) spec.enc)
  let input (x : U → K) (p : Symbol d c.D) :=
    PacketRecovery.extend N.inputs.entries d (fun i => enc x i p)
  let data (p : Symbol d c.D) (w : List J) : b.dest.Has (fun x => input x p w) := by
    unfold input PacketRecovery.extend
    by_cases h : w ∈ WeightedRows.words N.inputs.entries d
    · simp only [dite_eq_left h]
      exact b.result _ (cols.covers _) _
    · simp only [dite_eq_right h]
      exact b.dest.nil
  let e := cols.entries.length*(4*c.E.cost+M+1+1)
  let dataRead (i : Symbol d c.D) (w : List J) :
      Read (data i w).val (p+e+(M+1)) := by
    simp only [data]
    by_cases h : w ∈ WeightedRows.words N.inputs.entries d
    · simp only [id,h, ↓reduceDIte]
      erw [mpr_val _ _ (by simp [h])]
      exact (pay.2 ⟨w,h⟩ (cols.covers _) i).spend (M+1)
    · simp only [id,h, ↓reduceDIte]
      erw [mpr_val _ _ (by simp [h])]
      exact pay.1.state.zero.spend (M+1)
  let scans (x : U → K) (p : Symbol d c.D) := runStart N s d (input x p) p.1.val
  let sweep := fun (i : Symbol d c.D) (_ : i ∈ (symbols d c.D).entries) (V : Safe ok U)
      (bv : b.dest.Keeps V) => Safe.scan V N s d (fun x => input x i)
        (fun w => bv _ (data i w)) safe i.1.val
  let h := b.dest.repeatCalls (symbols d c.D).entries (costStart N s d) scans sweep
  let mid := repeated b.dest (symbols d c.D).entries (costStart N s d) scans sweep
    (pay.1.state.widen (q:=p+e+(M+1)) (Nat.le_add_right _ _))
    (q:=scanFee M) (fun i _ V bv _ lift state =>
      scan V N s d (fun x => input x i) (fun w => bv _ (data i w)) safe i.1.val
        state (fun w => lift (dataRead _ w)) g sz spec.length)
  let Y (x : U → K) w := decode (c.C (mask s w)) (mask s w) (fun i => scans x i w)
  let r := (symbols d c.D).entries.length*(scanFee M+1)
  let last := repeated h.dest rows (c.w*(symbols d c.D).size*2) Y
    (fun w _ V hv => Safe.decoder V c dec (mask s w) (fun x i => scans x i w)
      (fun i => hv _ (h.result i ((symbols d c.D).covers _) w)))
    (mid.1.state.widen (q:=p+e+(M+1)+r+(M+1)) (Nat.le_add_right _ _))
    (q:=M+1) (fun w _ V hv _ lift state =>
      decoder V c dec (mask s w) (fun x i => scans x i w)
        (fun i => hv _ (h.result i ((symbols d c.D).covers _) w)) state
        (fun i => lift ((mid.2 i _ w).spend (M+1))) (spec.repair _))
  have he : e ≤ M*(encFee M+1) :=
    Nat.mul_le_mul lo (by unfold encFee; have := spec.cost; omega)
  have hr : r ≤ M*(scanFee M+1) := Nat.mul_le_mul_right _ spec.sym
  have ht : rows.length*(M+1+1) ≤ M*(M+1+1) := Nat.mul_le_mul_right _ hi
  have fee : p+e+(M+1)+r+(M+1)+rows.length*(M+1+1) ≤ p+packetFee M :=
    by unfold packetFee;omega
  unfold Safe.packet Bundle
  dsimp only
  refine ⟨⟨last.1.state.widen fee, Carry.widen (chain pay.1.keep (chain mid.1.keep last.1.keep))
    (show e+(r+rows.length*(M+1+1)) ≤ packetFee M by omega),
    pay.1.inputs.trans (mid.1.inputs.trans last.1.inputs)⟩,?_⟩
  intro w hw i
  erw [mpr_val _ _ (by simp only [oneBatch,PacketRecovery.run_eq])]
  exact (last.2 w hw i).widen fee

end ThinMatmul.RawPort
