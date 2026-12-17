import RawCutoff
import RawSupply

/-! Charge every visit to a signed test, including the search for
the requested time within its list of visits. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
namespace ThinMatmul.RawPort
open Lean.Grind Std Addressed Transpose ScanCircuit WeightedScan WindowPower Layer GroupedRect
open BoundedBank (Allowed prefix_allowed)
open Bank (outputAt)
open PacketRecovery (positions)
attribute [local instance] Lean.Grind.Semiring.natCast
universe w v
variable {K : Type w} [Lean.Grind.CommRing K] {ok : K → Prop}
  {S J : Type} [DecidableEq S] [DecidableEq J] {P B t : Nat}
  {F : Type v} [Lean.Grind.Field F] [LE F] [DecidableLE F] {γ R : F}
  (a : Unpadded.Layout J S) (fs : List (Step K S P)) (n : Nat)
  (c : Code K γ R t)
  (edges : ∀ f ∈ fs, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, ok e.2)
  (dec : Decoders ok c) {M p : ℕ}

structure BandSpec (M B : ℕ) (dec : Decoders ok c) where
  packet : Spec c dec M
  net : ∀ j : ℕ, RawCode (Unpadded.prefixNet a (fs.take j)) M
  room : B ≤ M
  count : fs.length ≤ M
  cols : (positions a.orig.entries t).entries.length ≤ M
  rows : ∀ s : S → F, (requested s a.slots.entries γ t).length ≤ M
  size : ∀ j (s : S → F) i, i < t →
    (WeightedScan.keys (Unpadded.prefixNet a (fs.take j)) s t i).length ≤ M

def bandFee (M : ℕ) := (M+1)*(cutoffFee M+1)+(M+2)
def bandBudget (B : ℕ) (b : Band S F) :=
  (b.times.map (Unpadded.charge a fs n c B b)).sum

variable {U : Type} (A : Safe ok U) (X : (U → K) → Fin B → List J → K)
  (ins : ∀ i w, A.Has (fun x => X x i w)) (b : Band S F)

def bandValue (x : U → K) (u : Nat × Fin B × List S) :=
  if u.1 ∈ b.times then outputAt a fs n c X x (b,u.1,u.2.2) u.2.1 else 0

def bandTask (edges : ∀ f ∈ fs, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, ok e.2)
    (dec : Decoders ok c) (A : Safe ok U) (X : (U → K) → Fin B → List J → K)
    (ins : ∀ i w, A.Has (fun x => X x i w)) (b : Band S F) :
    A.Builds (2*bandBudget a fs n c B b) (Fetch (bandValue a fs n c X b)) := by
  let Z (x : U → K) (j : Nat) (u : Fin B × List S) :=
    outputAt a fs n c X x (b,j,u.2) u.1
  let test (j : Nat) (_ : j ∈ b.times) (H : Safe ok U) (vh : A.Keeps H) :
      H.Builds (2*Unpadded.charge a fs n c B b j)
        (fun D => ∀ u, D.Has (fun x => Z x j u)) := by
    let e := H.cutoff_scan (Unpadded.prefixNet a (fs.take j)) (b.z n) c
      (prefix_allowed a fs ok edges j) dec X (fun i w => vh _ (ins i w))
    exact ⟨e.dest,e.cost,e.saves,fun u => e.result u.1 u.2⟩
  let v := A.many _ _ Z test
  refine ⟨v.dest,v.cost,v.saves,?_⟩
  intro u
  by_cases h : u.1 ∈ b.times
  · simp only [bandValue,ite_eq_left h]
    exact v.result _ h u.2
  · simp only [bandValue,ite_eq_right h]
    exact v.dest.nil

def band (spec : BandSpec a fs c M B dec) (last : b.hi ≤ fs.length)
    (bank : State A p) (get : ∀ i w, Read (ins i w).val p) :
    Block A (bandValue a fs n c X b) (bandTask a fs n c edges dec A X ins b) p (bandFee M) := by
  let Z (x : U → K) (j : Nat) (u : Fin B × List S) :=
    outputAt a fs n c X x (b,j,u.2) u.1
  let test (j : Nat) (_ : j ∈ b.times) (H : Safe ok U) (vh : A.Keeps H) :
      H.Builds (2*Unpadded.charge a fs n c B b j)
        (fun D => ∀ u, D.Has (fun x => Z x j u)) := by
    let e := H.cutoff_scan (Unpadded.prefixNet a (fs.take j)) (b.z n) c
      (prefix_allowed a fs ok edges j) dec X (fun i w => vh _ (ins i w))
    exact ⟨e.dest,e.cost,e.saves,fun u => e.result u.1 u.2⟩
  have step (j : Nat) (hj : j ∈ b.times) (H : Safe ok U) (vh : A.Keeps H) (z : ℕ)
      (lift : Carry vh z) (h : State H (p+z)) :
      Block H (fun x => Z x j) (test j hj H vh) (p+z) (cutoffFee M) := by
    let r := cutoffScan H (Unpadded.prefixNet a (fs.take j)) (b.z n) c
      (prefix_allowed a fs ok edges j) dec X (fun i w => vh _ (ins i w))
      h (fun _ _ => lift (get _ _)) (spec.net j) (fun _ => spec.size j _)
      spec.cols (fun _ => spec.rows _) spec.packet spec.room
    exact ⟨r.1,fun u => r.2 u.1 u.2⟩
  let pay := many A _ _ Z test bank step
  have count : b.times.length ≤ M+1 := by
    rw [Band.times_length,Band.duration]
    have := spec.count
    omega
  have h := Nat.mul_le_mul_right (cutoffFee M+1) count
  have fee : b.times.length*(cutoffFee M+1)+(M+2) ≤ bandFee M := Nat.add_le_add_right h _
  unfold bandTask Block
  dsimp only
  refine ⟨pay.1.widen (by omega),?_⟩
  intro u
  by_cases e : u.1 ∈ b.times
  · simp only [e,↓reduceDIte]
    erw [mpr_val _ _ (by simp [bandValue,e])]
    exact ((pay.2 _ e u.2).spend (M+2)).widen (by omega)
  · simp only [e,↓reduceDIte]
    erw [mpr_val _ _ (by simp [bandValue,e])]
    exact (pay.1.state.zero.spend (M+2)).widen (by omega)

end ThinMatmul.RawPort
