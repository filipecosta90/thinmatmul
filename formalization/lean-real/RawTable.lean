import RawBand
import TraceTotal

/-! Look up a saved value in the concatenated list of bands, times
and signed tests. Repeated keys are read in their original order. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option cleanup.letToHave false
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
open Cascade.Compile (sum_bounded)
variable (bs : List (Band S F))

def listFee (M : ℕ) := M*((M+1)*(M+M))+1
def tableFee (M : ℕ) := M*(bandFee M+1)+listFee M

omit [DecidableEq J] in
theorem timesBound (spec : BandSpec a fs c M B dec)
    (last : ∀ b ∈ bs, b.hi ≤ fs.length) (count : bs.length ≤ M) :
    let is := List.finRange bs.length
    let readBand := bs.get
    let xs := is.flatMap fun q => (readBand q).times.flatMap fun k =>
      (Cutoff.stored ((readBand q).z n) γ a.slots.entries t).map fun l => (q,k,l)
    xs.length+1 ≤ listFee M := by
  dsimp only
  apply Nat.succ_le_succ
  rw [List.length_flatMap]
  refine Nat.le_trans (sum_bounded _ _ (K:=(M+1)*(M+M)) ?_)
    (Nat.mul_le_mul_right _ (by simpa using count))
  intro i _
  have le : (bs.get i).times.length ≤ M+1 := by
    rw [Band.times_length,Band.duration]
    have := last _ (List.get_mem bs i)
    have := spec.count
    omega
  rw [List.length_flatMap]
  refine Nat.le_trans (sum_bounded _ _ ?_) (Nat.mul_le_mul_right (M+M) le)
  intro k _
  rw [List.length_map,Cutoff.stored,List.length_append]
  exact Nat.add_le_add (spec.rows _) (spec.rows _)

def table (spec : BandSpec a fs c M B dec)
    (last : ∀ b ∈ bs, b.hi ≤ fs.length) (count : bs.length ≤ M) :
    TableSupply ok a fs bs n c edges dec B (tableFee M) := by
  intro U A X ins p bank get
  let is := List.finRange bs.length
  let readBand := bs.get
  let L := fun i => bandBudget a fs n c B (readBand i)
  let Y := fun x i u => bandValue a fs n c X (readBand i) x u
  let one := fun i (_ : i ∈ is) (V : Safe ok U) (av : A.Keeps V) =>
    bandTask a fs n c edges dec V X (fun i w => av _ (ins i w)) (readBand i)
  unfold Safe.table
  simp (config := {iota := false, proj := false}) only [WireNames.unpack_build]
  have pro : Bundle A is Y (A.many is L Y one) p (is.length*(bandFee M+1)) := many A is L Y one bank (q:=bandFee M)
    (fun i _ V av _ lift h => band a fs n c edges dec V X (fun i w => av _ (ins i w))
      (readBand i) spec (last _ (List.get_mem _ _)) h (fun _ _ => lift (get _ _)))
  simp only [is,L,Y,one,readBand,bandBudget,bandTask,bandValue] at pro
  generalize eq : A.many (List.finRange bs.length) _ _ _ = b
  have pay : Bundle A is Y b p (is.length*(bandFee M+1)) := by
    rw [← eq]
    exact pro
  let xs := is.flatMap fun q => (readBand q).times.flatMap fun k =>
    (Cutoff.stored ((readBand q).z n) γ a.slots.entries t).map fun l => (q,k,l)
  let loc (x : U → K) (v : Fin bs.length × Nat × List S) :=
    outputAt a fs n c X x (readBand v.1,v.2)
  have time (v : Fin bs.length × Nat × List S) (h : v ∈ xs) :
      v.2.1 ∈ (bs.get v.1).times := by
    obtain ⟨r,_,e⟩ := List.mem_flatMap.mp h
    obtain ⟨k,hk,e⟩ := List.mem_flatMap.mp e
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp e
    exact hk
  let ready (v : Fin bs.length × Nat × List S) (h : v ∈ xs) (l : Fin B) :
      b.dest.Has (fun x => loc x v l) := by
    have out := b.result v.1 (List.mem_finRange _) (v.2.1,l,v.2.2)
    simp only [ite_eq_left (time v h)] at out
    exact out
  let cost := is.length*(bandFee M+1)
  have readyFee (v : Fin bs.length × Nat × List S) (h : v ∈ xs) (l : Fin B) :
      Read (ready v h l).val (p+cost) := by
    dsimp only [ready]
    erw [mp_val _ _ (by simp only [ite_eq_left (time v h)])]
    exact pay.2 v.1 (List.mem_finRange _) (v.2.1,l,v.2.2)
  have fee : cost+(xs.length+1) ≤ tableFee M := by
    apply Nat.add_le_add
    · exact Nat.mul_le_mul_right _ (by simpa [is] using count)
    exact timesBound a fs n c dec bs spec last count
  have bands : is.map readBand = bs := by
    apply List.ext_get (by simp [is])
    intro i h k
    simp [is,readBand]
  have fill (x : U → K) : Unpadded.fill a fs bs n c (X x) =
      xs.map (fun v => (v.2,loc x v)) := by
    unfold Unpadded.fill
    conv => lhs; rw [← bands]
    simp only [xs,List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def]
    rfl
  refine ⟨pay.1.widen (show cost ≤ tableFee M by omega),?_⟩
  intro j w i
  erw [mpr_val _ _ (by exact funext fun x => congrArg (fun l => lookup (j,w) (fun _ => 0) l i) (fill x))]
  exact (read b.dest xs Prod.snd loc ready (j,w) i pay.1.state (fun v hv => readyFee v hv i)).widen
    (show p+cost+(xs.length+1) ≤ p+tableFee M by omega)
  all_goals exact congrArg b.dest.Has (funext fun x => congrArg (fun l => lookup (j,w) (fun _ => 0) l i) (fill x))

end ThinMatmul.RawPort
