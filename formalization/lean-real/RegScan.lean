import RegBank
import RegRepair

/-! Each encoded array, scan and decoded output row uses compact
register blocks. This includes both signs of the cutoff test. -/
set_option autoImplicit false
set_option maxHeartbeats 175000
set_option maxRecDepth 4000
namespace ThinMatmul.WireNames
open Addressed Lean.Grind Std Transpose ScanCircuit WeightedScan GroupedRect
open BoundedBank (Allowed)
open PacketRecovery (Symbol)
universe w v
variable {K : Type w} [Lean.Grind.CommRing K] {ok : K → Prop} {U I J : Type} (A : Safe ok U)
variable [DecidableEq I] [DecidableEq J] {F : Type v} [Lean.Grind.CommRing F] [LE F] [DecidableLE F]
  {γ R : F} {d B : Nat} (N : Network K J I) (s : I → F)

variable {M : Nat} (up : 2 ≤ M)
section
variable (d : Nat) (X : (U → K) → List J → K) (ins : ∀ w, A.Has (fun x => X x w))
  (safe : Allowed ok N.gates)

def layers (k : Nat) (start : ready M A) (h : appendable M N) :
    ready M (A.scan_layers N s d X ins safe k).dest := by
  match k with
  | 0 => rw [Safe.scan_layers]; exact start
  | k+1 =>
    rw [Safe.scan_layers]
    apply calls _ up
    · exact layers k start h
    exact h

def scan (i : Nat) (start : ready M A) (h : appendable M N) :
    ready M (A.scan N s d X ins safe i).dest := by
  unfold Safe.scan
  dsimp only
  apply layers _ _ _ up _ _ _ _ _ start h

end

variable (c : Code K γ R d) (safe : Allowed ok N.gates) (dec : Decoders ok c)
  (small : ∀ good, appendable M (dec good).val)

omit [DecidableLE F] in
def unpack (good : Nat → Bool)
    (Y : (U → K) → Symbol d c.D → K) (input : ∀ i, A.Has (fun x => Y x i))
    (start : ready M A) (h : ∀ g, appendable M (dec g).1) :
    ready M (A.decoder c dec good Y input).dest := by
  exact call A up (dec good).1 Y input (dec good).2.1 start (h good)



def packet (X : (U → K) → Fin c.w → List J → K)
    (ins : ∀ j w, A.Has (fun x => X x j w)) (start : ready M A) (h : appendable M N) :
    ready M (A.packet N s c safe dec X ins).dest := by
  unfold Safe.packet
  dsimp only
  apply repeated
  · apply repeated
    · apply repeated _ _ _ _ _ start
      intro i hi V av v
      apply adder up _ _ _ _ v
    intro i hi V av v
    apply scan _ _ _ up _ _ _ _ _ v h
  intro i hi V av v
  apply unpack _ up _ _ _ _ _ v small

attribute [local instance] Lean.Grind.Semiring.natCast
variable (X : (U → K) → Fin B → List J → K) (ins : ∀ i w, A.Has (fun x => X x i w))

def batches (start : ready M A) (h : appendable M N) :
    ready M (A.batches N s c safe dec X ins).dest := by
  unfold Safe.batches
  dsimp only
  apply repeated _ _ _ _ _ start
  intro i hi V av v
  dsimp only
  exact packet V N s up c safe dec small (fun x => PacketRecovery.block (X x) i) _ v h

def cutoff (start : ready M A) (h : appendable M N) :
    ready M (A.cutoff_scan N s c safe dec X ins).dest := by
  unfold Safe.cutoff_scan
  split
  · apply kept
    · rw [Cutoff.cost,ite_eq_left (by assumption)]
    apply calls _ up _ _ _ _ safe start h
  · have r := batches A N (Cutoff.score s γ true) up c safe dec small X ins start h
    generalize A.batches N (Cutoff.score s γ true) c safe dec X ins = v at r ⊢
    apply kept
    · rw [Cutoff.cost,ite_eq_right (by assumption)]
    exact batches v.dest N (Cutoff.score s γ false) up c safe dec small X
      (fun i w => v.saves _ (ins i w)) r h

end ThinMatmul.WireNames





/-! Join every test and all time slices on the original alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 270000
set_option maxRecDepth 4000
namespace ThinMatmul.WireNames
open Addressed Lean.Grind Std Transpose ScanCircuit WeightedScan WindowPower Layer GroupedRect
open BoundedBank (Allowed prefix_allowed)
universe w v u
variable {K : Type w} [Lean.Grind.CommRing K] {ok : K → Prop} {U S J : Type} (A : Safe ok U)
  [DecidableEq S] [DecidableEq J] {P B t : Nat}
  {F : Type v} [Lean.Grind.Field F] [LE F] [DecidableLE F] {γ R : F}
  (a : Unpadded.Layout J S) (fs : List (Step K S P)) (bs : List (Band S F)) (n : Nat)
  (c : Code K γ R t) (X : (U → K) → Fin B → List J → K)

theorem unpack_build {V : Safe ok U} {W : Nat} {P : Safe ok U → Type}
    {motive : V.Builds W P → Sort u} (t : V.Builds W P)
    (f : ∀ dest cost saves result, motive ⟨dest,cost,saves,result⟩) :
    Safe.Builds.casesOn (motive:=motive) t f = f t.dest t.cost t.saves t.result := by
  cases t
  rfl

def table {M : Nat} (up : 2 ≤ M) (slot : Labels M 1 S) (pos : Nonempty J)
    (edges : ∀ f ∈ fs, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, ok e.2)
    (dec : Decoders ok c) (ins : ∀ i w, A.Has (fun x => X x i w))
    (start : ready M A) (small : ∀ good, appendable M (dec good).val) :
    ready M (A.table a fs bs n c X edges dec ins).dest := by
  unfold Safe.table
  simp (config := {iota := false, proj := false}) only [unpack_build]
  apply many _ _ _ _ _ start
  intro i hi V av rv
  apply many _ _ _ _ _ rv
  intro j hj H vh rh
  exact cutoff H (Unpadded.prefixNet a (fs.take j)) ((bs.get i).z n) up c
    (prefix_allowed a fs ok edges j) dec small X (fun i w => vh _ (av _ (ins i w)))
    rh (prefixLabels _ _ slot up pos)

end ThinMatmul.WireNames


namespace ThinMatmul.WireNames
open Addressed
open BoundedBank (Allowed)
open Lean.Grind Std Transpose ScanCircuit WeightedScan WindowPower Layer GroupedRect
attribute [local instance] Lean.Grind.Semiring.natCast
universe w v
variable {M : Nat}
variable {K : Type w} [Lean.Grind.CommRing K] {ok : K → Prop}

open GroupedRect.Combine GroupedCopies IntegralList FiniteFormula
section Selected
variable {S J : Type} [DecidableEq S] [DecidableEq J]
  {P B t : Nat} {A : Type v} [Lean.Grind.Field A] [LE A] [DecidableLE A] {γ R : A}
  {d x y z r e u v : Nat}

local instance : DecidableEq (Target d x y z).X :=
  inferInstanceAs (DecidableEq (Combine.Block d x y))

variable (F : ListForm K (Target d x y z) r e)

def network (W : Nat) (up : 2 ≤ M) (initial : Labels M 9 (Inputs u v d x y))
    (build : ∀ D : Safe ok (Inputs u v d x y), (∀ i, D.Has (fun X => X i)) →
      D.Builds W (fun V => ∀ (p : Grid u v) (i : Fin e), V.Has (fun X =>
        sumOn (blocks d x y).entries (fun j => F.extra i j * X (p,j)))))
    (h : ∀ D ins, ready M D → ready M (build D ins).dest) :
    bounded M (first_network F W build).val := by
  let s := (grid u v).pair (blocks d x y)
  have hs : s.entries.Nodup := Dense.distinct_pair _ _ grid_nd blocks_nd
  exact h (Safe.start ok s hs) (Safe.initial ok s hs) ((initial.plus (.zero M) up).extend (by omega))

variable (a : Unpadded.Layout J S) (fs : List (Step K S P)) (bs : List (Band S A))
    (n : Nat) (c : Code K γ R t)

def selected_rows (up : 2 ≤ M) (slot : Labels M 1 S) (pos : Nonempty J) (initial : Labels M 9 (Inputs u v d x y))
    (edges : ∀ f ∈ fs, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, ok e.2)
    (dec : Decoders ok c)
    (X : (Inputs u v d x y → K) → Fin B → List J → K)
    (wired : ∀ i w, {j : Option (Inputs u v d x y) // ∀ Z, X Z i w = (j.map Z).getD 0})
    (array : Grid u v → Fin B) (select : Fin e → Stored a bs n t γ)
    (rows : ∀ Z p i, lookup (select i).val (fun _ => 0)
      (Unpadded.fill a fs bs n c (X Z)) (array p) =
        sumOn (blocks d x y).entries (fun j => F.extra i j * Z (p,j)))
    (small : ∀ good, appendable M (dec good).val) :
    bounded M (Addressed.selected F a fs bs n c edges dec X wired array select rows).val := by
  unfold Addressed.selected
  apply network _ _ up initial
  intro D ins start
  extract_lets data
  have h := table D a fs bs n c X up slot pos edges dec data start small
  generalize Safe.table D a fs bs n c X edges dec data = V at h ⊢
  exact h

end Selected

open StoppedList
section Cache
variable {S J : Type} {I x y k r t P : Nat}
  {A : Type v} [Lean.Grind.Field A] [LE A] [DecidableLE A] [LT A]
  [LawfulOrderLT A] [IsLinearOrder A] [Lean.Grind.OrderedRing A] {γ R : A}
  (a : Unpadded.Layout J S) (fs : List (Step K S P)) (bs : List (Band S A))
  (ports : Ports J S K I x y k r t)

variable [DecidableEq J] [DecidableEq S] [DecidableEq (Tuple S t)] {u v : Nat}

def first (up : 2 ≤ M) (slot : Labels M 1 S) (pos : Nonempty J) (initial : Labels M 9 (Inputs u v I x y)) (n : Nat) (c : Code K γ R t) (hr : 0 < R) (cap : Bounded bs n γ R)
    (last : ∀ b ∈ bs, b.hi ≤ fs.length) (hv : 0 < v)
    (ok : K → Prop)
    (edges : ∀ f ∈ fs, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, ok e.2)
    (dec : Decoders ok c)
    (small : ∀ good, appendable M (dec good).val) :
    bounded M (Addressed.first (u:=u) a fs bs ports n c hr cap last hv ok edges dec).val := by
  unfold Addressed.first
  apply selected_rows _ _ _ _ _ _ up slot pos initial
  exact small

end Cache
end ThinMatmul.WireNames
