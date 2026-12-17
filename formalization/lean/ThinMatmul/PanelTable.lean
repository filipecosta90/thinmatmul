import ThinMatmul.PanelCost
import ThinMatmul.ScanCircuit

/-!
# Shared product table for Appendix A

One list of μ-values implements every requested output, including all
column requests of all blocks. Lookup and indexing describe wiring. The
cost here counts calls to μ; generation and the additive work on each
side of this table require separate estimates.
-/

namespace ThinMatmul.Panel
open Lean.Grind ThinMatmul.DisjointRecovery ThinMatmul.Universal ThinMatmul.ScanCircuit
universe u v w
variable {t d : Nat} {D : Type} [DecidableEq D] {U : Type u} {V : Type v} {W : Type w}
variable (alpha : Schedule D) (xs : List (Word d D)) (hs : List (Word t D))
  (ss : List (Mask t)) (C : Word t D → Mask d)

abbrev Wire (t d : Nat) (D : Type) := Key t D × Slot d D (Word t D)

def wires : List (Wire t d D) :=
  (storage alpha t).flatMap fun k => (slots xs hs C).map (k, ·)

theorem wires_size :
    (wires alpha xs hs C).length = (storage alpha t).length * (slots xs hs C).length := by
  simp [wires,List.length_flatMap,List.map_const',List.sum_replicate_nat]

theorem mem_wire (k : Key t D) (hk : k ∈ storage alpha t)
    (a : Slot d D (Word t D)) (ha : a ∈ slots xs hs C) :
    (k,a) ∈ wires alpha xs hs C :=
  List.mem_flatMap.mpr ⟨k,hk,List.mem_map.mpr ⟨a,ha,rfl⟩⟩

variable [IntModule U] [IntModule V] [IntModule W] (μ : Biadditive U V W)
  (X : Word t D → Word d D → U) (Y : Word t D → Mask t → Key d D → V)

/-- Each wire contains one call using only linear combinations of
    its left and right inputs respectively. -/
def multiplyAt : Wire t d D → W
  | (k,.inl i) => mainProduct μ hs C (storedArray hs X k) (route hs ss Y k) i
  | (k,.inr (_,h,m)) =>
    correctionProduct μ xs (storedArray hs X k) (C h) (route hs ss Y k h) m

def products :=
  (wires alpha xs hs C).map (fun g => (g,multiplyAt xs hs ss C μ X Y g))

local instance slotEq : DecidableEq (Slot d D (Word t D)) :=
  inferInstanceAs (DecidableEq (Word d D ⊕ Word t D × Word t D × Key d D))

def readBack (table : List (Wire t d D × W))
    (k : Key t D) (j : Word t D) (r : Key d D) : W :=
  total xs (fun i => if clip (C j) i = r then lookup (k, .inl i) 0 table else 0) -
  total (hs.filter (fun h => decide (h ≠ j))) (fun h =>
    total (groups xs (C j) (C h)) (fun m => if hide (C j) m = r then
      lookup (k, .inr (j,h,m)) 0 table else 0))

theorem readBack_eq (k : Key t D) (hk : k ∈ storage alpha t)
    (j : Word t D) (hj : j ∈ hs) (r : Key d D) :
    readBack xs hs C (products alpha xs hs ss C μ X Y) k j r =
      layouts μ xs hs C (storedArray hs X k) (route hs ss Y k) j r := by
  unfold readBack products layouts aggregate correction
  congr 1
  · apply total_congr
    intro i hi
    have hw := mem_wire alpha xs hs C k hk (.inl i)
      (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i,hi,rfl⟩)))
    rw [lookup_map _ (multiplyAt xs hs ss C μ X Y) 0 hw, multiplyAt]
  · apply total_congr
    intro h hh
    apply total_congr
    intro m hm
    have hw := mem_wire alpha xs hs C k hk (.inr (j,h,m))
      (List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨j,hj,
        List.mem_flatMap.mpr ⟨h,hh,List.mem_map.mpr ⟨m,hm,rfl⟩⟩⟩)))
    rw [lookup_map _ (multiplyAt xs hs ss C μ X Y) 0 hw, multiplyAt]

def fromTable (table : List (Wire t d D × W)) (h : Word t D)
    (S : Mask t) (r : Key d D) :=
  linear (fun k => readBack xs hs C table k h r) (recover hs h S)

theorem fromTable_correct (distinct : hs.Nodup) (sep : Separated ss)
    (h : Word t D) (hh : h ∈ hs) (S : Mask t) (hsS : S ∈ ss) (r : Key d D) :
    fromTable xs hs C (products alpha xs hs ss C μ X Y) h S r =
      action μ xs (C h) (X h) (Y h S) r := by
  refine Eq.trans ?_ (assembled_correct hs ss μ xs C X Y distinct sep h hh S hsS r)
  exact only_congr _ (recovery_in_storage alpha hs h S (sep.2.1 S hsS)) _ _
    (fun k hk => readBack_eq alpha xs hs ss C μ X Y k hk h hh r)

theorem products_size :
    (products alpha xs hs ss C μ X Y).length =
      (storage alpha t).length * (slots xs hs C).length := by
  rw [products, List.length_map, wires_size]

/-- Full family of digit-indexed blocks. No multiplication law or
    additive groups enter the choice of wires. The factor 2^t is
    cleared so that the 3·2^(-t) overhead is an integer inequality. -/
theorem blocks (hd : alpha.entries.Nodup) (large : 16^8 ≤ alpha.size)
    (size : d = 512*t) (sep : Separated ss)
    (far : ∀ j h, h ≠ j → d ≤ 8 * card (diff (C j) (C h))) :
    let x := indices alpha d
    let a := indices alpha t
    let table := products alpha x a ss C μ X Y
    table.length * 2^t ≤ alpha.size^t * alpha.size^d * (2^t + 3) ∧
    ∀ h S, S ∈ ss → ∀ r,
      fromTable x a C table h S r = action μ x (C h) (X h) (Y h S) r := by
  dsimp only
  constructor
  · have hpos : 0 < alpha.entries.length := by unfold Schedule.size at large; omega
    let z := alpha.entries[0]
    rw [products_size]
    exact joint_budget (Nat.pow_pos (by decide)) (storage_bound alpha large t)
      (slots_relative _ _ C alpha z (by omega) size
        (indices_size ..) (indices_size ..) (fun j _ h _ => far j h))
  · intro h S hS r
    exact fromTable_correct alpha _ _ ss C μ X Y (indices_nodup _ hd _) sep h
      (indices_cover _ _) S hS r

end ThinMatmul.Panel
