import ThinMatmul.PackedRamBlocks
import ThinMatmul.PackedRamInteger

/-!
# The finite packed reduction of Appendix K

A program on M by ceil(P/g) output cells yields the unpadded
M by P product. The counts concern table entries, instructions and
lookups. They do not formalize a machine model or a bit-time bound
for generating a circuit or reducing polynomials.
-/
namespace ThinMatmul.PackedRam
open Lean.Grind
universe u
variable {K : Type u} {I : Type} {M m P g w C D T s : Nat}

def gateLookups (g s w : Nat) : Gate K I → Nat
  | .mul _ _ => (positions g s s w).size
  | _ => 0

theorem lookup_bound (l : Program K I) (hw : 0 < w) (fit : g*s ≤ C*w) :
    (l.map (fun a => gateLookups g s w a.2)).sum ≤ l.length * (C*C) := by
  have h (a : Gate K I) : gateLookups g s w a ≤ C*C := by
    cases a <;> try exact Nat.zero_le _
    rw [gateLookups,lookups]
    exact Nat.mul_le_mul (blocks_min hw fit) (blocks_min hw fit)
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ (C*C)]
    exact Nat.add_le_add (h a.2) ih

def layout (g : Nat) (l : List (Coordinate K)) :=
  (List.replicate g (l.map fun d => width d.modulus)).flatten

theorem layout_sum (g : Nat) (l : List (Coordinate K)) :
    (layout g l).sum = g * Coordinate.bits l := by
  have h : (l.map (fun d => width d.modulus)).sum = Coordinate.bits l := by
    induction l <;> simp [Coordinate.bits, *]
  induction g with
  | zero => simp [layout]
  | succ g ih =>
    unfold layout at *
    rw [List.replicate_succ,List.flatten_cons,List.sum_append,h,ih,Nat.succ_mul,Nat.add_comm]

def replicateCount (s w : Nat) := if 1 < lanes w s then 2^s else 0

theorem replicate_bound (s w : Nat) : replicateCount s w ≤ 2^(2*w) := by
  unfold replicateCount
  split
  · exact Nat.le_trans (replication (by assumption)) (Nat.pow_le_pow_right (by decide) (by omega))
  · exact Nat.zero_le _

/-- Include both operation tables on short blocks and the replication
table along with all position pairs for products. -/
theorem setup_bound [Ring K] (l : List (Coordinate K))
    (E : Encoding K (Coordinate.bits l))
    (hw : 0 < w) (hs : 0 < Coordinate.bits l) (fit : Coordinate.bits l ≤ C*w) :
    let s := Coordinate.bits l
    let g := lanes w s
    (table (times K) E E g w).length + addEntries w (layout g l) + replicateCount s w ≤
      (C*C + (2*C+1)*2 + 1)*2^(2*w) := by
  have a := (lane_bits hs fit).2
  have b := (table_bound (times K) E E hw a a).2
  have c := add_bound hw (layout (lanes w (Coordinate.bits l)) l) (by rw [layout_sum]; exact a)
  dsimp only
  rw [Nat.add_mul,Nat.one_mul,Nat.add_mul (C*C),Nat.mul_assoc (2*C+1)]
  exact Nat.add_le_add (Nat.add_le_add b c) (replicate_bound _ _)

theorem packed [Ring K] (E : Encoding K s) (hw : 0 < w) (hs : 0 < s)
    (fit : s ≤ C*w) (long : w ≤ P*s)
    (l : Program K (Cell M m ⊕ Cell m (blocks P (lanes w s))))
    (out : Cell M (blocks P (lanes w s)) → Nat)
    (ok : ∀ A B o, scalarOutput l out A B o = matrix (times K) A B o)
    (size : l.length ≤ D * (M * blocks P (lanes w s)))
    (X : Cell M m → K) (Y : Cell m P → K) :
    let g := lanes w s
    let b := 4*blocks (M*P*s) w
    writeRows P (tupleOutput E w l out (left g X) (adjacent g Y)) =
        rowOrder (matrix (times K) X Y) ∧
    l.length ≤ D*b ∧
    (l.map (fun a => gateLookups g s w a.2)).sum ≤ D*b*(C*C) ∧
    (table (times K) E E g w).length ≤ C*C*2^(2*w) := by
  have a := (lane_bits hs fit).2
  have count := Nat.le_trans size (Nat.mul_le_mul_left D (total_groups M hw hs fit long))
  exact ⟨packed_scalar E (lanes_pos _ _) hw l out ok X Y,count,
    Nat.le_trans (lookup_bound l hw a) (Nat.mul_le_mul_right _ count),
    (table_bound (times K) E E hw a a).2⟩

end ThinMatmul.PackedRam
