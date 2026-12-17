import ThinMatmul.PanelMatrix
import ThinMatmul.ScanCircuitTensor

/-!
# Zero padding and rectangular tiling

Each row strip contains Q squares per inner block. A padded strip is
allowed at each edge. Only the inner blocks need to be summed to
produce one entry.
-/

namespace ThinMatmul.Panel
open ThinMatmul.Universal Lean.Grind
universe u v w
variable {U : Type u} {V : Type v} {W : Type w} [IntModule U] [IntModule V] [IntModule W]
  {a b n Q s : Nat}

/-- One extra strip also suffices when the division is exact. -/
def count (a h : Nat) := a / h + 1

theorem cover (a : Nat) (h : 0 < s) : a ≤ count a s * s := by
  unfold count
  rw [Nat.succ_mul, Nat.mul_comm]
  have := Nat.div_add_mod a s
  have := Nat.mod_lt a h
  omega

theorem pad (a : Nat) (large : s * n ≤ a) :
    count a s * s * n ≤ a * (n+1) := by
  unfold count
  rw [Nat.succ_mul, Nat.add_mul, Nat.mul_succ a]
  exact Nat.add_le_add (Nat.mul_le_mul_right n (Nat.div_mul_le_self ..)) large

theorem total_fin (n : Nat) (f : Nat → W) :
    total (List.finRange n) (fun j => f j.val) = total (List.range n) f := by
  have h : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem <;> simp
  rw [← h, total_map]

theorem total_blocks (b s : Nat) (f : Nat → W) :
    total (List.range b) (fun y => total (List.finRange s) (fun j => f (y*s+j.val))) =
      total (List.range (b*s)) f := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [List.range_succ, total_append, ih, Nat.succ_mul, List.range_add,
      total_append, total_map]
    simp only [total_cons,total_nil,AddCommMonoid.add_zero]
    exact congrArg (_ + ·) (total_fin _ (fun j => f (b*s+j)))

theorem total_pad {m : Nat} (len : b ≤ m) (f : Fin b → W) :
    total (List.range m) (fun j => if h : j < b then f ⟨j,h⟩ else 0) =
      total (List.finRange b) f := by
  let F := fun j => if h : j < b then f ⟨j,h⟩ else 0
  rw [← Nat.add_sub_of_le len, List.range_add, total_append, total_map, ← total_fin b F]
  have zero : (fun x => F (b+x)) = fun _ => (0 : W) := by
    funext x
    simp [F, show ¬ b + x < b by omega]
  rw [zero,total_zero,AddCommMonoid.add_zero]
  apply total_congr
  intro i _
  simp [F, i.isLt]

namespace Batch
variable (B : Batch Q s n) (μ : Biadditive U V W)
  (X : Fin a → Fin b → U) (Y : Fin b → Fin n → V)

def xTile (x y : Nat) (j : Fin Q) (r c : Fin s) :=
  let i := (x*Q+j.val)*s+r.val
  let l := y*s+c.val
  if h : i < a then if g : l < b then X ⟨i,h⟩ ⟨l,g⟩ else 0 else 0

def yTile (y : Nat) (_j : Fin Q) (c : Fin s) (k : Fin n) :=
  let l := y*s+c.val
  if g : l < b then Y ⟨l,g⟩ k else 0

def tileList (a b Q s : Nat) :=
  (List.range (count a (Q*s))).flatMap fun x => (List.range (count b s)).map (x,·)

def allTiles :=
  (tileList a b Q s).map fun p => (p,B.run μ (xTile X p.1 p.2) (yTile Y p.2))

def tiled :=
  let T := B.allTiles μ X Y
  fun (i : Fin a) (k : Fin n) => total (List.range (count b s)) (fun y =>
    ScanCircuit.lookup (i.val / s / Q,y) (fun _ _ _ => 0) T
      ⟨i.val / s % Q, Nat.mod_lt _ B.pq⟩ ⟨i.val % s, Nat.mod_lt _ B.ps⟩ k)

theorem tileList_length :
    (tileList a b Q s).length = count a (Q*s) * count b s := by
  simp [tileList,List.length_flatMap,List.map_const',List.sum_replicate_nat]

theorem index_tile (i : Fin a) (y : Nat) (hy : y ∈ List.range (count b s)) :
    (i.val / s / Q,y) ∈ tileList a b Q s := by
  refine List.mem_flatMap.mpr ⟨_,List.mem_range.mpr ?_,List.mem_map.mpr ⟨_,hy,rfl⟩⟩
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm s Q]
  exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt i.isLt))

theorem tiled_correct (i : Fin a) (k : Fin n) :
    B.tiled μ X Y i k = total (List.finRange b) (fun j => μ.apply (X i j) (Y j k)) := by
  refine Eq.trans ?_ ((total_blocks _ s _).trans
    (total_pad (cover b B.ps) (fun j => μ.apply (X i j) (Y j k))))
  apply total_congr
  intro y hy
  rw [allTiles, ScanCircuit.lookup_map _ (fun p =>
      B.run μ (xTile X p.1 p.2) (yTile Y p.2)) _ (index_tile i y hy), run_correct]
  apply total_congr
  intro j _
  have eq : (i.val / s / Q * Q + i.val / s % Q) * s + i.val % s = i.val := by
    rw [Nat.mul_comm _ Q, Nat.div_add_mod, Nat.mul_comm _ s, Nat.div_add_mod]
  have zero : μ.apply 0 0 = 0 := by
    have := μ.left 0 0 0
    rw [AddCommMonoid.add_zero] at this
    grind
  simp only [xTile,yTile,eq,dite_eq_left i.isLt]
  split <;> simp [zero]

end Batch
end ThinMatmul.Panel
