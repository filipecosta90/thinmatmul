import ThinMatmul.MultiRepeat

/-! The outer substitution in Lemma I.1. Use one independent inner
product per product wire of an outer formula. Both products may be
rectangular. No arithmetic condition on ratios of the dimensions is
needed. -/
namespace ThinMatmul.OuterBlocks
open Lean.Grind ThinMatmul.MultiTensor ThinMatmul.MultiTerminal
open ThinMatmul.PackedDigit ThinMatmul.FiniteFormula
open ThinMatmul.Copies (major minor)
universe u
variable {K : Type u} [CommRing K] {a b c x y z d : Nat}

def matrix (K : Type u) [CommRing K] (a b c : Nat) : Tensor K where
  X := Grid a b
  Y := Grid b c
  Z := Grid a c
  xs := (grid a b).entries
  ys := (grid b c).entries
  zs := (grid a c).entries
  coeff i j k := if i.1 = k.1 ∧ i.2 = j.1 ∧ j.2 = k.2 then 1 else 0

theorem distinct (K : Type u) [CommRing K] (a b c : Nat) :
    (matrix K a b c).Distinct := ⟨grid_nd,grid_nd,grid_nd⟩

def unpair (i : Grid (a*x) (b*y)) : Grid a b × Grid x y :=
  ((major (width_pos i.1) i.1,major (width_pos i.2) i.2),
    (minor (width_pos i.1) i.1,minor (width_pos i.2) i.2))

theorem listed (i : Grid (a*x) (b*y)) :
    unpair i ∈ cross (grid a b).entries (grid x y).entries :=
  mem_pair (Schedule.covers _ _) (Schedule.covers _ _)

theorem unpair_eq (i : Grid (a*x) (b*y)) (j : Grid (b*y) (c*z)) (k : Grid (a*x) (c*z)) :
    ((matrix K a b c).prod (matrix K x y z)).coeff (unpair i) (unpair j) (unpair k) =
      (matrix K (a*x) (b*y) (c*z)).coeff i j k := by
  simp only [Tensor.prod,matrix,unpair,split_iff i.1 k.1,split_iff i.2 j.1,split_iff j.2 k.2]
  grind

noncomputable section
open scoped Classical

def join (K : Type u) [CommRing K] (a b c x y z : Nat) :
    Restriction ((matrix K a b c).prod (matrix K x y z)) (matrix K (a*x) (b*y) (c*z)) :=
  ⟨_,route_valid (B := matrix K (a*x) (b*y) (c*z))
    ((distinct K a b c).prod (distinct K x y z)) unpair unpair unpair
    (fun i _ => listed i) (fun i _ => listed i) (fun i _ => listed i)
    (fun i _ j _ k _ => unpair_eq i j k)⟩

def simultaneous (K : Type u) [CommRing K] (d x y z : Nat) :=
  (diag K (List.finRange d)).prod (matrix K x y z)

def allocate {A : Tensor K} (r : Rank A) (pos : 0 < d) (fit : r.terms ≤ d) :
    letI := r.eq
    Restriction (diag K (List.finRange d)) (diag K r.wires) := by
  letI := r.eq
  let f (i : r.Wire) : Fin d := if h : i ∈ r.wires then
    ⟨r.wires.idxOf i,Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem h) fit⟩
    else ⟨0,pos⟩
  have same (i j : r.Wire) (hi : i ∈ r.wires) (hj : j ∈ r.wires) :
      f i = f j ↔ i = j := by
    constructor
    · intro e
      have v := congrArg Fin.val e
      simp [f,hi,hj] at v
      have h₁ := List.idxOf_lt_length_of_mem hi
      have h₂ := List.idxOf_lt_length_of_mem hj
      exact (List.getElem_idxOf (List.idxOf_lt_length_of_mem hi)).symm.trans
        ((show r.wires[r.wires.idxOf i] = r.wires[r.wires.idxOf j] by simp [v]).trans (List.getElem_idxOf _))
    · exact congrArg f
  have nd : (diag K (List.finRange d)).Distinct :=
    ⟨List.nodup_finRange _,List.nodup_finRange _,List.nodup_finRange _⟩
  refine ⟨_,route_valid (B := diag K r.wires) nd f f f
    (fun _ _ => List.mem_finRange _) (fun _ _ => List.mem_finRange _)
    (fun _ _ => List.mem_finRange _) ?_⟩
  intro i hi j hj k hk
  change (delta (f i) (f j) : K) * delta (f i) (f k) = delta i j * delta i k
  simp only [delta,same i j hi hj,same i k hi hk]

end
end ThinMatmul.OuterBlocks
