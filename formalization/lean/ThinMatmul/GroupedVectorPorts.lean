import ThinMatmul.GroupedPortRouting

/-! An a by b matrix times a single vector on exactly d ports.
The unused ports are zero on every leg. -/
namespace ThinMatmul.GroupedRect.Combine
open Lean.Grind Transpose ScanCircuit MultiTensor FiniteFormula OuterBlocks
universe w
variable {a b d : Nat} {K : Type w} [CommRing K]

def slot (a b : Nat) (j : Fin d) : Option (Grid a b) :=
  (grid a b).entries[j.val]?

def port (fit : a*b ≤ d) (i : Grid a b) : Fin d :=
  ⟨(grid a b).entries.idxOf i,
    Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem ((grid a b).covers i))
      (Nat.le_trans (Nat.le_of_eq grid_size) fit)⟩

theorem slot_iff (fit : a*b ≤ d) (i : Grid a b) (j : Fin d) :
    slot a b j = some i ↔ port fit i = j := by
  unfold slot
  constructor
  · intro h
    obtain ⟨hl,rfl⟩ := List.getElem?_eq_some_iff.mp h
    exact Fin.ext (grid_nd.idxOf_getElem _ hl)
  · rintro rfl
    exact List.getElem?_eq_some_iff.mpr
      ⟨List.idxOf_lt_length_of_mem ((grid a b).covers i),List.getElem_idxOf _⟩

def column (a b : Nat) (j : Fin d) : Option (Grid b 1) :=
  (slot a b j).map fun i => (i.2,0)
def row (a b : Nat) (j : Fin d) : Option (Grid a 1) :=
  (slot a b j).map fun i => (i.1,0)

def vectorOuter (K : Type w) [CommRing K] (fit : a*b ≤ d) : Outer K a b 1 d where
  maps := ⟨reads (I := Grid a b) (slot a b),reads (I := Grid b 1) (column a b),reads (I := Grid a 1) (row a b)⟩
  valid := by
    intro i _ j _ o _
    change Grid a b at i
    change Grid b 1 at j
    change Grid a 1 at o
    rw [diag_form _ (List.nodup_finRange _)]
    have l (u : Fin d) : (reads (I := Grid a b) (slot a b) i u : K) = delta (I := Fin d) (port fit i) u := by
      simp only [reads,delta,slot_iff fit]
    simp only [l,Semiring.mul_assoc]
    rw [pick _ (List.nodup_finRange _) _ (List.mem_finRange _)]
    change (reads (column a b) j (port fit i) : K)*reads (row a b) o (port fit i) =
      if i.1 = o.1 ∧ i.2 = j.1 ∧ j.2 = o.2 then 1 else 0
    have atPort := (slot_iff fit i _).mpr rfl
    have first : j.2 = 0 := Subsingleton.elim _ _
    have last : o.2 = 0 := Subsingleton.elim _ _
    simp only [reads,column,row,atPort,Option.map_some,Option.some.injEq,Prod.ext_iff,first,last]
    grind

def vectorPorts (K : Type w) [CommRing K] (fit : a*b ≤ d) : Ports (vectorOuter K fit) where
  left := routeNet K (grid a b) grid_nd (slot a b)
  right := routeNet K (grid b 1) grid_nd (column a b)
  out := (routeNet K (grid a 1) grid_nd (row a b)).transpose
  left_ok := route_eval _ _ _
  right_ok := route_eval _ _ _
  out_ok := route_sum _ _ _

theorem vector_cost (fit : a*b ≤ d) :
    (vectorPorts K fit).left.cost = a*b ∧ (vectorPorts K fit).right.cost = b ∧
    (vectorPorts K fit).out.cost = d := by
  simp [vectorPorts,routeNet,Network.cost,Network.transpose]

end ThinMatmul.GroupedRect.Combine
