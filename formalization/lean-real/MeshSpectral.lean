import MeshParts
import MeshArrays

/-! A finite table covering all scaled root powers used by a direct
itinerary. The construction prices a fresh factorization and modular
arithmetic for every cell, even for unneeded orders. Repeated reads
can inspect the entire table once per sparse bit. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 5900
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh.Trace
open Scale IntegralAlgebra SmoothOrders ShortListScale IntegralPlain
open IntegralAlgebra.Modular (Expr)
open BudgetTransfer.AlgebraDots (coordinates)
open Cascade.Compile (Poly sum_bounded)
variable {m n d A C N : ℕ} {z : Size}

abbrev Key (N : ℕ) := Fin (N+1) × Fin (N+1) × Fin (N*N+1)

def keys (N : ℕ) :=
  (Schedule.fin (N+1)).pair ((Schedule.fin (N+1)).pair (Schedule.fin (N*N+1)))

def cells (N : ℕ) := (N+1)*((N+1)*(N*N+1))

theorem size_keys : (keys N).entries.length = cells N := by
  change (keys N).size = _
  rw [keys,Schedule.size_pair,Schedule.size_pair,Schedule.size_fin,Schedule.size_fin]
  rfl

theorem cells_poly : Poly cells := by
  have a := Poly.linear.add (Poly.constant 1)
  exact a.mul (a.mul ((Poly.linear.mul Poly.linear).add (Poly.constant 1)))

def query (hm : 0 < m) (sm : m ≤ N) (x : Key N) :=
  let l := readAll hm x.1 (Nat.le_of_lt_succ x.1.isLt) sm
  let f := scalarPower x.2.1 l.out.1 x.2.2
  (Expr.solve hm N f,l.out.2 + f.size + Expr.solveCharge hm (terms N) N f)

def shelf (hm : 0 < m) (sm : m ≤ N) :=
  (keys N).entries.map fun k => (k,query hm sm k)

def shelfCost (hm : 0 < m) (sm : m ≤ N) :=
  ((shelf hm sm).map (fun t => t.2.2)).sum

theorem query_eq (hm : 0 < m) (sm : m ≤ N) (x : Key N) :
    query hm sm x = (radial hm N x.1 x.2.1 x.2.2,
    (readAll hm x.1 (Nat.le_of_lt_succ x.1.isLt) sm).out.2 +
      (value hm x.1 x.2.1 x.2.2).size + duty hm N x.1 x.2.1 x.2.2) := by
  simp only [query,radial,value,duty,(readAll hm x.1 (Nat.le_of_lt_succ x.1.isLt) sm).ok]

theorem query_ok (hm : 0 < m) (sm : m ≤ N) (x : Key N) :
    (query hm sm x).1 = coordinates (tower m).D (coefficient hm x.1 x.2.1 x.2.2) := by
  rw [query_eq]
  obtain ⟨_,h⟩ := tariff
  exact (h hm sm x.1 x.2.1 x.2.2 (Nat.le_of_lt_succ x.2.1.isLt)
    (Nat.le_of_lt_succ x.2.2.isLt)).1

def consult (hm : 0 < m) (sm : m ≤ N) (x : Key N) :=
  (shelf hm sm).find? (fun y => decide (y.1 = x))

theorem consult_ok (hm : 0 < m) (sm : m ≤ N) (x : Key N) :
    consult hm sm x = some (x,query hm sm x) := by
  have any : (x,query hm sm x) ∈ shelf hm sm :=
    List.mem_map.mpr ⟨x,(keys N).covers x,rfl⟩
  unfold consult
  cases h : List.find? _ _ with
  | none => exact (List.find?_eq_none.mp h _ any (by simp)).elim
  | some t =>
    have e : t.1 = x := by simpa using List.find?_some h
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
    exact congrArg (fun y => some (y,query hm sm y)) e

theorem shelves :
    ∃ k : ℕ, ∀ {m N : ℕ} (hm : 0 < m) (sm : m ≤ N),
      shelfCost hm sm ≤ (N+2)^k := by
  obtain ⟨k,h⟩ := tariff
  have fee := cells_poly.mul ((readLimit_poly.add terms_poly).add
    ((Poly.linear.add (Poly.constant 2)).power k))
  obtain ⟨e,t⟩ := fee
  refine ⟨e,?_⟩
  intro m N hm sm
  rw [shelfCost,shelf,List.map_map]
  refine le_trans (sum_bounded _ _ ?_) ((Nat.mul_le_mul_right _ size_keys.le).trans (t N))
  intro x _
  change (query hm sm x).2 ≤ _
  rw [query_eq]
  exact Nat.add_le_add (Nat.add_le_add (readAll_le _ _ _ sm)
    (scalarPower_small _ (compactParts_small hm x.1 sm) _ (Nat.le_of_lt_succ x.2.1.isLt)
      _ (Nat.le_of_lt_succ x.2.2.isLt)))
    (h hm sm _ _ _ (Nat.le_of_lt_succ x.2.1.isLt) (Nat.le_of_lt_succ x.2.2.isLt)).2

def scanPrice (N : ℕ) := cells N * (N*N+N+6)^2

theorem scan_poly : Poly scanPrice :=
  cells_poly.mul ((((Poly.linear.mul Poly.linear).add Poly.linear).add (Poly.constant 6)).power 2)

variable (u : Itinerary z C A n d) (hn : 513 ≤ n) (hd : Φ n ≤ d)
attribute [local csimp] Engine.amount_eq Engine.stretch_eq

def spectral :=
  ((indices n).map fun i => shelfCost ((room u hn hd).selected u i).1
    ((room u hn hd).selected u i).2).sum +
    pageBits u hn hd * scanPrice (fuel C n d)

theorem spectral_poly :
    ∃ k : ℕ, ∀ {z : Size} {C A n d : ℕ} (u : Itinerary z C A n d)
      (hn : 513 ≤ n) (hd : Φ n ≤ d),
      spectral u hn hd ≤ (fuel C n d + 2)^k := by
  obtain ⟨k,price⟩ := shelves
  have base := Poly.linear.mul ((Poly.linear.add (Poly.constant 2)).power k)
  obtain ⟨t,cap⟩ := base.add ((Poly.linear.mul page_poly).mul scan_poly)
  refine ⟨t,?_⟩
  intro z C A n d u hn hd
  refine le_trans ?_ (cap (fuel C n d))
  refine Nat.add_le_add ?_ (Nat.mul_le_mul_right _ (pageBits_le u hn hd))
  exact (sum_bounded _ _ (fun i _ => price _ _)).trans
    (Nat.mul_le_mul_right _ (count (room u hn hd)))

end ThinMatmul.Aspect.Mesh.Trace
