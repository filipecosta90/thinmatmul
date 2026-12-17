import TiltProgram
import IntegerScale

/-! Exhaust the bounded integer choices, keep the least work among
the programs offering the requested number of columns. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
namespace ThinMatmul.Cascade.Compile.Guarded.First
open BudgetTransfer ShortListScale Real Filter
variable {A C D ρ δ x y z H S E w : ℝ} {M n u v L m d r t a b K : ℕ}

open IntegerScale (child child_eq)

def Stations.test (g : Stations n u v t L)
    (a b K M : ℕ) (hm : M^2 ≤ n) :=
  least K ((g.programs M hm).map (fun p => pick K p [n,u,v] a b))

def Stations.loop (g : Stations n u v t L) (a b K : ℕ) :=
  least K ((List.range (n+1)).map fun M =>
    if h : M^2 ≤ n then g.test a b K M h else none)

theorem Stations.hit (g : Stations n u v t L)
    (hm : M^2 ≤ n) {p : Runtime 3} (mem : p ∈ g.programs M hm)
    (w : Under (pick K p [n,u,v] a b) H) : Under (g.loop a b K) H := by
  have le : M ≤ n := by by_cases h : M = 0 <;> nlinarith
  unfold loop
  refine take_le (p:=g.test a b K M hm) (List.mem_map.mpr ⟨M,List.mem_range.mpr (by omega),?_⟩) ?_
  · exact dite_eq_left hm
  · exact take_le (List.mem_map_of_mem mem) w

structure Engine (t L : ℕ) where
  start : ℕ
  ready : ∀ n, start ≤ n → Stations n (child n) (child (child n)) t L

def Engine.get (g : Engine t L) (a b K : ℕ) :=
  least K ((List.range ((a*b).log2+1)).map fun n =>
    if h : g.start ≤ n then (g.ready n h).loop a b K else none)

theorem Engine.hit (g : Engine t L) (hn : g.start ≤ n) (room : n ≤ (a*b).log2)
    (w : Under ((g.ready n hn).loop a b K) H) : Under (g.get a b K) H := by
  unfold get
  exact take_le (List.mem_map.mpr ⟨n,List.mem_range.mpr (by omega),dite_eq_left hn⟩) w

end ThinMatmul.Cascade.Compile.Guarded.First
