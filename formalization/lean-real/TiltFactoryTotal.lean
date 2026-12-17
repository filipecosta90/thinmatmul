import TiltFactoryPass

/-! Record generation charges over the full three-level search.
The executing program consumes the charged pages themselves and agrees
with the original program on every enumerated trial, including failures. -/
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 7000
namespace ThinMatmul.Cascade.Compile.Guarded.First
open BudgetTransfer ShortListScale
variable {n u v L t N D M : ℕ}

def seedTrial (deg : CoversSeeds L D) (g : Stations n u v t L)
    (M : ℕ) (hm : M^2 ≤ n) (s : Three n u v t) (N : ℕ) : StationSeed.Run 3 :=
  StationSeed.root deg N g s.1 M hm
    (StationSeed.flat deg N g.middle g.large s.2.1
      (StationSeed.flat deg N g.bottom g.large s.2.2 StationSeed.leaf))

def seedCharge (deg : CoversSeeds L D) : Charge t L :=
  fun g M hm s a b xs => (seedTrial deg g M hm s (a*b) a b xs).2

def seedLimit (L D N : ℕ) := 3 * Flat.Tilt.ledgerLimit L D N

theorem seedLimit_poly (L D : ℕ) : Poly (seedLimit L D) :=
  (Poly.constant 3).mul (Flat.Tilt.ledger_poly L D)

theorem seedTrial_counts (deg : CoversSeeds L D) (g : Stations n u v t L)
    (M : ℕ) (hm : M^2 ≤ n) (s : Three n u v t) (N : ℕ) :
    StationSeed.Counts (seedTrial deg g M hm s N)
      (g.execute M hm s.1 s.2.1 s.2.2) [n,u,v] N (seedLimit L D N) := by
  have bot : 2^(([] : List ℕ).length+1)*(2*(2*N)) ≤ 8*N := by
    simp only [List.length_nil,← Nat.mul_assoc]
    exact le_rfl
  have mid : 2^([v].length+1)*(2*N) ≤ 8*N := by
    simp only [List.length_cons,List.length_nil,← Nat.mul_assoc]
    exact le_rfl
  have last := StationSeed.flat_counts deg g.bottom g.large s.2.2 bot StationSeed.leaf_counts
  have next := StationSeed.flat_counts deg g.middle g.large s.2.1 mid last
  have top := StationSeed.root_counts deg g s.1 M hm (N:=N) (m:=N) (ns:=[u,v]) le_rfl next
  have three (x : ℕ) : 3*x = x+(x+(x+0)) := by omega
  rw [seedLimit,three]
  exact top

theorem seedTrial_eq (deg : CoversSeeds L D) (g : Stations n u v t L)
    (M : ℕ) (hm : M^2 ≤ n) (s : Three n u v t) (a b : ℕ)
    {xs : List Entry} (hit : xs ∈ trials [n,u,v] (a*b)) :
    seedTrial deg g M hm s (a*b) a b xs =
      (g.execute M hm s.1 s.2.1 s.2.2 a b xs,seedCharge deg g M hm s a b xs) :=
  Prod.ext ((seedTrial_counts deg g M hm s (a*b)) a b xs hit).1 rfl

theorem seedCharge_controlled (deg : CoversSeeds L D) :
    Controlled (t:=t) (seedCharge deg) (seedLimit L D) := by
  intro n u v g M hm s a b _ _ xs hx
  exact ((seedTrial_counts deg g M hm s (a*b)) a b xs hx).2

theorem seedCharge_total (deg : CoversSeeds L D) (g : Engine t L)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    total (seedCharge deg) g a b ≤ bill (seedLimit L D) (a*b) :=
  total_le (seedCharge_controlled deg) g ha hb

theorem seedCharge_poly (L D : ℕ) : Poly (bill (seedLimit L D)) :=
  bill_poly (seedLimit_poly L D)

end ThinMatmul.Cascade.Compile.Guarded.First
