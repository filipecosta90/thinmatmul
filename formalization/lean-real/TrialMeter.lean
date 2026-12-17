import TrialStation

/-! The full guarded search from local payloads, charging the arithmetic of the common
order sweep for all retained rows at all three integer scales. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace ThinMatmul.Cascade.Compile.Guarded
open BudgetTransfer ShortListScale Filter
open BudgetTransfer.Flat.Sweep.Trial (station station_eq station_cost)
open IntegerScale (child child_eq)
variable {n i j N L t a b : ℕ}

def Material.installBits (g : Material n i j t L N) : Shared n i j N (Flat.scaleCost L) L × ℕ :=
  let x := station g.top
  let y := station g.mid
  let z := station g.bot
  (⟨x.1,y.1,z.1⟩,x.2+y.2+z.2)

theorem Material.installBits_eq (g : Material n i j t L N) : g.installBits.1 = g.load := by
  simp only [installBits,station_eq,load]

def Material.goBits (a b K W R : ℕ) (g : Material n i j t L (a*b)) :=
  let x := g.installBits
  (x.1.run a b K W R,x.2)

theorem Material.goBits_eq (a b K W R : ℕ) (g : Material n i j t L (a*b)) :
    g.goBits a b K W R = (g.run a b K W R,g.installBits.2) := by
  rw [goBits,run]
  simp only [installBits_eq]

theorem order_bit_degree :
    ∃ k, ∀ {n i j N L t : ℕ} (g : Material n i j t L N), g.installBits.2 ≤ (N+2)^k := by
  obtain ⟨p,h⟩ := Flat.Sweep.Trial.pageFee_poly
  have l := (Poly.constant 8).mul Poly.linear
  have f := ((Poly.constant 2).mul l).mul ((Poly.linear.add (Poly.constant 2)).power p)
  obtain ⟨k,bound⟩ := (f.add f).add f
  refine ⟨k,?_⟩
  intro n i j N L t g
  have e {m : ℕ} (u : Flat.Input m t L N) : (station u).2 ≤ 2*(8*N)*(N+2)^p :=
    (station_cost u).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.log2_le_self _)) (h _))
  exact (Nat.add_le_add (Nat.add_le_add (e g.top) (e g.mid)) (e g.bot)).trans (bound N)

theorem seeded_bits (ht : 2 ≤ t) (hl : 184921 ≤ L) :
    ∃ k : ℕ, ∃ A C D : ℝ, 1 ≤ C ∧ A = catalogCost L (Flat.scaleCost L) + 2 ∧
      ∀ᶠ n : ℕ in atTop, (∀ N, Nonempty (Material n (child n) (child (child n)) t L N)) ∧
        ∀ ρ x : ℝ, 1/(t:ℝ) ≤ ρ → ρ ≤ 1-1/(t:ℝ) → 3*(n:ℝ)*Φ n ≤ x →
          let q := SharpBoundary.quotient L D n x
          let H := factor (A+42) (Φ n)
          let a := rows ρ x
          let b := cols ρ x
          ∀ g : Material n (child n) (child (child n)) t L (a*b),
            (q:ℝ) ≤ x/n ∧ ∀ K W R : ℕ,
              (K:ℝ) ≤ (2:ℝ)^(κ ρ*x-(1+3*C)*q) → vol x*H ≤ W →
              vol x*(1+H*savingFactor n q) ≤ R →
                ∃ p fee, g.goBits a b K W R = (some p,fee) ∧ fee ≤ (a*b+2)^k := by
  obtain ⟨k,bill⟩ := order_bit_degree
  obtain ⟨A,C,D,cp,ca,h⟩ := materialized ht hl
  refine ⟨k,A,C,D,cp,ca,?_⟩
  filter_upwards [h,eventually_ge_atTop 1,grows.eventually (eventually_ge_atTop 1)]
    with n hn pn ps
  rw [child_eq pn,child_eq ps]
  refine ⟨hn.1,?_⟩
  intro ρ x lo hi big
  dsimp only
  intro g
  obtain ⟨high,exec⟩ := hn.2 ρ x lo hi big g
  refine ⟨high,?_⟩
  intro K W R width work count
  obtain ⟨p,e⟩ := exec K W R width work count
  exact ⟨p,_,(Material.goBits_eq _ _ _ _ _ g).trans (congrArg (fun y => (y,g.installBits.2)) e),bill g⟩

end ThinMatmul.Cascade.Compile.Guarded

