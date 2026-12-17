import FullStation

/-! A single table traversal with one invoice per retained prime, in
addition to the common-order sweep. The input and the bill are indexed
by exactly the same triple. -/
set_option autoImplicit false
set_option maxRecDepth 5800
set_option maxHeartbeats 1100000
namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale SmoothOrders Cascade.Compile
variable {n N L t D : ℕ}

open Sweep.Trial (station station_eq station_cost pageFee pageFee_poly)

structure Batch (n t L N : ℕ) where
  paid : Paid n t L
  large : 184921 ≤ L
  run : ∀ (j : Aspect n t) (a : PageIndex n N) (i : choices n),
    let e := metadata paid.large (depth a) L j.val
    {w : e.Program i // w.Valid n (depth a) (scaleCost L)} × ℕ

namespace Batch
variable (b : Batch n t L N)

def input : Input n t L N :=
  ⟨b.paid.ready b.large,b.large,fun j a i => (b.run j a i).1⟩

def charge : Price n t N := fun j a i => (b.run j a i).2

def cost := (station b.input).2 + b.charge.total

def limit (F : ℕ → ℕ) (N : ℕ) := 2*(8*N) * pageFee N + volumeFee F N

theorem limit_poly {F : ℕ → ℕ} (h : Poly F) : Poly (limit F) :=
  (((Poly.constant 2).mul ((Poly.constant 8).mul Poly.linear)).mul pageFee_poly).add
    (volumeFee_poly h)

theorem cost_le {F : ℕ → ℕ} (ok : ∀ j a i, (b.run j a i).2 ≤ F N) :
    b.cost ≤ limit F N :=
  Nat.add_le_add ((station_cost _).trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Nat.log2_le_self _)))) (b.charge.bounded b.paid.large ok)

end Batch
end ThinMatmul.BudgetTransfer.Flat
namespace ThinMatmul.Cascade.Compile.Guarded
open BudgetTransfer ShortListScale Filter
open IntegerScale (child child_eq)
variable {n i j t N L a b : ℕ}

structure Pages (n i j t L N : ℕ) where
  top : Flat.Batch n t L N
  mid : Flat.Batch i t L N
  bot : Flat.Batch j t L N

namespace Pages
variable (g : Pages n i j t L N)
def source : Material n i j t L N := ⟨g.top.input,g.mid.input,g.bot.input⟩

def total := g.top.cost + g.mid.cost + g.bot.cost

def perform (a b K W R : ℕ) (g : Pages n i j t L (a*b)) :=
  let x := g.source.installBits
  (x.1.run a b K W R, x.2 + g.top.charge.total + g.mid.charge.total + g.bot.charge.total)

theorem perform_eq (a b K W R : ℕ) (g : Pages n i j t L (a*b)) :
    perform a b K W R g = (g.source.run a b K W R,g.total) := by
  apply Prod.ext
  · simp only [perform,Material.installBits_eq,Material.run]
  · simp only [perform,total,Flat.Batch.cost,Material.installBits,source]
    omega

end Pages
end ThinMatmul.Cascade.Compile.Guarded
