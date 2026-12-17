import FullShelf
import LedgerScales
import PowerTariff

/-! The integer search on the freshly generated pages and the guarded
clock using the full catalog return the same answer, even on failure.
The full catalog is only used to certify the clock. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7500
namespace ThinMatmul.Cascade.Compile.Guarded.Scales
open BudgetTransfer ShortListScale
open IntegerScale (child child_eq)
variable {n t L D : ℕ} (c : Scales n t L D)

def inputs (N : ℕ) : Material n (child n) (child (child n)) t L N :=
  ⟨(c.top.archive c.large N).tight,
   (c.mid.archive c.large N).tight,
   (c.bot.archive c.large N).tight⟩

def search (a b K W R : ℕ) :=
  (c.inputs (a*b)).goBits a b K W R

noncomputable def menu : Menu n (child n) (child (child n)) (Flat.scaleCost L) L :=
  ⟨_,rfl,c.top.list c.large,c.mid.list c.large,c.bot.list c.large⟩

noncomputable def clock : Machine :=
  ⟨n,child n,child (child n),Flat.scaleCost L,L,c.menu,by
    rw [Menu.count]
    exact Nat.mul_le_mul (c.top.list_size c.large)
      (Nat.mul_le_mul (c.mid.list_size c.large) (c.bot.list_size c.large))⟩

theorem same (N : ℕ) : share c.clock N = (c.inputs N).load := by
  simp only [share,clock,menu,inputs,Material.load,Flat.Paid.shelves]

theorem correct (a b K W R : ℕ) :
    (c.search a b K W R).1 = (paid c.clock a b K W R).1 := by
  rw [search,Material.goBits_eq,Material.run,← c.same]
  exact (shared_run c.clock a b K W R).trans (paid_eq c.clock a b K W R).symm

noncomputable def bill (a b K W R : ℕ) :=
  (c.build (a*b)).total + c.extra (a*b) + totalCharge c.clock (F:=D) c.degree a b K W R

theorem bound (L D : ℕ) :
    ∃ k : ℕ, ∀ {n t} (c : Scales n t L D) (a b K W R : ℕ),
      0 < a → 0 < b → Fits c.clock (a*b) → c.bill a b K W R ≤ (a*b+2)^k := by
  obtain ⟨u,g⟩ := run_bound L D
  obtain ⟨w,r⟩ := extra_bound L D
  obtain ⟨v,q⟩ := Guarded.degree L (Flat.scaleCost L) D
  have f := Poly.linear.add (Poly.constant 2)
  obtain ⟨k,s⟩ := ((f.power u).add (f.power w)).add (f.power v)
  refine ⟨k,?_⟩
  intro n t c a b K W R ha hb fit
  exact (Nat.add_le_add (Nat.add_le_add (g c _) (r c _)) (q c.clock rfl rfl c.degree a b K W R ha hb fit)).trans (s _)

end ThinMatmul.Cascade.Compile.Guarded.Scales

