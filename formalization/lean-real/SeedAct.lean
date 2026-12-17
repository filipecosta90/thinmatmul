import SeedRibbon
import ChainGroups

/-! Sparse programs for active restrictions. Each returned value
contains the program, the estimates and the row identity. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 900000
namespace ThinMatmul.ChainRows
open IntegralAlgebra (K)
open MultiTensor (Tensor Restriction delta mem_pair member)
variable {m H n d C P Q B hX : ℕ} {hm : 0 < m} {S X Y U : Type}
  {xs : List X} {ys : List Y} {us : List U} {s : Schedule S}
  {matrix : Bool} {w : Limit}

abbrev Executes (n d C P B : ℕ) (s : Schedule S) (matrix : Bool) (w : Limit)
    (p : Ports H xs S) (q : Ports H ys S) (f : Y → X → K hm) :=
  {a : Ribbon hm S P // a.Rated n d C B s matrix w ∧ Acts a.fs p q f}

namespace Arrays
variable {A D T : Tensor (K hm)} (r : Arrays (K hm))

structure Compiled (n d C P Q B hX : ℕ) (w : Limit) (f : Restriction A D) where
  x : ∀ u : ℕ, hX*u*A.xs.length ≤ r.sx.size → D.xs.length ≤ A.xs.length →
    ∀ (p : Ports (r.h*u) A.xs r.X) (q : Ports (r.h*u) D.xs r.X),
      Executes n d C P B r.sx r.track w p q f.maps.left
  y : ∀ u : ℕ, r.h*u*A.ys.length ≤ r.sy.size → D.ys.length ≤ A.ys.length →
    ∀ (p : Ports (r.h*u) A.ys r.Y) (q : Ports (r.h*u) D.ys r.Y),
      Executes n d C Q B r.sy false w p q f.maps.right
  z : ∀ u : ℕ, r.h*u*A.zs.length ≤ r.sz.size → D.zs.length ≤ A.zs.length →
    ∀ (p : Ports (r.h*u) A.zs r.Z) (q : Ports (r.h*u) D.zs r.Z),
      Executes n d C Q B r.sz false w p q f.maps.out

variable {r}

structure Printed (n d C P Q B : ℕ) (w : Limit) (a : r.Placed A) (b : r.Placed D)
    (f : Restriction A D) where
  x : Executes n d C P B r.sx r.track w a.x b.x f.maps.left
  y : Executes n d C Q B r.sy false w a.y b.y f.maps.right
  z : Executes n d C Q B r.sz false w a.z b.z f.maps.out

end Arrays
end ThinMatmul.ChainRows
namespace ThinMatmul.BudgetTransfer.Packed
open ChainRows GroupSize
open IntegralAlgebra (K Prepared padded_group)
open IntegralAlgebra.Initial (width radius reserve)
open SmoothOrders (Reserved lengthAt maxBits needed)
open PackedFourier (Ticket trace played loan)
open PackedBranch (Group Job Shapes batches)
open SingleRun (Three)
open ShortListScale (Φ)
variable {μ : ℕ} {plain : Bool}
variable {n d L C Q m p : ℕ} {a : Three n d μ}
  (b : Packed L a plain) {w : needed n a.lists → ℕ}
  (R : Reserved n (2^maxBits n) (lengthAt n a.lists) p m w)
  (choice : Group.Reader (K R.1))
def CompiledGroups (Q : ℕ) (fee : Ticket → Limit) (P : ℕ := IntegralAlgebra.Initial.width n) : Type :=
  ∀ {s : ℕ} {bs : List (List Job)} {U W : Shapes s}
    (g : Group s (n^50) bs (loan s n) U W) (hl : batches bs ∈ a.lists) (I : ℕ),
    Occurs g b.path.built.path → Regular U → 0 < SingleRun.issued n I (batches bs) →
    (b.arrays R.1).Compiled n d 7 P Q (n^29) ((radius n+1)^reserve n d)
      (fee ⟨s,bs⟩) (played g I (Nat.pow_pos (by have := b.path.built.hn; omega))
        (a.each (by have := b.path.built.hn; omega) b.path.built.hm
          b.path.built.hd b.path.built.hu hl).1 (padded_group R _ hl) choice)
end ThinMatmul.BudgetTransfer.Packed
