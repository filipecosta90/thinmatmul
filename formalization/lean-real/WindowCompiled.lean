import WindowReading
import WindowOrient
set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxHeartbeats 1100000
namespace ThinMatmul.IntegralAlgebra.Recover
open MultiTensor (Tensor Restriction)
open PackedHistory (Batch Rank History)
open PackedRestriction (Node Tree)
attribute [local instance high] wired
variable {m P B s I H : ℕ} {hm : 0 < m} {w : Batch} {l r : List Batch}
    {T U C : Tensor (K hm)} {D : Rank w → Tensor (K hm)}

abbrev Compiled (P B : ℕ) (f : Tree l T C) :=
  Reading P B 0 T.xs C.xs (fun i => (f.run i).maps.left) ×
  Reading P B 1 T.ys C.ys (fun i => (f.run i).maps.right) ×
  Reading P B 2 T.zs C.zs (fun i => (f.run i).maps.out)

namespace Compiled

@[macro_inline] def transport {T' C' : Tensor (K hm)} {f : Tree l T C} {g : Tree l T' C'}
    (c : Compiled P B f) (x : T = T') (y : C = C') (e : HEq g f) : Compiled P B g := by
  subst T' C'
  exact (eq_of_heq e).symm ▸ c

@[macro_inline] def leaf {f : Restriction T C} (c : Routing f) : Compiled P B (Tree.leaf f) :=
  ⟨Reading.leaf c.1,Reading.leaf c.2.1,Reading.leaf c.2.2⟩

@[macro_inline] def prepend [DecidableEq U.X] [DecidableEq U.Y] [DecidableEq U.Z] {f : Tree l T C} {g : Restriction U T}
    (c : Compiled P B f) (r : Routing g) (nd : T.Distinct) :
    Compiled P B (f.prepend g) :=
  ⟨c.1.prepend r.1 nd.1,c.2.1.prepend r.2.1 nd.2.1,c.2.2.prepend r.2.2 nd.2.2⟩

@[macro_inline] def branch [DecidableEq T.X] [DecidableEq T.Y] [DecidableEq T.Z] {f : Node T D} {g : ∀ i, Tree l (D i) C}
    (c : Oriented P B f) (q : ∀ i, Compiled P B (g i)) (nd : ∀ i, (D i).Distinct) :
    Compiled P B (Tree.branch f g) :=
  ⟨Reading.branch c.1 (fun i => (q i).1) (fun i => (nd i).1),
    Reading.branch c.2.1 (fun i => (q i).2.1) (fun i => (nd i).2.1),
    Reading.branch c.2.2 (fun i => (q i).2.2) (fun i => (nd i).2.2)⟩

@[macro_inline] def append [DecidableEq T.X] [DecidableEq T.Y] [DecidableEq T.Z] {f : Tree l T U} {g : History l → Tree r U C}
    (c : Compiled P B f) (q : ∀ i, Compiled P B (g i)) (nd : U.Distinct) :
    Compiled P B (PackedBranch.append f g) :=
  ⟨c.1.append (fun i => (q i).1) nd.1,c.2.1.append (fun i => (q i).2.1) nd.2.1,
    c.2.2.append (fun i => (q i).2.2) nd.2.2⟩


end Compiled
end ThinMatmul.IntegralAlgebra.Recover
