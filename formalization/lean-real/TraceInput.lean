import CatalogTriples
import StraightCatalogWork
import RamFlatGrowth

/-! Simultaneous bounds for the actual dimensions, terms, extra
forms and all three signed gate lists of a trial. The position in
the search is arbitrary. -/
namespace ThinMatmul.Cascade.Compile
open BudgetTransfer ShortListScale Straight
variable {n q d N a b u v i j h w L D m : ℕ} {ρ A : ℝ}

def limit (D N : ℕ) := N^(2+4*D)

structure Small (g : Realized n q L ρ A) (u v D N : ℕ) (fit : q ≤ u*v) : Prop where
  positive : 1 ≤ limit D N
  panel : u ≤ limit D N ∧ v ≤ limit D N
  sizes : g.F.x ≤ limit D N ∧ g.F.y ≤ limit D N ∧ g.F.k ≤ limit D N
  terms : g.F.e ≤ limit D N ∧ g.F.t ≤ limit D N
  cost : (g.batch u v fit).val.first.cost ≤ limit D N ∧
      (g.batch u v fit).val.right.cost ≤ limit D N ∧
      (g.batch u v fit).val.decode.cost ≤ limit D N

theorem small (deg : Degree n L A D) (g : Realized n q L ρ A)
    (lo : 0 ≤ ρ) (hi : ρ ≤ 1) (pos : 0 ≤ A) (large : Φ n ≤ q)
    (room : 2^q ≤ N) (hu : u ≤ N) (hv : v ≤ N) (fit : q ≤ u*v) :
    Small g u v D N fit := by
  have hp : 0 < N := (Nat.two_pow_pos _).trans_le room
  have high : N ≤ limit D N := Nat.le_self_pow (by omega) _
  have a : N^D ≤ limit D N := Nat.pow_le_pow_right hp (by omega)
  have b : N^(4*D) ≤ limit D N := Nat.pow_le_pow_right hp (by omega)
  obtain ⟨_,x,y,k⟩ := g.dimensions deg lo hi room
  obtain ⟨t,e⟩ := g.dictionary deg lo hi pos large room
  have now := g.emitted deg lo hi pos large room hu hv fit
  let p := g.batch u v fit
  obtain ⟨b₁,b₂,b₃,_,_⟩ := p.property
  change (Emit.lower p.val.first).gates.length ≤ limit D N ∧
    (Emit.lower p.val.right).gates.length + (Emit.lower p.val.decode).gates.length ≤ N^(4*D) at now
  rw [(Emit.lower_spec _ b₁).1,(Emit.lower_spec _ b₂).1,(Emit.lower_spec _ b₃).1] at now
  exact ⟨hp.trans_le high,⟨hu.trans high,hv.trans high⟩,⟨x.trans a,y.trans a,k.trans a⟩,
    ⟨e.trans b,t.trans b⟩,now.1,(Nat.le_add_right ..).trans (now.2.trans b),
    (Nat.le_add_left ..).trans (now.2.trans b)⟩

end ThinMatmul.Cascade.Compile
