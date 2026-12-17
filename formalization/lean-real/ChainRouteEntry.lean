import ChainRouteSafe

/-! The two actual routed restrictions read exactly the entries of a
selected site's rounded matrix, in the two possible reader orientations. -/
namespace ThinMatmul.ReaderResidue.Safe
open Lean.Grind ReaderSwap
open PackedBranch.Parallel
universe u
variable {K : Type u} [CommRing K] {N m n h a b u₀ d : Nat} {D : Digits N m}
    {k : Fin m} {P : D.Labels → Shape N}
    {s t q : Bool}

def transport (e : s=t) (x : Local s q n) : Local t q n := by cases e; exact x

theorem corner_transport {hd : 0 < d} {base : Fin d}
    (e : s=t) (q w : Bool) (hn : 0 < n) (dv : d ∣ h) (r : Fine hd h base)
    (x : Local s q n) (z : Local s w n) :
    Site.corner K s q w hn dv r x z =
      Site.corner K t q w hn dv r (transport e x) (transport e z) := by
  subst t; rfl

variable (f : Rounds D k P) (c : Safe D k) (l : D.Labels)
    (i : Fin c.toChoice.active.shape.w) (j : Fin c.toChoice.active.shape.v)
    (r : c.toChoice.active.site.Residue)

def rep (hs : D.second k = s) : Fin (rounded s (D.n k) c.toChoice.activeSize) :=
  Fin.cast (congrArg (fun b => rounded b (D.n k) c.toChoice.activeSize) hs) j

theorem first_entry (hs : D.second k = false)
    (size : u₀+a = a1 false (D.n k)*c.toChoice.active.site.h)
    (q w : Bool) (x : Site.Row D k q) (z : Site.Row D k w)
    (e : f.select l = some c.toChoice) :
    let hn := D.pos k
    let hv := ready_rounded false (D.n k) c.toChoice.activeSize
    let crop := (round_loss hn false c.toChoice.activeSize).1
    let j' := c.rep j hs
    let z' := transport hs z
    (f.split K).map (Layer.delta (c.outgoing f l i j r q x e)) (c.incoming f l i j r w z e) =
      (((firstMove K hn c.toChoice.active.site.positive size).routed hn c.toChoice.activeSize).step q).maps.right
        (Site.firstChild hn size hv j' r.val q (transport hs x))
        (here (Nat.succ_mul _ _).symm r.val z'.2,unrouted hn hv crop (coordinate hn ⟨w,z'.1⟩,j')) := by
  intro hn hv crop j' z'
  exact (c.entry f l i j r q w x z e).trans
    ((corner_transport hs q w hn c.toChoice.active.site.div r x z).trans
      (Site.first_corner hn c.toChoice.active.site.positive size hv crop j'
        c.toChoice.active.site.div r q w (transport hs x) z').symm)

theorem second_entry (hs : D.second k = true)
    (size : b+a = D.n k*c.toChoice.active.site.h)
    (q w : Bool) (x : Site.Row D k q) (z : Site.Row D k w)
    (e : f.select l = some c.toChoice) :
    let hn := D.pos k
    let hv := ready_rounded true (D.n k) c.toChoice.activeSize
    let crop := (round_loss hn true c.toChoice.activeSize).1
    let j' := c.rep j hs
    let z' := transport hs z
    let len : b+c.toChoice.active.site.h+a = (D.n k+1)*c.toChoice.active.site.h := by
      rw [Nat.succ_mul,← size]; omega
    (f.split K).map (Layer.delta (c.outgoing f l i j r q x e)) (c.incoming f l i j r w z e) =
      (((secondMove K hn c.toChoice.active.site.positive size).routed hn c.toChoice.activeSize).step q).maps.out
        (Site.secondChild hn size hv j' r.val q (transport hs x))
        (here len r.val z'.2,unrouted hn hv crop (coordinate hn ⟨w,z'.1⟩,j')) := by
  intro hn hv crop j' z' len
  exact (c.entry f l i j r q w x z e).trans
    ((corner_transport hs q w hn c.toChoice.active.site.div r x z).trans
      (Site.second_corner hn c.toChoice.active.site.positive size hv crop j'
        c.toChoice.active.site.div r q w (transport hs x) z').symm)

end ThinMatmul.ReaderResidue.Safe
