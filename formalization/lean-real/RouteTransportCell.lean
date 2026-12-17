import RouteTransport
import RouteProduct

namespace ThinMatmul.LiveCap.Inventory.Transport
open ReaderSwap ReaderResidue Copies
noncomputable section
open scoped Classical
universe u v
variable {A : Type} {B : Type} [Lean.Grind.CommRing A] [Lean.Grind.CommRing B]
  (g : Copies.Hom A B) {q : Bool} {N m : ℕ}
  {D : Digits N m} {k : Fin m} {T : D.Labels → Shape N}
  (f : Rounds D k T) (c : Safe D k) (b l : D.Labels)
  (eb : f.select b = some c.toChoice) (el : f.select l = some c.toChoice)
  (i : c.toChoice.active.shape.Point) (t : (c.child q).Point)

theorem inner (shared : ∀ v, v ≠ k → l v = b v) (rank : (l k).1 = q) :
    g.map ((f.split A).map (Layer.delta (later f c l el t)) (earlier f c b eb i)) =
      (f.split B).map (Layer.delta (later f c l el t)) (earlier f c b eb i) := by
  obtain ⟨a,o,r,z,flag,zi⟩ := c.toChoice.active.site.full l b shared (b k).1 rfl i
  obtain ⟨a',o',r',z',flag',zt⟩ := c.cover l l (fun _ _ => rfl) q rank t
  rw [← align_parent f c b l eb el i _ z a o r flag zi,
      ← align_child f c l el t z' a' o' r' flag' zt]
  by_cases hit : a' = a ∧ o' = o ∧ r' = r
  · obtain ⟨rfl,rfl,rfl⟩ := hit
    rw [c.entry,c.entry,corner]
  · have zero (R : Type _) [Lean.Grind.CommRing R] :
        (f.split R).map (Layer.delta (c.outgoing f l a' o' r' q z' el))
          (c.incoming f l a o r (b k).1 z el) = 0 :=
      Classical.byContradiction fun nz => hit (c.support f l _ _ _ _ _ _ _ _ _ _ el nz)
    rw [zero A,zero B,g.zero]

theorem value (z : Cell q) (rank : (z.l z.k).1 = q) :
    g.map (z.value A) = z.value B := by
  obtain ⟨N,m,D,k,T,f,c,b,l,eb,el,i,t⟩ := z
  change (l k).1 = q at rank
  unfold Cell.value
  dsimp only
  by_cases shared : ∀ v, v ≠ k → l v = b v
  · by_cases cut : i.1.val < rounded (D.second k) (D.n k) c.toChoice.activeSize
    · let r : c.toChoice.active.shape.Point := (⟨i.1.val,cut⟩,i.2)
      exact inner g f c b l eb el r t shared rank
    rw [tail f c b l eb el i t (Nat.le_of_not_gt cut),tail f c b l eb el i t (Nat.le_of_not_gt cut),g.zero]
  · have zero (R : Type _) [Lean.Grind.CommRing R] :
        (f.split R).map (Layer.delta (later f c l el t)) (original f c b eb i) = 0 :=
      Classical.byContradiction fun nz =>
        shared (f.fiber.routed (original f c b eb i) (later f c l el t) nz).1
    rw [zero A,zero B,g.zero]

theorem product (xs : List A) :
    g.map xs.prod = (xs.map g.map).prod := by
  induction xs with
  | nil => exact g.one
  | cons x xs ih => rw [List.map_cons,List.prod_cons,List.prod_cons,g.mul,ih]

theorem reading_map {s : ℕ} {j : PackedBranch.Job} {a : PackedBranch.Layout s j}
    {h : PackedHistory.Rank j.batch} (z : Cells a h)
    (rank : ∀ i, ((z i).l (z i).k).1 = PackedBranch.Parallel.Split.bits a.active h i) :
    g.map (reading a h A z) = reading a h B z := by
  rw [reading,reading,product,List.map_ofFn]
  congr 2
  funext i
  exact value g (z i) (rank i)

end
end ThinMatmul.LiveCap.Inventory.Transport
