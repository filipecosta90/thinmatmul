import SeedMove
set_option maxHeartbeats 1100000
set_option maxRecDepth 5500
set_option autoImplicit false
namespace ThinMatmul.ChainRows.Arrays
open scoped ThinMatmul.ChainRows.MoverEq
open IntegralAlgebra (K)
open MultiState (Config)
open PackedFourier (terminal live)
open GroupedRect.Combine (Block blocks blocks_nd)
variable {m H n d C P Q B s I x y k : ℕ} {hm : 0 < m} {S X Y : Type}
  {xs : List X} {ys : List Y} {r : Arrays (K hm)}
  [DecidableEq r.X] [DecidableEq r.Y] [DecidableEq r.Z]
def endRun (G : Config s) (copies : I ≤ G.copies) (rows : x ≤ G.zx)
    (cols : y ≤ G.xy) (inner : k ≤ G.yz) (h : live G.factors)
    (i : r.Placed (G.tensor (K hm))) :
    Σ j : r.Placed (OuterBlocks.simultaneous (K hm) I x y k),
      {t : Triple r P Q // Runs t n d C B wiring i j (terminal G copies rows cols inner h)} := by
  let a : GroupedRect.Combine.Block I x y → G.X := fun i =>
    (Fin.castLE copies i.1,Fin.castLE cols i.2.2,Fin.castLE rows i.2.1,fun _ => 0)
  let b : GroupedRect.Combine.Block I y k → G.Y := fun j =>
    (Fin.castLE copies j.1,Fin.castLE inner j.2.2,Fin.castLE cols j.2.1,fun _ => 0)
  let c : GroupedRect.Combine.Block I x k → G.Z := fun o =>
    (Fin.castLE copies o.1,Fin.castLE rows o.2.1,Fin.castLE inner o.2.2,fun _ => 0)
  have ax : Function.Injective a := by
    rintro ⟨i,u,v⟩ ⟨j,w,z⟩
    simp [a]; tauto
  have by' : Function.Injective b := by
    rintro ⟨i,u,v⟩ ⟨j,w,z⟩
    simp [b]; tauto
  have cz : Function.Injective c := by
    rintro ⟨i,u,v⟩ ⟨j,w,z⟩
    simp [c]
  let j : r.Placed (OuterBlocks.simultaneous (K hm) I x y k) :=
    ⟨restrict i.x _ a ax (fun _ => MultiState.scheduled.mpr (fun i => (h i).1)),
     restrict i.y _ b by' (fun _ => MultiState.scheduled.mpr (fun i => (h i).2.1)),
     restrict i.z _ c cz (fun _ => MultiState.scheduled.mpr (fun i => (h i).2.2))⟩
  let rx := send (hm:=hm) (n:=n) (d:=d) (C:=C) (P:=P) (B:=B) (matrix:=r.track) r.sx i.x j.x blocks_nd a ax
  let ry := send (hm:=hm) (n:=n) (d:=d) (C:=C) (P:=Q) (B:=B) (matrix:=false) r.sy i.y j.y blocks_nd b by'
  let rz := send (hm:=hm) (n:=n) (d:=d) (C:=C) (P:=Q) (B:=B) (matrix:=false) r.sz i.z j.z blocks_nd c cz
  exact ⟨j,⟨rx.val,ry.val,rz.val⟩,rx.property,ry.property,rz.property⟩

def startRun (G : Config s) (i j : r.Placed (G.tensor (K hm))) :
    {t : Triple r P Q // Runs t n d C B wiring i j (@MultiTensor.Restriction.pass (K hm) _ _ (Classical.typeDecidableEq _) (Classical.typeDecidableEq _) (Classical.typeDecidableEq _) (Config.distinct G))} := by
  have nd := Config.distinct G (K:=K hm)
  let rx := send (hm:=hm) (n:=n) (d:=d) (C:=C) (P:=P) (B:=B) (matrix:=r.track) r.sx i.x j.x nd.1 id Function.injective_id
  let ry := send (hm:=hm) (n:=n) (d:=d) (C:=C) (P:=Q) (B:=B) (matrix:=false) r.sy i.y j.y nd.2.1 id Function.injective_id
  let rz := send (hm:=hm) (n:=n) (d:=d) (C:=C) (P:=Q) (B:=B) (matrix:=false) r.sz i.z j.z nd.2.2 id Function.injective_id
  exact ⟨⟨rx.val,ry.val,rz.val⟩,adjust (e':=Classical.typeDecidableEq _) rx.property,adjust (e':=Classical.typeDecidableEq _) ry.property,adjust (e':=Classical.typeDecidableEq _) rz.property⟩

end ThinMatmul.ChainRows.Arrays
