import ChainRows

/-! A terminal crop costs one layer, including zeroing all omitted coordinates. -/
namespace ThinMatmul.ChainRows.Arrays
open IntegralAlgebra (K)
open MultiState (Config)
open PackedFourier (terminal live)
open GroupedRect.Combine (Block blocks blocks_nd)
noncomputable section
variable {m H n d C P Q B s I x y k : ℕ} {hm : 0 < m} {S X Y : Type}
  {xs : List X} {ys : List Y} {r : Arrays (K hm)}

def restrict (p : Ports H xs S) (ys : List Y) (f : Y → X) (inj : Function.Injective f)
    (hf : ∀ y, f y ∈ xs) : Ports H ys S :=
  ⟨fun z => p (z.1,⟨f z.2.1,hf _⟩),fun _ _ e => by
    have a := p.injective e
    exact Prod.ext (congrArg (fun i : Fin H × {x // x ∈ xs} => i.1) a)
      (Subtype.ext (inj (congrArg (fun i : Fin H × {x // x ∈ xs} => i.2.1) a)))⟩

set_option maxHeartbeats 600000 in
theorem terminal_run (G : Config s) (copies : I ≤ G.copies) (rows : x ≤ G.zx)
    (cols : y ≤ G.xy) (inner : k ≤ G.yz) (h : live G.factors)
    (i : r.Placed (G.tensor (K hm))) :
    ∃ j, Computes n d C P Q B wiring i j (terminal G copies rows cols inner h) := by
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
  let : DecidableEq (G.tensor (K hm)).X := inferInstanceAs (DecidableEq G.X)
  let : DecidableEq (G.tensor (K hm)).Y := inferInstanceAs (DecidableEq G.Y)
  let : DecidableEq (G.tensor (K hm)).Z := inferInstanceAs (DecidableEq G.Z)
  exact ⟨j,route _ i.x j.x blocks_nd a ax,route _ i.y j.y blocks_nd b by',
    route _ i.z j.z blocks_nd c cz⟩

end
end ThinMatmul.ChainRows.Arrays
