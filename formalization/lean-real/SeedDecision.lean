import SeedJoin
set_option autoImplicit false
namespace ThinMatmul.ChainRows.MoverEq
open MultiState (Config)
open MultiTensor (Tensor)
open IntegralAlgebra (K)
variable {m : ℕ} {hm : 0 < m} {s : ℕ}
scoped instance decideConfigX (G : Config s) : DecidableEq (G.tensor (K hm)).X :=
  inferInstanceAs (DecidableEq G.X)
scoped instance decideConfigY (G : Config s) : DecidableEq (G.tensor (K hm)).Y :=
  inferInstanceAs (DecidableEq G.Y)
scoped instance decideConfigZ (G : Config s) : DecidableEq (G.tensor (K hm)).Z :=
  inferInstanceAs (DecidableEq G.Z)
scoped instance decideProductX (A D : Tensor (K hm)) [DecidableEq A.X] [DecidableEq D.X] :
    DecidableEq (A.prod D).X := inferInstanceAs (DecidableEq (A.X × D.X))
scoped instance decideProductY (A D : Tensor (K hm)) [DecidableEq A.Y] [DecidableEq D.Y] :
    DecidableEq (A.prod D).Y := inferInstanceAs (DecidableEq (A.Y × D.Y))
scoped instance decideProductZ (A D : Tensor (K hm)) [DecidableEq A.Z] [DecidableEq D.Z] :
    DecidableEq (A.prod D).Z := inferInstanceAs (DecidableEq (A.Z × D.Z))
scoped instance decidePortionX {l t : ℕ} (F : PackedBranch.Shapes l) (E : PackedBranch.Shapes t)
    (I : ℕ) (A U : PackedBranch.Dots) :
    DecidableEq (PackedFourier.portion (K hm) I A U F E).X :=
  decideProductX ((PackedBranch.config I A F).tensor (K hm)) ((PackedBranch.config 1 U E).tensor (K hm))
scoped instance decidePortionY {l t : ℕ} (F : PackedBranch.Shapes l) (E : PackedBranch.Shapes t)
    (I : ℕ) (A U : PackedBranch.Dots) :
    DecidableEq (PackedFourier.portion (K hm) I A U F E).Y :=
  decideProductY ((PackedBranch.config I A F).tensor (K hm)) ((PackedBranch.config 1 U E).tensor (K hm))
scoped instance decidePortionZ {l t : ℕ} (F : PackedBranch.Shapes l) (E : PackedBranch.Shapes t)
    (I : ℕ) (A U : PackedBranch.Dots) :
    DecidableEq (PackedFourier.portion (K hm) I A U F E).Z :=
  decideProductZ ((PackedBranch.config I A F).tensor (K hm)) ((PackedBranch.config 1 U E).tensor (K hm))
end ThinMatmul.ChainRows.MoverEq

namespace ThinMatmul.ChainRows
open IntegralAlgebra (K)
open MultiTensor (delta)
theorem adjust {m n d C B P H : ℕ} {hm : 0 < m} {X Y S : Type} {xs : List X} {ys : List Y}
    {s : Schedule S} {w : Limit} {matrix : Bool} {t : Ribbon hm S P}
    {p : Ports H xs S} {q : Ports H ys S} {f : Y → X}
    {e e' : DecidableEq X}
    (h : t.Rated n d C B s matrix w ∧ Acts t.fs p q (fun y x => @delta X (K hm) _ e (f y) x)) :
    t.Rated n d C B s matrix w ∧ Acts t.fs p q (fun y x => @delta X (K hm) _ e' (f y) x) := by
  rw [Subsingleton.elim e' e]
  exact h
end ThinMatmul.ChainRows
