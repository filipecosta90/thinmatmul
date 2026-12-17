import WindowRouting
set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxHeartbeats 880000
namespace ThinMatmul.IntegralAlgebra.Recover
open VectorBranch (mpr_h mp_h)
open MultiTensor (Tensor)
open PackedBranch
open PackedHistory (Batch Active Rank)
open PackedRestriction (Siblings Node)
open MultiState (Config)
attribute [local instance high] wired
variable {m P B I Q V D s t d a b c r p : ℕ} {hm : 0 < m}
    {w : Batch} {R : Type} [DecidableEq R]


section
variable (G : Config s)
def dx : DecidableEq (G.tensor (K hm)).X := inferInstanceAs (DecidableEq G.X)
def dy : DecidableEq (G.tensor (K hm)).Y := inferInstanceAs (DecidableEq G.Y)
def dz : DecidableEq (G.tensor (K hm)).Z := inferInstanceAs (DecidableEq G.Z)
end

namespace Family
@[macro_inline] def swapped {G : Config s} {L : Rank w → Config s}
    {f : Siblings (G.tensor (K hm)) (fun h => (L h).tensor (K hm))}
    (c : Family P B d f) : Family P B d (swap f) := by
  have a : Family P B d (PackedBranch.reflect f) := ⟨c.1,c.2.2,c.2.1⟩
  letI := dx (hm:=hm) G.reflect
  letI := dy (hm:=hm) G.reflect
  letI := dz (hm:=hm) G.reflect
  apply Family.post
  · exact a.prepend (Routing.swapIn G) ⟨(G.distinct (K:=K hm)).1,(G.distinct (K:=K hm)).2.2,(G.distinct (K:=K hm)).2.1⟩
  · exact fun i => Routing.swapOut (L i)
  · exact fun i => ⟨((L i).distinct (K:=K hm)).1,((L i).distinct (K:=K hm)).2.2,((L i).distinct (K:=K hm)).2.1⟩
end Family

abbrev Oriented {T : Tensor (K hm)} {L : Rank w → Tensor (K hm)} (P B : ℕ) (f : Node T L) :=
  Spread P B w.s (w.held = 0) T.xs (fun i => (L i).xs) (fun i => (f.step i).maps.left) ×
  Spread P B w.s (w.held = 1) T.ys (fun i => (L i).ys) (fun i => (f.step i).maps.right) ×
  Spread P B w.s (w.held = 2) T.zs (fun i => (L i).zs) (fun i => (f.step i).maps.out)

namespace Oriented
theorem same {T T' : Tensor (K hm)} {L L' : Rank w → Tensor (K hm)}
    {f : Node T L} {g : Node T' L'} (x : T = T') (y : L = L')
    (e : HEq g f) : Oriented P B f = Oriented P B g := by
  subst T' L'
  rw [eq_of_heq e]

@[macro_inline] def transport {T T' : Tensor (K hm)} {L L' : Rank w → Tensor (K hm)}
    {f : Node T L} {g : Node T' L'} (c : Oriented P B f) (x : T = T') (y : L = L')
    (e : HEq g f) : Oriented P B g := cast (same x y e) c

variable {G : Config s} {L : Rank w → Config s}
    {f : Siblings (G.tensor (K hm)) (fun h => (L h).tensor (K hm))}

@[macro_inline] def rotate (c : Family P B w.s f) : Oriented P B (rotateNode f) := by
  unfold rotateNode
  split
  · rename_i h
    have q : Oriented P B (f.holdX h) := by simp [Oriented,h]; exact c
    exact transport q (by simp [PackedBranch.rotate,h])
      (by simp [PackedBranch.rotate,h]) (mpr_h ..)
  split
  · rename_i ne h
    have q : Oriented P B (f.holdY h) := by
      simp only [Oriented,h,show ((1 : Fin 3) = 0) = False by decide,
        show ((1 : Fin 3) = 2) = False by decide,eq_self]
      exact ⟨c.2.2,c.1,c.2.1⟩
    exact transport q (by simp [PackedBranch.rotate,h,Config.tensor_turn])
      (by simp [PackedBranch.rotate,h,Config.tensor_turn]) (mpr_h ..)
  · have h : w.held = 2 := by omega
    have q : Oriented P B (f.holdZ h) := by
      simp only [Oriented,h,show ((2 : Fin 3) = 0) = False by decide,
        show ((2 : Fin 3) = 1) = False by decide,eq_self]
      exact ⟨c.2.1,c.2.2,c.1⟩
    exact transport q (by simp [PackedBranch.rotate,h,Config.tensor_turn])
      (by simp [PackedBranch.rotate,h,Config.tensor_turn]) (mpr_h ..)

@[macro_inline] def orient (sw : Bool) (c : Family P B w.s f) : Oriented P B (orientNode sw f) := by
  cases sw
  · exact rotate c
  · exact rotate c.swapped



end Oriented
end ThinMatmul.IntegralAlgebra.Recover
