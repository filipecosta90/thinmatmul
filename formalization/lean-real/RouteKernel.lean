import RoutePairs
import ChainRouteRaw
import ChainRouteCoverage

namespace ThinMatmul.LiveCap.Inventory

open PackedBranch (Job)
open PackedBranch.Parallel ReaderSwap ReaderResidue
open scoped Classical
noncomputable section
universe u
variable {R : Type u} [Lean.Grind.CommRing R] {j : Job}
  {n W H L : ℕ} {s q : Bool}

abbrev Code := ℕ × Bool × ℕ × ℕ

def oldCode (x : Fin L × Digit s n × Fin W) : Code :=
  (x.1.val,x.2.1.1,x.2.1.2.val,x.2.2.val)

def newCode (q : Bool) (y : Fin L × Fin H × Fin W) : Code :=
  (y.1.val,q,y.2.1.val,y.2.2.val)

theorem oldCode_inj : Function.Injective (oldCode (L:=L) (s:=s) (n:=n) (W:=W)) := by
  rintro ⟨x,⟨u,i⟩,t⟩ ⟨y,⟨v,k⟩,r⟩ eq
  simp only [oldCode, Prod.mk.injEq] at eq
  obtain ⟨h,rfl,j,k⟩ := eq
  exact Prod.ext (Fin.ext h) (Prod.ext (congrArg (Sigma.mk _) (Fin.ext j)) (Fin.ext k))

theorem newCode_inj (q : Bool) :
    Function.Injective (newCode (L:=L) (H:=H) (W:=W) q) := by
  rintro ⟨x,i,t⟩ ⟨y,k,r⟩ eq
  simp only [newCode, Prod.mk.injEq] at eq
  exact Prod.ext (Fin.ext eq.1) (Prod.ext (Fin.ext eq.2.2.1) (Fin.ext eq.2.2.2))

abbrev PrevY (u : Method R j) (W : ℕ) := Fin (j.b+j.r) × Digit u.second u.n × Fin W
abbrev NextY (u : Method R j) (W : ℕ) (q : Bool) :=
  Fin (if q then j.c+j.a else j.b) × Mark u.second q u.n (rounded u.second u.n W)

def kernelY (u : Method R j) (W : ℕ) (q : Bool) (y : NextY u W q) (x : PrevY u W) :=
  ((u.split.routed u.pos W).step q).maps.right y x

theorem realizeY (u : Method R j)
    (hn : 0 < n) (hr : 0 < j.r) (count : p false n = j.p+1) (size : j.b = n*j.r)
    (canon : u = Method.first _ hn hr count size)
    (hh : 0 < H) (eq : j.r = H) (sz : j.c+j.a = a1 false n*H)
    (V : ℕ) (wid : W = V)
    (y : NextY u W q) (x : PrevY u W)
    (y' : Fin (if q then j.c+j.a else n*H) × Mark false q n (rounded false n V))
    (x' : Fin (n*H+H) × Digit false n × Fin V)
    (post : newCode q y = newCode q y') (pre : oldCode x = oldCode x') :
    kernelY u W q y x = (((firstMove R hn hh sz).routed hn V).step q).maps.right y' x' := by
  subst u V
  obtain ⟨batch,sw,p,a,b,c,r,dim⟩ := j
  dsimp only at size eq
  subst r b
  have sy : y = y' := newCode_inj q post
  have sx : x = x' := oldCode_inj pre
  subst y' x'
  rfl


abbrev PrevZ (u : Method R j) (W : ℕ) := Fin (j.b+j.r+j.a) × Digit u.second u.n × Fin W
abbrev NextZ (u : Method R j) (W : ℕ) (q : Bool) :=
  Fin (if q then j.c else j.b+j.a) × Mark u.second q u.n (rounded u.second u.n W)

def kernelZ (u : Method R j) (W : ℕ) (q : Bool) (y : NextZ u W q) (x : PrevZ u W) :=
  ((u.split.routed u.pos W).step q).maps.out y x

theorem realizeZ (u : Method R j)
    (hn : 0 < n) (hr : 0 < j.r) (count : p true n = j.p+1) (size : j.c = n*j.r)
    (canon : u = Method.last _ hn hr count size)
    (hh : 0 < H) (eq : j.r = H) (sz : j.b+j.a = n*H)
    (V : ℕ) (wid : W = V)
    (y : NextZ u W q) (x : PrevZ u W)
    (y' : Fin (if q then n*H else j.b+j.a) × Mark true q n (rounded true n V))
    (x' : Fin (j.b+H+j.a) × Digit true n × Fin V)
    (post : newCode q y = newCode q y') (pre : oldCode x = oldCode x') :
    kernelZ u W q y x = (((secondMove R hn hh sz).routed hn V).step q).maps.out y' x' := by
  subst u V
  obtain ⟨batch,sw,p,a,b,c,r,dim⟩ := j
  dsimp only at size eq
  subst r c
  have sy : y = y' := newCode_inj q post
  have sx : x = x' := oldCode_inj pre
  subst y' x'
  rfl


end
end ThinMatmul.LiveCap.Inventory
