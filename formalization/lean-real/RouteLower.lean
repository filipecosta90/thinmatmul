import RouteKernel

namespace ThinMatmul.LiveCap.Inventory

open PackedBranch (Job)
open PackedBranch.Parallel ReaderSwap ReaderResidue
open scoped Classical
noncomputable section
universe u
variable {R : Type u} [Lean.Grind.CommRing R] {j : Job}
  {N m W : ℕ} {q : Bool} {D : Digits N m} {k : Fin m} {T : D.Labels → Shape N}

def record (k : Fin m) (x : D.Labels) {p : Shape N} (t : p.Point) : Code :=
  (t.2.2.val.val,(x k).1,(x k).2.val,t.1.val)

variable (f : Rounds D k T) (c : Safe D k) (b l : D.Labels)
    (eb : f.select b = some c.toChoice) (el : f.select l = some c.toChoice)
    (i : c.toChoice.active.shape.Point) (t : (c.child q).Point)

def earlier (e : f.select b = some c.toChoice) (i : c.toChoice.active.shape.Point) :
    Fiber.Space T := ⟨b,(f.prior b _ e).put (c.toChoice.chart.put i)⟩

def later (e : f.select l = some c.toChoice) (t : (c.child q).Point) :
    Fiber.Space T := ⟨l,(f.prior l _ e).put ((c.chart q).put t)⟩

theorem align_parent (v : Bool) (r : Site.Row D k v)
    (a : Fin c.toChoice.active.shape.w) (o : Fin c.toChoice.active.shape.v)
    (p : c.toChoice.active.site.Residue)
    (eq : c.toChoice.active.site.flag l o v = b)
    (pos : c.toChoice.active.site.localPoint a o p v r = i) :
    c.incoming f l a o p v r el = earlier f c b eb i := by
  subst b i
  rfl

theorem align_child (r : Site.Row D k q)
    (a : Fin c.toChoice.active.shape.w) (o : Fin c.toChoice.active.shape.v)
    (p : c.toChoice.active.site.Residue)
    (eq : c.toChoice.active.site.flag l o q = l)
    (pos : c.sent a o p q r = t) :
    c.outgoing f l a o p q r el = later f c l el t := by
  subst t
  have move (l' : D.Labels) (e : f.select l' = some c.toChoice) (hl : l' = l) :
      later f c l' e (c.sent a o p q r) = later f c l el (c.sent a o p q r) := by
    subst l'; rfl
  exact move _ _ eq


theorem lowerY (u : Method R j)
    (hs : D.second k = false) (hr : 0 < j.r)
    (count : p false (D.n k) = j.p+1)
    (size : j.b = D.n k*j.r)
    (canon : u = Method.first _ (D.pos k) hr count size)
    (eq : j.r = c.toChoice.active.site.h) (wid : W = c.toChoice.activeSize)
    (shared : ∀ v, v ≠ k → l v = b v)
    (rank : (l k).1 = q) (y : NextY u W q) (x : PrevY u W)
    (post : newCode q y = record (D:=D) k l t)
    (pre : oldCode x = record (D:=D) k b i) :
    (f.split R).map (Layer.delta (later f c l el t)) (earlier f c b eb i) =
      if t.2.1.val = i.2.1.val then kernelY u W q y x else 0 := by
  have sz : j.c+j.a = a1 false (D.n k)*c.toChoice.active.site.h := by
    have e := j.size
    rw [← count,p,Nat.add_mul,size,eq] at e
    
    omega
  have len : D.n k*c.toChoice.active.site.h+c.toChoice.active.site.h =
      (D.n k+1)*c.toChoice.active.site.h := by
    rw [Nat.succ_mul]
  obtain ⟨a,o,r,z,flag,zi⟩ := c.toChoice.active.site.full l b shared (b k).1 rfl i
  obtain ⟨a',o',r',z',flag',zt⟩ := c.cover l l (fun _ _ => rfl) q rank t
  rw [← align_parent f c b l eb el i _ z a o r flag zi,
      ← align_child f c l el t z' a' o' r' flag' zt,
      c.first_all f l a' a o' o r' r hs sz]
  have par := c.raw_parent l a o r hs len (b k).1 z
  have ch := c.raw_first l a' o' r' hs sz q z'
  dsimp only at par ch
  rw [zi,flag] at par
  rw [zt,flag'] at ch
  have pass : t.2.1.val = i.2.1.val ↔ a' = a := by
    rw [ch.2.2.2.2,par.2.2.2.2,Fin.val_inj]
  simp only [pass]
  split
  · symm
    refine realizeY u (D.pos k) hr count size canon c.toChoice.active.site.positive
      eq sz _ wid y x _ _ (post.trans ?_) (pre.trans ?_)
    · unfold newCode record
      exact Prod.ext ch.1.symm (Prod.ext ch.2.1.symm
        (Prod.ext ch.2.2.1.symm ch.2.2.2.1.symm))
    · unfold oldCode record
      exact Prod.ext par.1.symm (Prod.ext par.2.1.symm
        (Prod.ext par.2.2.1.symm par.2.2.2.1.symm))
  · rfl


theorem lowerZ (u : Method R j)
    (hs : D.second k = true) (hr : 0 < j.r)
    (count : p true (D.n k) = j.p+1)
    (size : j.c = D.n k*j.r)
    (canon : u = Method.last _ (D.pos k) hr count size)
    (eq : j.r = c.toChoice.active.site.h) (wid : W = c.toChoice.activeSize)
    (shared : ∀ v, v ≠ k → l v = b v)
    (rank : (l k).1 = q) (y : NextZ u W q) (x : PrevZ u W)
    (post : newCode q y = record (D:=D) k l t)
    (pre : oldCode x = record (D:=D) k b i) :
    (f.split R).map (Layer.delta (later f c l el t)) (earlier f c b eb i) =
      if t.2.1.val = i.2.1.val then kernelZ u W q y x else 0 := by
  have sz : j.b+j.a = D.n k*c.toChoice.active.site.h := by
    have e := j.size
    rw [← count,p,Nat.add_mul,size,eq] at e
    change D.n k*c.toChoice.active.site.h + D.n k*c.toChoice.active.site.h = _ at e
    omega
  have len : j.b+c.toChoice.active.site.h+j.a =
      (D.n k+1)*c.toChoice.active.site.h := by
    rw [Nat.succ_mul]; omega
  obtain ⟨a,o,r,z,flag,zi⟩ := c.toChoice.active.site.full l b shared (b k).1 rfl i
  obtain ⟨a',o',r',z',flag',zt⟩ := c.cover l l (fun _ _ => rfl) q rank t
  rw [← align_parent f c b l eb el i _ z a o r flag zi,
      ← align_child f c l el t z' a' o' r' flag' zt,
      c.second_all f l a' a o' o r' r hs sz]
  have par := c.raw_parent l a o r hs len (b k).1 z
  have ch := c.raw_second l a' o' r' hs sz q z'
  dsimp only at par ch
  rw [zi,flag] at par
  rw [zt,flag'] at ch
  have pass : t.2.1.val = i.2.1.val ↔ a' = a := by
    rw [ch.2.2.2.2,par.2.2.2.2,Fin.val_inj]
  simp only [pass]
  split
  · symm
    refine realizeZ u (D.pos k) hr count size canon c.toChoice.active.site.positive
      eq sz _ wid y x _ _ (post.trans ?_) (pre.trans ?_)
    · unfold newCode record
      exact Prod.ext ch.1.symm (Prod.ext ch.2.1.symm
        (Prod.ext ch.2.2.1.symm ch.2.2.2.1.symm))
    · unfold oldCode record
      exact Prod.ext par.1.symm (Prod.ext par.2.1.symm
        (Prod.ext par.2.2.1.symm par.2.2.2.1.symm))
  · rfl


end
end ThinMatmul.LiveCap.Inventory
