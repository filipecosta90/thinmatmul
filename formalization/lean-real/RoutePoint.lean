import RouteActive
namespace ThinMatmul.PackedBranch.Parallel
open Lean.Grind ThinMatmul.MultiTensor ThinMatmul.MultiState
open PackedHistory (Batch Rank Active)
open PackedRestriction (Siblings Node)
open ScanCircuit (sumOn)
universe u
variable {K : Type u} [CommRing K] {X Y Z R : Type} {s t l I Q U V W v a b c r n : Nat}
  {T D A B : Tensor K} {w : Batch} {e : Bool}
noncomputable section
open scoped Classical

namespace Test
variable {G J : Config s} {d d' : Rank w → Config s} {q : Rank w} {z : K}


abbrev Raw (s : Nat) := Nat × Nat × Nat × (Fin s → Nat)

def raw (x : Coord I U V s) : Raw s := (x.1.val,x.2.1.val,x.2.2.1.val,x.2.2.2)

theorem raw_inj : Function.Injective (raw (I:=I) (U:=U) (V:=V) (s:=s)) := by
  intro x y e
  simp only [raw,Prod.mk.injEq] at e
  exact Prod.ext (Fin.ext e.1) (Prod.ext (Fin.ext e.2.1)
    (Prod.ext (Fin.ext e.2.2.1) e.2.2.2))

def reverse (x : Raw s) : Raw s := (x.1,x.2.2.1,x.2.1,x.2.2.2)

def At (xs : List X) (ys : List Y) (m : Y → X → K) (r : X → Raw s) (t : Y → Raw s)
    (i j : Raw s) (z : K) :=
  ∃ x ∈ xs, ∃ y ∈ ys, r x = i ∧ t y = j ∧ m y x = z

variable {i j : Raw s}

def AtX (g : View K G d) (q : Rank w) (i j : Raw s) (z : K) :=
  At (G.tensor K).xs ((d q).tensor K).xs (g q).left raw raw i j z

def AtY (g : View K G d) (q : Rank w) (i j : Raw s) (z : K) :=
  At (G.tensor K).ys ((d q).tensor K).ys (g q).right raw raw i j z

def AtZ (g : View K G d) (q : Rank w) (i j : Raw s) (z : K) :=
  At (G.tensor K).zs ((d q).tensor K).zs (g q).out raw raw i j z

theorem AtX.change {g : View K G d} {h : View K J d'}
    (p : AtX g q i j z) (old : G = J) (new : d = d') (eq : HEq h g) :
    AtX h q i j z := by
  subst J d'
  exact (eq_of_heq eq).symm ▸ p

theorem focus_at {j' : Job} {L : Dots} (f : Frame K j' L) (I : Nat) (α : Layout s j')
    (q : Rank j'.batch) (i j : Raw s)
    (p : AtX (turn j'.sw (sheet f.method.split f.method.pos α.active f.widths I
      (dotU j'.batch j'.sw f.entry) (dotW j'.batch j'.sw f.entry)
      (Nat.le_of_eq f.entry_eq.symm) α.split α.rest)) q i j z) :
    AtX (focus f I α) q i j z := by
  apply AtX.change p
  · exact (placed ..).trans (congrArg (fun v => config I v α.start) (by
      funext i
      unfold place
      split <;> simp_all))
  · funext h
    exact (placed ..).trans (congrArg (fun v => config I v (α.next h)) (f.leave_eq α h))
  · unfold focus sides
    exact (mp ..).trans (mp ..)

theorem mirror_left {g : View K G d} (p : AtX g q i j z) :
    AtX (reflect g) q (reverse i) (reverse j) z := by
  obtain ⟨x,hx,y,hy,rfl,rfl,e⟩ := p
  let a := mirror (K:=K) G
  let b := mirror (K:=K) (d q)
  refine ⟨a.x.move x,a.x.mem _ hx,b.x.move y,b.x.mem _ hy,rfl,rfl,?_⟩
  exact (hit b.x.inj hy (fun t => read _ a.x.move (a.x.move x) ((g q).left t))).trans
    ((hit a.x.inj hx ((g q).left y)).trans e)

theorem mirror_right {g : View K G d} (p : AtY g q i j z) :
    AtZ (reflect g) q (reverse i) (reverse j) z := by
  obtain ⟨x,hx,y,hy,rfl,rfl,e⟩ := p
  let a := mirror (K:=K) G
  let b := mirror (K:=K) (d q)
  refine ⟨a.z.move x,a.z.mem _ hx,b.z.move y,b.z.mem _ hy,rfl,rfl,?_⟩
  exact (hit b.z.inj hy (fun t => read _ a.z.move (a.z.move x) ((g q).right t))).trans
    ((hit a.z.inj hx ((g q).right y)).trans e)

theorem mirror_out {g : View K G d} (p : AtZ g q i j z) :
    AtY (reflect g) q (reverse i) (reverse j) z := by
  obtain ⟨x,hx,y,hy,rfl,rfl,e⟩ := p
  let a := mirror (K:=K) G
  let b := mirror (K:=K) (d q)
  refine ⟨a.y.move x,a.y.mem _ hx,b.y.move y,b.y.mem _ hy,rfl,rfl,?_⟩
  exact (hit b.y.inj hy (fun t => read _ a.y.move (a.y.move x) ((g q).out t))).trans
    ((hit a.y.inj hx ((g q).out y)).trans e)

end Test
end
end ThinMatmul.PackedBranch.Parallel
