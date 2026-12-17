import ChainRouteTuple

/-! A retained column in a window has a physical child address at
every preceding split. Remainders from any earlier split are absent. -/
namespace ThinMatmul
namespace ReaderResidue.Safe
variable {N m : Nat} {D : Digits N m} {k : Fin m} {P : D.Labels → Shape N}

private theorem replace_flag (c : Safe D k) (f : Rounds D k P)
    (l y : D.Labels) (h : y = l)
    (ey : f.select y = some c.toChoice) (e : f.select l = some c.toChoice)
    (j : c.toChoice.base.Point) :
    (⟨y,(f.prior y _ ey).put j⟩ : Fiber.Space P) =
      ⟨l,(f.prior l _ e).put j⟩ := by
  subst y
  rfl

theorem physical (c : Safe D k) (f : Rounds D k P)
    (l : D.Labels) (e : f.select l = some c.toChoice)
    (u : Bool) (eq : (l k).fst = u) (p : (c.child u).Point) :
    ∃ i j r x, c.toChoice.active.site.flag l j u = l ∧
      c.sent i j r u x = p ∧
      c.outgoing f l i j r u x e = (⟨l,(f.prior l _ e).put ((c.chart u).put p)⟩ : Fiber.Space P) := by
  obtain ⟨i,j,r,x,h,rfl⟩ := c.cover l l (fun _ _ => rfl) u eq p
  refine ⟨i,j,r,x,h,rfl,?_⟩
  unfold outgoing

  exact c.replace_flag f l _ h (c.flag_select f l j u e) e _

end ReaderResidue.Safe
namespace ReaderPolicy.Setup
open Lean.Grind BlockVariance BlockVariance.Reader ReaderResidue
universe u
variable {K : Type u} [CommRing K] {N : Nat}
    {l : List (Reader K N)} {a : Reader K N}
    (s : Setup l) (q : Word l) (u : s.Returned q) (i : Cursor a l)

theorem land_prefix (t : Nat) (h : t ≤ a.m) :
    ∃ y : (s.snapshot i q t).now.Point,
      i.read (s.land q u) = ⟨i.label q, (s.snapshot i q t).chart.put y⟩ := by
  let j := ((s.charts q i).chart.put (Charts.get q (s.charts q) u i))
  cases e : (s.snapshot i q t).chart.get j with
  | none =>
    have g : (s.charts q i).chart.get j = none :=
      Snapshot.stays (s.full i q) (s.full_fits i q) (i.label q) t _ j e h
    unfold j at g; rw [Chart.left] at g
    contradiction
  | some y =>
    refine ⟨y,?_⟩
    rw [(s.snapshot i q t).chart.right j y e]
    exact Charts.read_land q _ u i

theorem land_address (k : Fin a.m) (c : Safe a.D k) (h : s.pick i k q = some c) :
    let b := (i.label q k).fst
    ∃ i' j r x, c.toChoice.active.site.flag (i.label q) j b = i.label q ∧
      i.read (s.land q u) = c.outgoing (s.rounds i k q) (i.label q) i' j r b x (s.selected i k q c h) := by
  have live := s.land_prefix q u i (k.val+1) k.isLt
  rw [s.chart_step i k q c h] at live
  obtain ⟨p,ep⟩ := live
  obtain ⟨i',j,r,x,hj,_,hx⟩ := c.physical (s.rounds i k q) (i.label q)
    (s.selected i k q c h) _ rfl p
  exact ⟨i',j,r,x,hj,ep.trans hx.symm⟩

end ReaderPolicy.Setup
end ThinMatmul
