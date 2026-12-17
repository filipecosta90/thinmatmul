import AddressChartRibbon

/-! The layout and its inverse use the same schedule, including the
unused digit banks. The bound is independent of the copy parameter I. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
namespace ThinMatmul.LiveChart.Cost
open PackedBranch (Job Dots Shapes Plan)
open LiveCap (Site Marked Stamp)
open LiveCap.Inventory
open BlockVariance (Tuple Move)
open ReaderResidue (Digits)
open Adaptive (cfg)
open Cascade.Compile (Poly)
variable {n d s N I m : ℕ} {V : Dots} {jobs : List Job} {F G : Shapes s}
    {q : Plan s jobs F G} {u : Site n d s jobs V} {z : Adaptive}
    {es : List Stamp} {X Y Z W : Type}

attribute [local csimp] layout_eq ribbon_eq
variable {o : Cut.Order u F}

def compile (a : Room u N) (o : Cut.Order u F) (I : ℕ) (mark : Marked (cfg n z) u.chunk q) :
    Program (layout o I z) :=
  let first : Program (bare u I F) := ⟨bare u I F,s+8,rfl⟩
  let unit : Program (Equiv.refl (Fin (u.passive I F))) := ⟨Equiv.refl _,1,rfl⟩
  ((first.next (openRows a I mark)).next ((arrange o).both unit)).reverse

def layoutFee (N : ℕ) := 2*N + openFee N + 2*N*pieceFee N + 32

theorem layout_bound (a : Room u N) (o : Cut.Order u F) (I : ℕ)
    (mark : Marked (cfg n z) u.chunk q) :
    (compile a o I mark).fee ≤ layoutFee N := by
  have x := a.roots
  have y := arrange_le a o
  have w := open_bound a I mark
  simp only [compile,Program.next,Program.both,Program.reverse,layoutFee]
  omega

theorem layout_poly {g : ℕ → ℕ} (n : Poly g) : Poly (fun i => layoutFee (g i)) := by
  have c := Poly.constant
  have a := (c 2).mul n
  have q := (n.power 2).add (c 1)
  have t := ((q.mul q).mul ((n.power 94).add (c 1))).add (c 1)
  have e := (c 64).mul (t.power 4)
  have r : Poly (fun i => Address.rows (g i)) := (a.add (c 1)).mul (e.add (c 8))
  have d : Poly (fun i => Address.reserve (g i)) := ((((n.power 20).add (c 1)).mul
    (r.add (c 6))).add ((a.add (c 1)).mul (r.add (c 8)))).add (c 6)
  have nt := (n.power 20).add (c 1)
  have ct := a.add (c 1)
  have l : Poly (fun i => openFee (g i)) :=
    ((((c 8).mul d).add r).add (((c 8).mul ct).mul nt)).add (c 256)
  have word := (a.mul (n.power 20)).add (c 1)
  have part : Poly (fun i => pieceFee (g i)) :=
    ((((((c 16).mul (ct.mul nt)).add (word.mul ((c 16).mul word))).add
       (c 1)).add ((c 4).mul nt)).add ((c 4).mul word)).add (c 12)
  exact ((a.add l).add (a.mul part)).add (c 32)

theorem layout_exact (o : Cut.Order u F) (I : ℕ)
    (mark : Marked (cfg n z) u.chunk q) (space : 2^(n*d) ≤ N) :
    let t := compile (fit u mark space) o I mark
    t.out = layout o I z ∧ t.out.symm = (layout o I z).symm ∧ t.fee ≤ layoutFee N :=
  ⟨(compile (fit u mark space) o I mark).law,congrArg Equiv.symm (compile (fit u mark space) o I mark).law,layout_bound (fit u mark space) o I mark⟩

end ThinMatmul.LiveChart.Cost
