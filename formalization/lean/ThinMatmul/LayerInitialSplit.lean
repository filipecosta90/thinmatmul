import ThinMatmul.LayerInitialHalves
import ThinMatmul.LayerTraceCompile

/-!
# Two interpolation passes on the initial families

Each pass transforms one half and treats the other as independent
copies. This halves the number of reserved digits without increasing
the unpadded volume. Both passes reuse every first form across yz.
-/

namespace ThinMatmul.Layer.Initial
open Lean.Grind ThinMatmul.Panel ThinMatmul.DisjointRecovery ThinMatmul.Interpolate
open ThinMatmul.MultiState
universe u
variable {K : Type u} [Field K] {s p : Nat}
  (G : Config s) (q : Fin p → K) (distinct : Function.Injective q)
  (live : 0 < G.copies ∧ 0 < G.xy ∧ 0 < G.zx) (hp : 0 < p)
  (r : Nat) (width : s = 2*r)

abbrev site := Fin G.copies × Fin G.xy × Fin G.zx
abbrev middle (G : Config s) (r p : Nat) := site G × Word r (Fin p) × Word r (Fin p)

def front : Pass K G.X (middle G r p) where
  T := site G × Word r (Fin p)
  enumeration := ((Schedule.fin _).pair ((Schedule.fin _).pair (Schedule.fin _))).pair
    (Power.alphabet p r)
  base := ((⟨0,live.1⟩,⟨0,live.2.1⟩,⟨0,live.2.2⟩),fun _ => ⟨0,hp⟩)
  p := p
  d := r
  m := p
  M := Power.interpolation q distinct
  place _ := id
  inj _ := fun _ _ e => e
  keep _ _ := true
  source t y := (t.1.1,t.1.2.1,t.1.2.2,view (join (width.trans (Nat.two_mul r)) t.2 y))
  pick z := ((z.1,z.2.1),z.2.2)

def back : Pass K (middle G r p) G.Wire where
  T := site G × Word r (Fin p)
  enumeration := ((Schedule.fin _).pair ((Schedule.fin _).pair (Schedule.fin _))).pair
    (Power.alphabet p r)
  base := ((⟨0,live.1⟩,⟨0,live.2.1⟩,⟨0,live.2.2⟩),fun _ => ⟨0,hp⟩)
  p := p
  d := r
  m := p
  M := Power.interpolation q distinct
  place _ := id
  inj _ := fun _ _ e => e
  keep _ _ := true
  source t x := (t.1,x,t.2)
  pick u :=
    let j := (pass G q distinct live hp).pick u
    let h := width.trans (Nat.two_mul r)
    ((j.1,lastHalf h j.2),firstHalf h j.2)

theorem split_eval :
    (back G q distinct live hp r width).eval ∘ (front G q distinct live hp r width).eval =
    (pass G q distinct live hp).eval := by
  funext v u
  let a := pass G q distinct live hp
  exact halves_sum (width.trans (Nat.two_mul r)) (Power.interpolation q distinct)
    (a.pick u).2 (fun x => v (a.source (a.pick u).1 x))

theorem front_small {W P A : Nat} (hw : r ≤ W) (fan : p ≤ P)
    (room : G.copies * (G.xy * G.zx) * p^s ≤ A) :
    (front G q distinct live hp r width).Small W P A := by
  refine ⟨hw,fan,?_⟩
  have sz : (Power.alphabet p r).size = p^r := by
    change (indices (Schedule.fin p) r).length = _
    rw [indices_size,Schedule.size_fin]
  simp only [front,Schedule.size_pair,Schedule.size_fin,sz]
  rw [Nat.mul_assoc _ (p^r),← Nat.pow_add,← Nat.two_mul,← width]
  exact room

theorem back_small {W P A : Nat} (hw : r ≤ W) (fan : p ≤ P)
    (room : G.copies * (G.xy * G.zx) * p^s ≤ A) :
    (back G q distinct live hp r width).Small W P A :=
  front_small G q distinct live hp r width hw fan room

end ThinMatmul.Layer.Initial
