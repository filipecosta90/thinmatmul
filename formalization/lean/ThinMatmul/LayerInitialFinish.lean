import ThinMatmul.LayerInitialSplit
import ThinMatmul.LayerInitialPlan

/-!
# Closing a first-input trace

Any trace implementing the restrictions on X is completed by two
interpolation passes, independently of the starting yz width. The
compiled chain implements all the first forms of the plan.
-/

namespace ThinMatmul.Layer.Initial
open Lean.Grind ThinMatmul.MultiState ThinMatmul.MultiTerminal ThinMatmul.ScanCircuit
universe u
variable {K : Type u} [Field K] {s p d b k W P A : Nat}
  (G H : Config s) (q : Fin p → K) (distinct : Function.Injective q)
  (large : ∀ i, (G.factors i).need ≤ p) (steps : History K G H)
  (hd : d ≤ H.copies) (hx : b ≤ H.xy) (hz : b ≤ H.zx) (hk : k ≤ H.yz)
  (pos : ∀ i, 0 < (H.factors i).x ∧ 0 < (H.factors i).y ∧ 0 < (H.factors i).z)
  (live : 0 < G.copies ∧ 0 < G.xy ∧ 0 < G.zx) (hp : 0 < p)
  (r : Nat) (width : s = 2*r) (a : Trace K (Copies.XIndex d b) G.X)

include live hp width in
theorem finish (allX : ∀ i, (G.factors i).output = .x ∧ (G.factors i).x = p)
    (base : Copies.XIndex d b)
    (hw : 0 < W) (span : r ≤ W) (fan : p ≤ P)
    (room : G.copies * (G.xy * G.zx) * p^s ≤ A)
    (small : a.Small W P A)
    (eq : ∀ x j, j ∈ (G.tensor K).xs → a.eval x j =
      sumOn (Copies.schedule d b b).entries (fun i =>
        (steps.run.thenDo (crop H hd hx hz hk pos)).maps.left i j * x i)) :
    let sol := (plan G H q distinct large steps hd hx hz hk pos).solve
    ∃ c : Chain K (Copies.XIndex d b) (Fin sol.terms), c.count = a.count + 2 ∧
      c.Small W P A ∧ ∀ x w, c.eval x w = first sol x w := by
  have ha := Nat.lt_of_lt_of_le
    (Nat.mul_pos (Nat.mul_pos live.1 (Nat.mul_pos live.2.1 live.2.2)) (Nat.pow_pos hp)) room
  let f := front G q distinct live hp r width
  let g := back G q distinct live hp r width
  have hf := front_small G q distinct live hp r width span fan room
  have hg := back_small G q distinct live hp r width span fan room
  obtain ⟨c,ok,count,fit⟩ := (a.next f).toChain g base hw (Nat.lt_of_lt_of_le hp fan) ha
    (show ((a.next f).next g).Small W P A from ⟨⟨small,hf⟩,hg⟩)
  let u := (G.wires (fun _ => p)).get
  refine ⟨c.route u,count,fit,?_⟩
  intro x w
  have whole : c.eval x = (pass G q distinct live hp).eval (a.eval x) :=
    (congrFun ok x).trans (congrFun (split_eval G q distinct live hp r width) (a.eval x))
  change c.eval x (u w) = _
  rw [whole]
  refine Eq.trans (run G q distinct live hp allX (u w) (List.get_mem _ _) (a.eval x)) ?_
  exact act_three (G.weights (fun _ => q)) steps.run.maps (crop H hd hx hz hk pos).maps
    x (u w) (a.eval x) (eq x)

end ThinMatmul.Layer.Initial
