import ThinMatmul.LayerInitial
import ThinMatmul.MultiPlan

/-!
# Completing a history with the initial interpolation pass

The supplied chain handles the terminal crop and the batch history
on the X leg. One final pass and a free reindexing then expose all
first forms of the resulting rank formula.
-/

namespace ThinMatmul.Layer.Initial
open Lean.Grind ThinMatmul.Panel ThinMatmul.MultiState ThinMatmul.MultiTerminal
open ThinMatmul.MultiTensor ThinMatmul.ScanCircuit
universe u
variable {K : Type u}

section Composition
variable [CommRing K] {A B C D : Tensor K}

def action (f : Maps A B) (x : B.X → K) (j : A.X) :=
  sumOn B.xs (fun i => f.left i j * x i)

theorem act_comp (f : Maps A B) (g : Maps B C) (x : C.X → K) (j : A.X) :
    action (f.comp g) x j = action f (action g x) j := by
  unfold action Maps.comp
  simp only [sum_mul,mul_sum]
  rw [PacketRecovery.packet_swap (fun i k => g.left i k * f.left k j * x i)]
  apply congr_sum
  intro k _
  apply congr_sum
  intro i _
  grind

theorem act_three (f : Maps A B) (g : Maps B C) (h : Maps C D)
    (x : D.X → K) (j : A.X) (y : B.X → K)
    (hy : ∀ i ∈ B.xs, y i = action (g.comp h) x i) :
    action f y j = action ((f.comp g).comp h) x j := by
  rw [act_comp,act_comp]
  apply congr_sum
  intro i hi
  rw [hy i hi,act_comp]

end Composition

variable [Field K] {s p d b k : Nat}
  (G H : Config s) (q : Fin p → K) (distinct : Function.Injective q)
  (large : ∀ i, (G.factors i).need ≤ p) (steps : History K G H)
  (hd : d ≤ H.copies) (hx : b ≤ H.xy) (hz : b ≤ H.zx) (hk : k ≤ H.yz)
  (pos : ∀ i, 0 < (H.factors i).x ∧ 0 < (H.factors i).y ∧ 0 < (H.factors i).z)

def plan : Plan K d b k :=
  ⟨s,G,H,fun _ => p,large,fun _ => q,fun _ => distinct,steps,hd,hx,hz,hk,pos⟩

variable (live : 0 < G.copies ∧ 0 < G.xy ∧ 0 < G.zx) (hp : 0 < p)
  (c : Chain K (Copies.XIndex d b) G.X)

def chain : Chain K (Copies.XIndex d b)
    (Fin (plan G H q distinct large steps hd hx hz hk pos).solve.terms) :=
  (c.next (pass G q distinct live hp)).route (G.wires (fun _ => p)).get

theorem chain_count :
    (chain G H q distinct large steps hd hx hz hk pos live hp c).count = c.count + 1 := rfl

theorem chain_fits {t N P W : Nat} (input : c.Fits t N P W)
    (final : (pass G q distinct live hp).Fits t N P W) :
    (chain G H q distinct large steps hd hx hz hk pos live hp c).Fits t N P W :=
  ⟨input,final⟩

theorem identity (allX : ∀ i, (G.factors i).output = .x ∧ (G.factors i).x = p)
    (eq : ∀ x j, j ∈ (G.tensor K).xs → c.eval x j =
      sumOn (Copies.schedule d b b).entries (fun i =>
        (steps.run.thenDo (crop H hd hx hz hk pos)).maps.left i j * x i))
    (x : Copies.XIndex d b → K)
    (w : Fin (plan G H q distinct large steps hd hx hz hk pos).solve.terms) :
    (chain G H q distinct large steps hd hx hz hk pos live hp c).eval x w =
      first (plan G H q distinct large steps hd hx hz hk pos).solve x w := by
  let u := (G.wires (fun _ => p)).get w
  refine Eq.trans (run G q distinct live hp allX u (List.get_mem _ _) (c.eval x)) ?_
  exact act_three (G.weights (fun _ => q)) steps.run.maps (crop H hd hx hz hk pos).maps
    x u (c.eval x) (eq x)

end ThinMatmul.Layer.Initial
