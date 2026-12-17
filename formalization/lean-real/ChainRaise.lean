import ChainEnd
import ChainCarry

/-! The per-group limits do not depend on the final exponent. -/
namespace ThinMatmul.ChainRows
open BudgetTransfer (GradeLaw bitCap)
open IntegralAlgebra (K Graded)
open IntegralLayers
open WindowPower
noncomputable section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n d C C' P P' Q Q' B B' H : ℕ} {hm : 0 < m} {S X Y : Type}
  {s : Schedule S} {xs : List X} {ys : List Y} {w : Limit} {matrix : Bool}

def Program.raise (p : Program hm n d C P B s matrix w)
    (hn : 0 < n) (hc : C ≤ C') (hp : P ≤ P') (hb : B ≤ B') :
    Program hm n d C' P' B' s matrix w where
  fs := p.fs.map (Graded.widenStep hp)
  depth := by rw [List.length_map]; exact p.depth
  power := by rw [Graded.widen_pow]; exact p.power
  bits := by
    intro g hg
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ha
    intro i z hz
    exact (p.bits _ (List.mem_map.mpr ⟨f,hf,rfl⟩) i z hz).weaken
      (Nat.pow_le_pow_right (by decide) hb)
  grade := by
    intro yes
    obtain ⟨g,eg,low⟩ := p.grade yes
    let g' : Graded hm n d C' P s := { g with grade := fun b h => IntegralAlgebra.Initial.raise (g.grade b h) hc hn }
    exact ⟨g'.widen hp,congrArg (List.map (Graded.widenStep hp)) eg,low⟩

theorem Realizes.raise {p : Ports H xs S} {q : Ports H ys S} {f : Y → X → K hm}
    (h : Realizes n d C P B s matrix w p q f)
    (hn : 0 < n) (hc : C ≤ C') (hp : P ≤ P') (hb : B ≤ B') :
    Realizes n d C' P' B' s matrix w p q f := by
  obtain ⟨t,ht⟩ := h
  refine ⟨t.raise hn hc hp hb,?_⟩
  intro v a ha i x hx
  exact (congrFun (Graded.widen_run hp t.fs v) _).trans (ht v a ha i x hx)

theorem Arrays.Computes.raise {r : Arrays (K hm)} {A D : MultiTensor.Tensor (K hm)}
    {a : r.Placed A} {b : r.Placed D} {f : MultiTensor.Restriction A D}
    (h : r.Computes n d C P Q B w a b f)
    (hn : 0 < n) (hc : C ≤ C') (hp : P ≤ P') (hq : Q ≤ Q') (hb : B ≤ B') :
    r.Computes n d C' P' Q' B' w a b f :=
  ⟨h.x.raise hn hc hp hb,h.y.raise hn hc hq hb,h.z.raise hn hc hq hb⟩

end
end ThinMatmul.ChainRows
