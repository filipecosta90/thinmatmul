import SeedJoin

/-! The per-group limits do not depend on the final exponent. -/
namespace ThinMatmul.ChainRows
open BudgetTransfer (GradeLaw bitCap)
open IntegralAlgebra (K Graded)
open IntegralLayers
open WindowPower
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n d C C' P P' Q Q' B B' H : ℕ} {hm : 0 < m} {S X Y : Type}
  {s : Schedule S} {xs : List X} {ys : List Y} {w : Limit} {matrix : Bool}

def Ribbon.widen (le : P ≤ P') (t : Ribbon hm S P) : Ribbon hm S P' :=
  ⟨t.fs.map (Graded.widenStep le),t.bs⟩

theorem Ribbon.Rated.widen {v : Ribbon hm S P} (p : v.Rated n d C B s matrix w)
    (hn : 0 < n) (hc : C ≤ C') (hp : P ≤ P') (hb : B ≤ B') :
    (v.widen hp).Rated n d C' B' s matrix w where
  depth := by rw [Ribbon.widen,List.length_map]; exact p.depth
  power := by rw [Ribbon.widen,Graded.widen_pow]; exact p.power
  bits := by
    intro g hg
    change g ∈ cleared (v.fs.map (Graded.widenStep hp)) at hg
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ha
    intro i z hz
    exact (p.bits _ (List.mem_map.mpr ⟨f,hf,rfl⟩) i z hz).weaken
      (Nat.pow_le_pow_right (by decide) hb)
  grade := by
    intro yes
    obtain ⟨g,eg,eq,low⟩ := p.grade yes
    let g' : Graded hm n d C' P s := { g with grade := fun b h => IntegralAlgebra.Initial.raise (g.grade b h) hc hn }
    exact ⟨g'.widen hp,congrArg (List.map (Graded.widenStep hp)) eg,eq,low⟩

theorem Ribbon.widen_correct {t : Ribbon hm S P} {p : Ports H xs S} {q : Ports H ys S} {f : Y → X → K hm}
    (h : t.Rated n d C B s matrix w ∧ Acts t.fs p q f)
    (hn : 0 < n) (hc : C ≤ C') (hp : P ≤ P') (hb : B ≤ B') :
    (t.widen hp).Rated n d C' B' s matrix w ∧ Acts (t.widen hp).fs p q f := by
  refine ⟨h.1.widen hn hc hp hb,?_⟩
  intro v a ha i x hx
  exact (congrFun (Graded.widen_run hp t.fs v) _).trans (h.2 v a ha i x hx)

def Arrays.Triple.widen {r : Arrays (K hm)} (hp : P ≤ P') (hq : Q ≤ Q') (t : Triple r P Q) :
    Triple r P' Q' := ⟨t.x.widen hp,t.y.widen hq,t.z.widen hq⟩

theorem Arrays.Runs.widen {r : Arrays (K hm)} {A D : MultiTensor.Tensor (K hm)}
    {a : r.Placed A} {b : r.Placed D} {f : MultiTensor.Restriction A D}
    {t : Arrays.Triple r P Q} (h : Runs t n d C B w a b f)
    (hn : 0 < n) (hc : C ≤ C') (hp : P ≤ P') (hq : Q ≤ Q') (hb : B ≤ B') :
    Runs (t.widen hp hq) n d C' B' w a b f :=
  ⟨Ribbon.widen_correct h.x hn hc hp hb,Ribbon.widen_correct h.y hn hc hq hb,
   Ribbon.widen_correct h.z hn hc hq hb⟩

end ThinMatmul.ChainRows
