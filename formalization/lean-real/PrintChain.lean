import PrintShort

/-! Compose short programs and retain their step counts and actions. -/
namespace ThinMatmul.IntegralAlgebra.ColumnX
open Initial (radius reserve width)
open SpareCopies
open Population (ell)
open SingleRun.Spare (reserved)
open IntegralLayers (exponent raw)
open Layer (Layout Support)
open WindowPower (budget)
open PackedFourier.X (stripe)
open Initial.Replay
open ChainRows (Ribbon)
set_option maxRecDepth 6000
set_option maxHeartbeats 900000
set_option cleanup.letToHave false
section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n D N b k : ℕ} {hm : 0 < m} {B S T : Type}


open PackedFourier.X (join join_onto)
variable (l r : List (Axis hm))

def sendRight (f : Address (l++r) B n D ↪ Fin N) : Address r (B × coords l) n D ↪ Fin N where
  toFun y := f (y.1.1,y.2.1,merge l r y.1.2 y.2.2)
  inj' := by
    rintro ⟨⟨b,x⟩,u,i⟩ ⟨⟨c,y⟩,v,j⟩ e
    simp only [merge_eq] at e
    obtain ⟨h,eq⟩ := Prod.mk.inj (f.injective e)
    obtain ⟨g,eq⟩ := Prod.mk.inj eq
    obtain ⟨hx,hi⟩ := (join_eq l r x y i j).mp eq
    exact Prod.ext (Prod.ext h hx) (Prod.ext g hi)

def sendLeft (f : Address (l++r) B n D ↪ Fin N) : Address l (B × coords r) n D ↪ Fin N where
  toFun y := f (y.1.1,y.2.1,merge l r y.2.2 y.1.2)
  inj' := by
    rintro ⟨⟨b,x⟩,u,i⟩ ⟨⟨c,y⟩,v,j⟩ e
    simp only [merge_eq] at e
    obtain ⟨h,eq⟩ := Prod.mk.inj (f.injective e)
    obtain ⟨g,eq⟩ := Prod.mk.inj eq
    obtain ⟨hi,hx⟩ := (join_eq l r i j x y).mp eq
    exact Prod.ext (Prod.ext h hx) (Prod.ext g hi)

def Writes (n D t : ℕ) :=
  ∀ (B : Type) (b N : ℕ), (B ≃ Fin b) → ∀ src dst : Address l B n D ↪ Fin N,
    b * padded n D * volume l ≤ N →
    {z : Ribbon hm (Fin N) (width n) // ∃ f : Program hm n D N, Replays z f ∧
      f.fs.length = 6*l.length+4*t ∧
      exponent f.fs = (6*l.length+2*t)*radius n ∧
      budget f.bs = (8*ell n+2)*t ∧ f.Small (n^29) ∧
      ∀ (v : Fin N → K hm) (r : B) (j : Fin (reserved n D)) (x : coords l),
        Layer.run (raw f.fs) v (dst (r,j,x)) = tensor l (fun i => v (src (r,j,i))) x}

variable (hn : 513 ≤ n) (hu : D ≤ n^5) (small : m ≤ 2^SmoothOrders.commonBits n)

def leaf (test : Decisions l) (hn : 513 ≤ n) (hu : D ≤ n^5) (small : m ≤ 2^SmoothOrders.commonBits n) (q : Good n l) (fit : l.length ≤ D*ell n^2) :
    Writes l n D 1 := by
  intro B b N e src dst enough
  refine ⟨issue l test hn q fit e src dst enough,_,issue_ok l test hn hu q fit e src dst enough,?_⟩
  obtain ⟨a,c,w,u⟩ := job_cost l hn hu q fit e src dst enough small
  refine ⟨a,c,?_,u,job_run l hn hu q fit e src dst enough⟩
  rw [mul_one]
  exact w

def Writes.pair (dl : Decisions l) (dr : Decisions r) {s t : ℕ}
    (hl : Writes l n D s) (hr : Writes r n D t) (ql : Good n l) (qr : Good n r) :
    Writes (l++r) n D (s+t) := by
  intro B b N e src dst enough
  rw [volume,List.map_append,List.prod_append] at enough
  change b*padded n D*(volume l*volume r) ≤ N at enough
  have fitL : b*volume r*padded n D*volume l ≤ N := (le_of_eq (by ac_rfl :
    b*volume r*padded n D*volume l = b*padded n D*(volume l*volume r))).trans enough
  have fitR : b*volume l*padded n D*volume r ≤ N := (le_of_eq (by ac_rfl :
    b*volume l*padded n D*volume r = b*padded n D*(volume l*volume r))).trans enough
  let left := (e.prodCongr (ordered r dr qr)).trans finProdFinEquiv
  let right := (e.prodCongr (ordered l dl ql)).trans finProdFinEquiv
  let c := hr _ _ _ right (sendRight l r src) (sendRight l r dst) fitR
  let d := hl _ _ _ left (sendLeft l r dst) (sendLeft l r dst) fitL
  refine ⟨d.val.seq c.val,?_⟩
  obtain ⟨y,y₀,y₁,y₂,y₃,y₄,ye⟩ := c.property
  obtain ⟨x,x₀,x₁,x₂,x₃,x₄,xe⟩ := d.property
  refine ⟨y.append x,y₀.seq x₀,?_,?_,?_,y₄.append x₄,?_⟩
  · rw [show (y.append x).fs = y.fs ++ x.fs from rfl,List.length_append,
      List.length_append,y₁,x₁]
    ring
  · have e : exponent (y.append x).fs = exponent y.fs + exponent x.fs := by
      simp only [Graded.append,exponent,List.map_append,List.sum_append]
    rw [e,y₂,x₂,List.length_append]
    ring
  · rw [Graded.cost,y₃,x₃]
    ring
  · intro v a j z
    obtain ⟨i,u,rfl⟩ := join_onto l r z
    rw [show raw (y.append x).fs = raw y.fs ++ raw x.fs from List.map_append,
      Layer.run_append,tensor_join]
    simp only [sendLeft,sendRight,merge_eq,Function.Embedding.coeFn_mk] at xe ye
    refine (xe _ (a,u) j i).trans ?_
    exact congrArg (fun v => tensor l v i) (funext (fun k => ye v (a,k) j u))


end
end ThinMatmul.IntegralAlgebra.ColumnX
