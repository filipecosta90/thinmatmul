import ResidueSelectSteps

/-! Compare expression edges in order with the cleared rows of the
actual integral programs, including repeated addresses. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6200
namespace ThinMatmul.IntegralAlgebra.Modular.Expr.Select
open Initial Layer SpareCopies
open Initial.Replay (Decisions integralSteps integralSteps_eq)
open SmoothOrders (needed lengthAt Reserved)
open PackedFourier.X (take take_raw Available)
open IntegralLayers (coeffs Coeff)
attribute [local instance] Lean.Grind.Semiring.natCast
variable {M h P : ℕ} {hm : 0 < M} {S : Type}

def Named (hm : 0 < M) (h : ℕ) (a : S × Expr M) (y : S × E M) :=
  a.1 = y.1 ∧ a.2.size ≤ axisSize M h + 1 ∧ Answers hm (M*(3*h)) a.2 y.2

theorem named {a : S × Expr M} {x : S × K hm} (e : Edge hm h a x) :
    Named hm h a (x.1,(take (extension hm).h (M:E M) h x.2).cleared) := by
  obtain ⟨eq,sz,val,l⟩ := e
  refine ⟨eq,sz,?_,?_⟩
  · obtain ⟨c,u,_,_⟩ := l
    have ok : PackedFourier.X.Clears (extension hm).h (M:E M) h x.2 :=
      ⟨c.cleared,by rw [c.eq,u]⟩
    dsimp only
    rw [val,Coeff.eq,take_raw ok,IntegralLayers.FourierPower.cast]
  · dsimp only
    rw [pow_mul]
    exact l.fixed.weaken (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)

def edges {K : Type} (r : Row K S P) := r.main :: r.extra

theorem Matches.output {u : Wires M S} {r : Row (K hm) S P} (a : Matches hm h u r) :
    List.Forall₂ (Named hm h) u
      (edges (coeffs Coeff.cleared (coeffs (take (extension hm).h (M:E M) h) r))) := by
  let z := fun x : S × K hm => (x.1,(take (extension hm).h (M:E M) h x.2).cleared)
  have b : List.Forall₂ (Named hm h) u ((r.main :: r.extra).map z) := by
    suffices ∀ {xs : Wires M S} {ys : List (S × K hm)}, List.Forall₂ (Edge hm h) xs ys →
        List.Forall₂ (Named hm h) xs (ys.map z) from this a
    intro xs ys e
    induction e with
    | nil => exact .nil
    | cons g _ ih => exact .cons (named g) ih
  simpa only [edges,coeffs,List.map_map,List.map_cons,Function.comp_def,z] using b

def Emits (hm : 0 < M) (h : ℕ) (fs : Moves M S) (gs : StepList hm S P) : Prop :=
  List.Forall₂ (fun f g => ∀ i, List.Forall₂ (Named hm h) (f i) (edges (g i)))
    fs (IntegralLayers.cleared gs)

theorem Follows.output {fs : Moves M S} {gs : List (Step (K hm) S P)}
    (a : Follows hm h fs gs) (v : Available (extension hm).h (M:E M) h gs) :
    Emits hm h fs (integralSteps gs v) := by
  rw [integralSteps_eq]
  unfold Emits IntegralLayers.cleared PackedFourier.X.compile
  rw [List.map_map]
  clear v
  induction a with
  | nil => exact .nil
  | cons u _ ih => exact .cons (fun z => (u z).output) ih

section Packet
variable {n H p : ℕ} {gs : SingleRun.Lists} {W : needed n gs → ℕ}
  (R : Reserved n H (lengthAt n gs) p M W)

def packet (t : ℕ) : Moves M (cells (radius n+1) (rows R t)) :=
  program (radius n) (Decisions.copies (roots R) t)

theorem packet_emits (t : ℕ) :
    Emits R.1 (radius n) (packet R t) (integralSteps _ (Replay.clear R t)) := by
  have ok : Ready (rows R t) := by
    intro a ha
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (PackedFourier.X.bundle_mem (roots R) ha)
    obtain ⟨v,rfl⟩ := ((digits_spec R.1 (pos_order R) (fit_order R).2.2).2.2.2 u hu).2
    exact ⟨v,rfl⟩
  exact (program_ok (radius n) (Decisions.copies (roots R) t) (Initial.size R t).size ok).output _

end Packet
section Column
variable {n : ℕ} (l : Axes hm) (a : Decisions l) (q : ColumnX.Good n l)

def columns (n : ℕ) : Moves M (cells (radius n+1) l) := program (radius n) a

theorem columns_emit :
    Emits hm (radius n) (columns l a n) (ColumnX.stageOf l a q).fs := by
  have ok : Ready l := by
    intro u hu
    obtain ⟨p,_,e⟩ := q u hu
    exact ⟨p,e⟩
  exact (program_ok (radius n) a (ColumnX.support l q).size ok).output
    (ColumnX.short_clear l a q)

end Column
end ThinMatmul.IntegralAlgebra.Modular.Expr.Select
