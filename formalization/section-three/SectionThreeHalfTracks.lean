import GrowValue
import GlobalBorderGroups

/-! A first root with changing group sizes. At a group boundary an
unfunded key can be discarded if its compatible prefixes have zero reward. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
noncomputable section
namespace ThinMatmul.Border.Grow.Half
open Real Paired
open scoped Classical
variable {I : Type} {s t F B H r J : ℕ} {τ ε A m α : ℝ} {V : Box}
    {a : Tail.Jobs} {L : Law I} {o : I → Fin 3} {prev : List Tail.Move}

def Tracks (F t : ℕ) (ε α : ℝ) (V : Box) (L : Law I) (o : I → Fin 3)
    (prev : List Tail.Move) (v : Tail.Test) :=
  ∀ f : I → ℝ, (∀ i, 0 ≤ f i ∧ f i ≤ 1) →
    (∀ i ∈ L.U.keys, ∀ w : List Bool, w.length = prev.length →
      Global.aim (finishAt none prev w) = o i →
      Close F t V (L.U.dots i) (fun k => bits k none prev w) → v w ≤ f i) →
    α ≤ L.test f + t*ε

theorem Tracks.step {T : Dyad.Track (Tail.moves a).length} {v : Tail.Test}
    {p : Wave (Tail.moves a).length I}
    (prior : Tracks F t ε α V L o prev (fun w =>
      Tail.run (1/2) (Tail.moves a) (fun y => v (w++y))))
    (h : p.Fits L F H B 1) (divide : F ∣ H)
    (link : ∀ i, p.S i = T.run (o i))
    (unit : UnitLaw r J a T) (law : L.Sound F t A m τ (1+ε))
    (nn : 0 ≤ ε)
    (paid : ∀ i ∈ L.U.keys, ∀ w : List Bool, w.length = prev.length →
       Close F t V (L.U.dots i) (fun k => bits k none prev w) →
       0 < Tail.run (1/2) (Tail.moves a) (fun y => v (w++y)) →
       1-ε ≤ totalWeight (((p.packet L F H B).threshold τ).paths i) (p.S i).prob)
    (bound : ∀ w, v w ≤ 1) :
    Tracks F (t+1) ε α V (p.next L F H B τ 1) Prod.fst (prev ++ Tail.moves a) v := by
  intro f cap use
  let g := p.packet L F H B
  let e := g.threshold τ
  let goal := fun i b => if e.keep i b then f (g.key (i,b)) else 1
  let price := fun i =>
    if 1-ε ≤ totalWeight (e.paths i) (p.S i).prob then (p.S i).average (goal i) else 0
  have bd (i b) : 0 ≤ goal i b ∧ goal i b ≤ 1 := by
    unfold goal;split;exact cap _;exact ⟨zero_le_one,le_rfl⟩
  have bp (i : I) : 0 ≤ price i ∧ price i ≤ 1 := by
    unfold price
    split
    · exact ⟨totalWeight.nonnegative _ (fun b _ => mul_nonneg ((p.S i).positive_probability b)
        (bd i b).1), (p.S i).bounded fun b => (bd i b).2⟩
    exact ⟨le_rfl,zero_le_one⟩
  have first : α ≤ L.test price + t*ε := by
    apply prior price bp
    intro i hi w lw out close
    by_cases win : 0 < Tail.run (1/2) (Tail.moves a) (fun y => v (w++y))
    case neg => exact (not_lt.mp win).trans (bp i).1
    rw [show price i = (p.S i).average (goal i) from ite_eq_left (paid i hi w lw close win),link i]
    refine le_trans ?_ (unit.read (o i) |>.expect (goal i)).symm.le
    apply run_le (probabilities unit.good)
    intro y ly
    let j := o i
    let b := erase (view j) (Tail.moves a) y
    change v (w++y) ≤ goal i b
    unfold goal
    split
    case isFalse => exact bound _
    next take =>
      have live := (unit.read j).live y ly
      have edge : b ∈ e.paths i :=
        List.mem_filter.mpr ⟨by change b ∈ ((p.S i).policy ℚ).paths _;rw [link];exact live,take⟩
      have hit := (e.hit L.U Grid.lengths (e.key (i,b))).mpr
        ⟨(i,b),(e.edge L.U i b).mpr ⟨hi,edge⟩,rfl⟩
      change b ∈ (g.threshold τ).paths i at edge
      rw [Group.paths_eq] at edge
      have keep := (List.mem_filter.mp edge).1
      have next := h.forward divide i hi b keep close
      have state : finishAt none prev w = view j := by rw [show j = _ from out.symm,view_aim]
      apply use _ hit (w++y) (by rw [List.length_append,lw,ly,List.length_append])
      · rw [finishAt_append _ _ _ _ _ lw,state]
        change _ = (p.S i).output b
        rw [link]
        change _ = T.out j _
        have eq := exit unit.valid _ (((T.run j).policy ℚ).lengths _ _ live) (view j)
        rw [aim_view,erase_exit] at eq
        exact eq.symm
      · have score : (p.S i).score b = fun k => bits k (view j) (Tail.moves a) y := by
          rw [link]
          exact funext fun k => ((unit.read j).details _ live k).2.1.trans (erase_bits ..)
        rw [score] at next
        simp only [bits_append _ _ _ _ _ _ lw,state]
        exact next
  have last : L.test price ≤ (p.next L F H B τ 1).test f + ε := by
    change _ ≤ totalWeight (e.reached L.U Grid.lengths).keys (fun j => e.send L.U L.mass j*f j) + ε
    rw [e.weighted]
    have u : L.total*ε ≤ ε := mul_le_of_le_one_left nn law.cap
    refine le_trans ?_ (add_le_add le_rfl u)
    rw [Law.total,← totalWeight.right,← totalWeight.plus]
    refine totalWeight.mono _ ?_
    intro i hi
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (law.positive i hi)
    unfold price
    split
    · next ok =>
      exact (p.S i).filtered_average (e.keep i) _ (fun b => f (g.key (i,b)))
        (fun b => (bd i b).2) ok (fun b hb => le_of_eq (ite_eq_left (List.mem_filter.mp hb).2))
    exact add_nonneg (totalWeight.nonnegative _ fun b _ =>
      mul_nonneg ((e.series i).positive_probability b) (cap _).1) nn
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,← add_assoc,add_right_comm]
  exact first.trans (add_le_add last le_rfl)
end ThinMatmul.Border.Grow.Half
end
