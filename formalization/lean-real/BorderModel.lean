import BorderExpectation

/-! The reference process knows just the root output and the sum of
the three gains. Coupling it to a law does not require scores to be
constant across the histories that reach one key. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ThinMatmul.Border
open Real
variable {I : Type} {s t F B H : ℕ} {V : Box} {τ δ A m c : ℝ}

abbrev Gains := Fin 3 → ℝ

def Close (F t : ℕ) (V W : Box) (a : Gains) :=
  ∀ i, 0 < W i ∧
    |logb 2 (W i) - logb 2 (V i) - (t:ℝ)*Grid.debit F i - a i| ≤
      t * (14*Grid.loss F)

theorem Close.initial (F : ℕ) (v : ∀ i, 0 < V i) : Close F 0 V V 0 := by
  intro i
  simp [v]

theorem Wave.Fits.forward {w : Wave s I} {L : Law I}
    (h : w.Fits L F H B c) (divide : F ∣ H) (i : I) (hi : i ∈ L.U.keys)
    (b : List Bool) (hb : b ∈ (w.S i).selected (w.keep i))
    {a : Gains} (prior : Close F t V (L.U.dots i) a) :
    Close F (t+1) V (Grid.lengths ((w.packet L F H B).key (i,b)))
      (a + (w.S i).score b) := by
  obtain ⟨u,guard⟩ := (h.good i hi b hb).1
  have large := Grid.span_pos h.scale h.height
  have q := guard.rounded _ large
  rw [h.read_key i hi b hb]
  intro k
  have e := q.increment (Grid.range h.scale).2 large (fun i => (prior i).1) k
  change |logb 2 (Grid.rounded F (w.value L F H i b k)) - logb 2 (L.U.dots i k) -
    (w.S i).score b k - (logb 2 (Grid.span F H k) - logb 2 H)| ≤ _ at e
  rw [Grid.debit_eq h.scale h.height divide] at e
  constructor
  · have pos := lt_of_lt_of_le (Nat.cast_pos.mp guard.scale_pos)
      (guard.delivery _ large k)
    have gt := sub_pos.mpr guard.controlled.small
    exact Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos gt (Nat.cast_pos.mpr pos)) (q.out k))
  · simp only [Pi.add_apply,Nat.cast_add,Nat.cast_one]
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp (prior k).2).1,(abs_le.mp e).1],
      by linarith only [(abs_le.mp (prior k).2).2,(abs_le.mp e).2]⟩

abbrev Test := Fin 3 → Gains → ℝ
abbrev Model := Test → ℝ

def Model.begin (o : Fin 3) : Model := fun f => f o 0
def Model.next (M : Model) (S : Fin 3 → Series s) : Model :=
  fun f => M fun o a => (S o).average (fun b => f ((S o).output b) (a + (S o).score b))

def Model.Follows (M : Model) (F t : ℕ) (δ : ℝ) (V : Box) (L : Law I)
    (o : I → Fin 3) : Prop :=
  ∀ f : Test, (∀ j a, f j a ≤ 1) → ∀ target : I → ℝ,
    (∀ i, target i ≤ 1) →
    (∀ i ∈ L.U.keys, ∀ a, Close F t V (L.U.dots i) a → f (o i) a ≤ target i) →
    M f ≤ L.test target + t*δ

theorem Model.first (o : Fin 3) (F n : ℕ) (p δ : ℝ) (v : ∀ i, 0 < V i) :
    (Model.begin o).Follows F 0 δ V (Law.start V n p) (fun _ => o) := by
  intro f _ target _ transfer
  simpa [Model.begin,Law.test,Law.start,totalWeight] using
    (transfer () (by simp [Law.start]) 0 (Close.initial F v))

namespace Model.Follows
variable {M : Model} {L : Law I} {o : I → Fin 3} {w : Wave s I}
variable (prior : M.Follows F t δ V L o)
include prior

theorem move (h : w.Fits L F H B c) (divide : F ∣ H)
    (S : Fin 3 → Series s) (link : ∀ i ∈ L.U.keys, w.S i = S (o i))
    (law : L.Sound F t A m τ δ) (low : 0 ≤ τ) (nn : 0 ≤ δ)
    (tail : ∀ i ∈ L.U.keys, 1 - (δ - (3*((F:ℝ)*B+1)^3)*τ) ≤
        totalWeight ((w.S i).selected (w.keep i)) (w.S i).prob) :
    (M.next S).Follows F (t+1) δ V (w.next L F H B τ c) Prod.fst := by
  intro f bound target cap transfer
  let g := w.packet L F H B
  let a := g.threshold τ
  let goal := fun i b => if a.keep i b then target (g.key (i,b)) else 1
  have bd (i b) : goal i b ≤ 1 := by unfold goal;split;exact cap _;exact le_rfl
  let price := fun i => (w.S i).average (goal i)
  have btest (j x) := (S j).bounded (test:=fun b => f ((S j).output b) (x+(S j).score b))
    (fun _ => bound _ _)
  have on (i) (hi : i ∈ L.U.keys) (x : Gains) (z : Close F t V (L.U.dots i) x) :
      (S (o i)).average (fun b => f ((S (o i)).output b) (x+(S (o i)).score b)) ≤
      price i := by
    rw [← link i hi]
    apply totalWeight.mono
    intro b hb
    apply mul_le_mul_of_nonneg_left _ ((w.S i).positive_probability b)
    unfold goal
    split
    · next keep =>
      have e : b ∈ a.paths i := List.mem_filter.mpr ⟨hb,keep⟩
      have reach := (a.hit L.U Grid.lengths (a.key (i,b))).mpr
        ⟨(i,b),(a.edge L.U i b).mpr ⟨hi,e⟩,rfl⟩
      change b ∈ (g.threshold τ).paths i at e
      rw [Group.paths_eq] at e
      exact transfer _ reach _ (h.forward divide i hi b (List.mem_filter.mp e).1 z)
    · exact bound _ _
  have first := prior _ btest price (fun i => (w.S i).bounded (bd i)) on
  have ready (i) (hi : i ∈ L.U.keys) :
      1 - (δ - Fintype.card (Grid.Key F B)*τ) ≤ totalWeight (g.paths i) (g.series i).prob := by
    rw [Grid.card]
    push_cast
    exact tail i hi
  have last := Law.expect law.positive law.cap g Grid.lengths (w.unit F B c) τ goal price target
    low nn ready (fun i _ => bd i) (fun _ _ => le_rfl)
    (fun i _ b hb => le_of_eq (ite_eq_left (List.mem_filter.mp hb).2))
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,← add_assoc,add_right_comm]
  exact first.trans (add_le_add last le_rfl)

theorem event (success : Fin 3 → Gains → Bool) (take : I → Bool)
    (h : ∀ i ∈ L.U.keys, ∀ a, Close F t V (L.U.dots i) a →
      success (o i) a → take i) :
    M (fun j a => if success j a then 1 else 0) - t*δ ≤
      totalWeight (L.U.keys.filter take) L.mass := by
  rw [← L.indicator,sub_le_iff_le_add]
  apply prior
  · intro j a;split <;> norm_num
  · intro i;split <;> norm_num
  intro i hi a hz
  split
  · next e => simp [h i hi a hz e]
  · split <;> norm_num

end Model.Follows
end ThinMatmul.Border
