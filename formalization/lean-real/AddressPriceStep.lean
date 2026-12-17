import AddressPriceDeck
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
namespace ThinMatmul.LiveCap.Inventory.Address
open PackedBranch (Job Layout Dots Shapes Plan Pooled Pools returned)
open PackedBranch.Parallel (Method Flow Relabel Frame)
open IntegralAlgebra (K)
open Adaptive (cfg)
open PackedHistory (Rank)
open BlockVariance (Move)
open ReaderSwap (Digit)
open Cascade.Compile (Poly)
variable {m s n k d N p b c : ℕ} {hm : 0 < m} {j : Job} {a : RunClock.Config}
  {u : Method (K hm) j} {e : Stamp} {es : List Stamp}
  {X Y Z : Type} {jobs : List Job} {F G : Shapes s} {V W : Dots}
  {q : Plan s jobs F G} {z : Adaptive}


theorem idle_le (l : Layout s j) : l.t ≤ s := by
  have h : Function.Injective (fun i : Fin l.t => l.split.pos (.inr i)) := by
    intro i k eq
    have e := congrArg l.split.read eq
    dsimp only at e
    rw [l.split.at_pos,l.split.at_pos] at e
    exact Sum.inr.inj e
  simpa using Fintype.card_le_of_injective _ h

theorem passive_ok (l : Layout s j) (u : Method (K hm) j) (w : Fin s → ℕ)
    (t : X ≃ Fin b) (hp : Built t p) (hs : s ≤ 2*N) (small : j.p+1 ≤ N^2)
    (wide : ∀ i, w i ≤ N^94) :
    Built (passive l u w t) (p + rows N + 6) := by
  apply hp.pairing
  apply Built.up _ (enough ((idle_le l).trans hs))
  unfold idle
  exact Built.tup _ fun i => Built.up ⟨.old u _⟩ (small_scan small (wide (l.split.pos (.inr i))))

theorem take_ok (l : Layout s j) (u : Method (K hm) j) (w : Fin s → ℕ)
    (hs : s ≤ 2*N) (small : j.p+1 ≤ N^2) (wide : ∀ i, w i ≤ N^94) :
    Built (take l u w) (rows N) := by
  apply Built.up _ (enough ((batch_bound l).trans hs))
  exact Built.tup _ fun i => Built.up ⟨.old u _⟩ (small_scan small (wide (l.position i)))

theorem give_ok (l : Layout s j) (u : Method (K hm) j) (w : Fin s → ℕ)
    (h : Rank j.batch) (hs : s ≤ 2*N) (small : j.p+1 ≤ N^2) (wide : ∀ i, w i ≤ N^94) :
    Built (give l u w h) (rows N) := by
  apply Built.up _ (enough ((batch_bound l).trans hs))
  exact Built.tup _ fun i => Built.up ⟨.new u _ _⟩ (small_scan small (wide (l.position i)))

theorem enter_ok (l : Layout s j) (u : Method (K hm) j) (w : Fin s → ℕ)
    (t : X ≃ Fin b) (hp : Built t p) (hs : s ≤ 2*N) (small : j.p+1 ≤ N^2)
    (wide : ∀ i, w i ≤ N^94) :
    Built (enter l u w t) (cells s + (p + rows N + 6 + rows N + 6) + 1) :=
  (show Built (prepare X l u w) (cells s) from ⟨.incoming ..⟩).seq
    ((passive_ok l u w t hp hs small wide).pairing (take_ok l u w hs small wide))

theorem leave_ok (l : Layout s j) (u : Method (K hm) j) (w : Fin s → ℕ)
    (h : Rank j.batch) (t : X ≃ Fin b) (hp : Built t p) (hs : s ≤ 2*N)
    (small : j.p+1 ≤ N^2) (wide : ∀ i, w i ≤ N^94) :
    Built (leave l u w h t) (cells s + (p + rows N + 6 + rows N + 6) + 1) :=
  (show Built (release X l u w h) (cells s) from ⟨.outgoing ..⟩).seq
    ((passive_ok l u w t hp hs small wide).pairing (give_ok l u w h hs small wide))

def Tagged (r : Relabel V W) (p : ℕ) :=
  ∀ i, (∀ x, (r.send i x).val = x.val) ∨
    ∃ f : Fin (W i) ≃ Fin (V i), Built f p ∧ ∀ x, r.send i x = f x

theorem relabel_ok (j : Job) (V : Dots) (r : Fin c ≃ Fin (V j.batch.held))
    (h : Built r p) {b : ℕ} (hb : p+4 ≤ b) :
    Tagged (relabel j V r) b := by
  intro i
  by_cases hi : i = j.batch.held
  · right
    unfold relabel; dsimp only; delta PackedBranch.place; rw [dite_eq_left hi]
    exact ⟨_, ((show Built (finCongr (ite_eq_left hi : PackedBranch.place j.batch V c i = c)) 1
      from ⟨.fin _⟩).seq (h.seq ⟨.fin _⟩)).up (by omega),fun _ => rfl⟩
  · left
    intro x
    unfold relabel; dsimp only; delta PackedBranch.place; rw [dite_eq_right hi]
    rfl

variable (x : Board s n k (e::es) V) (l : Layout s j) (h : Rank j.batch)
    (r : Match a e u)

theorem play_ok (hx : Supported p x) (hs : s ≤ 2*N) (hk : k ≤ 2*N)
    (deck : DeckOK N (e::es)) (small : j.p+1 ≤ N^2)
    (wide : ∀ i, (x j.batch.held).w i ≤ N^94) :
    Tagged (play x l r).openAt (2*p + quantum N) := by
  have hp := (hx j.batch.held).1.pairing (numeral_pending n hs hk deck.rest)
  have ht := enter_ok l u _ _ hp hs small wide
  have sc := cell_le hs
  have hslot : Built (slot (s:=s) (n:=n) (k:=k) (es:=es) r) (cells s) := ⟨.peel ..⟩
  have hi := (hx j.batch.held).2
  apply relabel_ok _ _ _ (ht.inv.seq (d:=1 + (1 + (cells s + 1 + 1) + 1) + 1 + p + 1) _)
  · unfold quantum; omega
  · exact ((show Built (shiftAxes (A:=_) (B:=_) (C:=_) (D:=_)) 1 from ⟨.axes ..⟩).seq
      ((show Built (Equiv.refl _) 1 from ⟨.id _⟩).both (hslot.inv.both ⟨.id _⟩))).seq hi

theorem changed_ok (hx : Supported p x) (hs : s ≤ 2*N) (hk : k ≤ 2*N)
    (deck : DeckOK N (e::es)) (small : j.p+1 ≤ N^2)
    (wide : ∀ i, (x j.batch.held).w i ≤ N^94) :
    Built (changed x l h r).addrP.code (p+quantum N) ∧
    Built (changed x l h r).addr (p+quantum N) := by
  have hp := (hx j.batch.held).1
  have hv := leave_ok l u _ h _ (hp.pairing (numeral_pending n hs hk deck.rest)) hs small wide
  have sc := cell_le hs
  constructor
  · have digit := numeral_digit u.second u.pos (u.count.trans_le small)
    have digits := (numeral_pi _ digit l.t).up (enough ((idle_le l).trans hs))
    apply Built.up (hp.pairing (digits.pairing (numeral_fields _ ((batch_bound l).trans hs))))
    unfold quantum; omega
  · apply Built.up ((show Built (shiftResult (A:=_) (B:=_) (C:=_) (D:=_)) 1 from
      ⟨.shifted ..⟩).seq (hv.seq ⟨.fin _⟩))
    unfold quantum; omega

theorem advance_ok (hx : Supported p x) (hs : s ≤ 2*N) (hk : k ≤ 2*N)
    (deck : DeckOK N (e::es)) (small : j.p+1 ≤ N^2)
    (wide : ∀ i, (x j.batch.held).w i ≤ N^94) :
    Supported (p+quantum N) (advance x l h r) := by
  intro i
  by_cases hi : i = j.batch.held
  · subst i
    rw [held_advance]
    exact changed_ok x l h r hx hs hk deck small wide
  · have parked : advance x l h r i = park (x i) (v':=((play x l r).leave l h i)) (by simp [Frame.leave,PackedBranch.place,hi]) := by
      simp [advance, hi]
    rw [parked]
    constructor
    · exact ((hx i).1.pairing ((numeral_pi _ (numeral_move (glyph e) (deck.2 e (by simp))) s).up
        (enough hs))).up (by unfold quantum; omega)
    · apply Built.up (((show Built (stash _ _ _ _ _) 1 from ⟨.store ..⟩).seq
        (hx i).2).seq ⟨.fin _⟩)
      unfold quantum; omega

end ThinMatmul.LiveCap.Inventory.Address
