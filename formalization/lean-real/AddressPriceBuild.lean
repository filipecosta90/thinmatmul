import AddressPriceEmit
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
variable {m s n k d N p b c : ℕ} {j : Job} {a : RunClock.Config}
  {e : Stamp} {es : List Stamp}
  {X Y Z : Type} {jobs : List Job} {F G : Shapes s} {V W : Dots}
  {q : Plan s jobs F G} {z : Adaptive}


def Code.up {e : X ≃ Y} (a : Code e p) (h : p ≤ b) : Code e b := a.weaken h
def Code.inv {e : X ≃ Y} (a : Code e p) : Code e.symm p := a.symm
def Code.pairing {e : X ≃ Fin b} {f : Y ≃ Fin k} {v : ℕ} (a : Code e p) (h : Code f v) :
    Code (pair e f) (p+v+6) := (a.both h).seq (.split ..)

namespace Build
def numeral_move (t : Move) (h : ReaderSwap.p t.second t.n ≤ N^2) :
    Code (Numeral.move t).code (ceiling N) := by
  refine Code.up (Code.move t) ?_
  have pos : 0 < t.n := by unfold Move.n; omega
  have hv := (ReaderSwap.apart (second:=t.second) pos).le.trans h
  have reduced := (ReaderSwap.apart (second:=t.second) pos).le
  unfold ReaderSwap.mass
  apply le_trans _ (small_scan (b:=0) h (Nat.zero_le _))
  unfold scan
  rw [Nat.mul_one]
  gcongr
  omega

def numeral_digit (b : Bool) {v : ℕ} (hv : 0 < v)
    (h : ReaderSwap.p b v ≤ N^2) :
    Code (Numeral.digit b v hv).code (ceiling N) := by
  cases v with
  | zero => omega
  | succ v => exact numeral_move ⟨v,b⟩ h

def numeral_pi (a : Numeral X) (ok : Code a.code p) (s : ℕ) :
    Code (Numeral.pi s a).code (row s p) :=
  Code.array (X:=fun _ => X) (w:=fun _ => a.size) (fun _ : Fin s => a.code) (fun _ => ok)

def numeral_fields (w : Fin s → ℕ) (hs : s ≤ 2*N) :
    Code (Numeral.fields w).code (rows N) := by
  apply Code.up _ (enough hs)
  refine Code.array (w:=w) (X:=fun i => Fin (w i)) (fun _ => Equiv.refl _) ?_
  intro i
  exact Code.up (.id _) (by unfold ceiling scan; exact Nat.mul_pos (by decide) (by positivity))

def buildDeck {es : List Stamp} (s : ℕ) (hs : s ≤ 2*N) (h : DeckOK N es) :
    Code (Numeral.deck s es).code ((es.length+1)*(rows N+6)) := by
  cases es with
  | nil =>
    exact Code.up (.unit s) (by simp)
  | cons e es =>
    rw [Numeral.deck]
    apply Code.up (((numeral_pi _ (numeral_move (glyph e)
      (h.2 e (by simp))) s).up (enough hs)).pairing (buildDeck s hs h.rest))
    rw [List.length_cons,Nat.succ_mul (es.length+1)]
    omega

def numeral_banks (n : ℕ) (hs : s ≤ 2*N) (hk : k ≤ 2*N) :
    Code (Numeral.banks n s k).code (row (2*N) (rows N)) :=
  (numeral_pi _ (numeral_fields (baseWidths n s) hs) k).up
    (Nat.mul_le_mul_right _ (Nat.succ_le_succ hk))

def numeral_pending (n : ℕ) (hs : s ≤ 2*N) (hk : k ≤ 2*N) (h : DeckOK N es) :
    Code (Numeral.pending s n k es).code (reserve N) :=
  ((buildDeck s hs h).pairing (numeral_banks n hs hk)).up
    (by unfold reserve; have := h.1; gcongr)

def Supported (p : ℕ) (x : Board s n k es V) :=
  ∀ i, Code (x i).addrP.code p × Code (x i).addr p

def stocked_ok (x : Site n d s jobs V) (i : Fin 3) (hs : s ≤ 2*N)
    (hk : windows n x.chunk ≤ 2*N) (h : DeckOK N (stamps n x.chunk)) :
    Code (stocked x i) (2*reserve N+20) := by
  unfold stocked Numeral.reindex
  apply Code.up
    ((show Code (Equiv.prodAssoc ..) 1 from (.assoc ..)).seq
      ((show Code (Equiv.refl _) 1 from (.id _)).pairing
        (((numeral_banks n hs hk).pairing (numeral_pending n hs hk h)).seq (.fin _))))
  unfold reserve; omega

def initial (x : Site n d s jobs V) (eq : windows n x.chunk = k+1)
    (hs : s ≤ 2*N) (hk : windows n x.chunk ≤ 2*N) (h : DeckOK N (stamps n x.chunk)) :
    Supported (quantum N) (start x eq) := by
  intro i
  constructor
  · exact ((show Code (Equiv.refl _) 1 from (.id _)).pairing
      (numeral_banks n hs hk)).up (by unfold quantum reserve; omega)
  · have sc := cell_le hs
    apply Code.up
      (((show Code (Equiv.refl _) 1 from (.id _)).both (.swap ..)).seq
        (((show Code (Equiv.refl _) 1 from (.id _)).both
          ((show Code (pop (n:=n) (s:=s) (k:=k) (es:=stamps n x.chunk)) (cells s)
            from (.initial ..)).inv.seq (.cast _))).seq (stocked_ok x i hs hk h)))
    unfold quantum; omega

def renewed (x : Board s n (k+1) es V) (h : Supported p x) (hs : s ≤ 2*N) :
    Supported (p+quantum N) (k:=k) (fun i => renew (x i)) := by
  intro i
  have sc := cell_le hs
  exact ⟨((h i).1.pairing (numeral_fields (x i).w hs)).up (by unfold quantum; omega),
    ((show Code (bankShift (X:=(x i).P) (w:=(x i).w) k (pop (n:=n) (es:=es))) (cells s)
      from (.renew ..)).seq (h i).2).up (by unfold quantum; omega)⟩


def Entry (r : Relabel V W) (p : ℕ) :=
  ∀ i, {x : Line p // x.emit.1 = sendList r i}

def label (j : Job) (V : Dots) (r : Fin c ≃ Fin (V j.batch.held))
    (h : Code r p) {b : ℕ} (hb : p+4 ≤ b) :
    Entry (relabel j V r) b := by
  intro i
  by_cases hi : i = j.batch.held
  · let e : Fin (PackedBranch.place j.batch V c i) ≃ Fin (V i) :=
      (finCongr (ite_eq_left hi)).trans (r.trans (finCongr (congrArg V hi.symm)))
    let t : Code e b :=
      ((show Code (finCongr (ite_eq_left hi : PackedBranch.place j.batch V c i = c)) 1
        from .fin _).seq (h.seq (.fin _))).up (by omega)
    refine ⟨Line.apply t, ?_⟩
    simp only [Line.emit,t.correct.1,sendList]
    unfold relabel; dsimp only; delta PackedBranch.place; rw [dite_eq_left hi]
  · refine ⟨.copy (PackedBranch.place j.batch V c i),?_⟩
    simp only [Line.emit,sendList]
    unfold relabel; dsimp only; delta PackedBranch.place; rw [dite_eq_right hi]
    rfl
variable {hm : 0 < m} {u : Method (K hm) j}

def passive_ok (l : Layout s j) (u : Method (K hm) j) (w : Fin s → ℕ)
    (t : X ≃ Fin b) (hp : Code t p) (hs : s ≤ 2*N) (small : j.p+1 ≤ N^2)
    (wide : ∀ i, w i ≤ N^94) :
    Code (passive l u w t) (p + rows N + 6) := by
  apply hp.pairing
  apply Code.up _ (enough ((idle_le l).trans hs))
  unfold idle
  exact Code.array _ fun i => Code.up (.old u _) (small_scan small (wide (l.split.pos (.inr i))))

def take_ok (l : Layout s j) (u : Method (K hm) j) (w : Fin s → ℕ)
    (hs : s ≤ 2*N) (small : j.p+1 ≤ N^2) (wide : ∀ i, w i ≤ N^94) :
    Code (take l u w) (rows N) := by
  apply Code.up _ (enough ((batch_bound l).trans hs))
  exact Code.array _ fun i => Code.up (.old u _) (small_scan small (wide (l.position i)))

def give_ok (l : Layout s j) (u : Method (K hm) j) (w : Fin s → ℕ)
    (h : Rank j.batch) (hs : s ≤ 2*N) (small : j.p+1 ≤ N^2) (wide : ∀ i, w i ≤ N^94) :
    Code (give l u w h) (rows N) := by
  apply Code.up _ (enough ((batch_bound l).trans hs))
  exact Code.array _ fun i => Code.up (.new u _ _) (small_scan small (wide (l.position i)))

def enter_ok (l : Layout s j) (u : Method (K hm) j) (w : Fin s → ℕ)
    (t : X ≃ Fin b) (hp : Code t p) (hs : s ≤ 2*N) (small : j.p+1 ≤ N^2)
    (wide : ∀ i, w i ≤ N^94) :
    Code (enter l u w t) (cells s + (p + rows N + 6 + rows N + 6) + 1) :=
  (show Code (prepare X l u w) (cells s) from (.incoming ..)).seq
    ((passive_ok l u w t hp hs small wide).pairing (take_ok l u w hs small wide))

def leave_ok (l : Layout s j) (u : Method (K hm) j) (w : Fin s → ℕ)
    (h : Rank j.batch) (t : X ≃ Fin b) (hp : Code t p) (hs : s ≤ 2*N)
    (small : j.p+1 ≤ N^2) (wide : ∀ i, w i ≤ N^94) :
    Code (leave l u w h t) (cells s + (p + rows N + 6 + rows N + 6) + 1) :=
  (show Code (release X l u w h) (cells s) from (.outgoing ..)).seq
    ((passive_ok l u w t hp hs small wide).pairing (give_ok l u w h hs small wide))


variable (x : Board s n k (e::es) V) (l : Layout s j) (h : Rank j.batch)
    (r : Match a e u)

def play_ok (hx : Supported p x) (hs : s ≤ 2*N) (hk : k ≤ 2*N)
    (deck : DeckOK N (e::es)) (small : j.p+1 ≤ N^2)
    (wide : ∀ i, (x j.batch.held).w i ≤ N^94) :
    Entry (play x l r).openAt (2*p + quantum N) := by
  have hp := (hx j.batch.held).1.pairing (numeral_pending n hs hk deck.rest)
  have ht := enter_ok l u _ _ hp hs small wide
  have sc := cell_le hs
  have hslot : Code (slot (s:=s) (n:=n) (k:=k) (es:=es) r) (cells s) := (.peel ..)
  have hi := (hx j.batch.held).2
  apply label _ _ _ (ht.inv.seq (d:=1 + (1 + (cells s + 1 + 1) + 1) + 1 + p + 1) _)
  · unfold quantum; omega
  · exact ((show Code (shiftAxes (A:=_) (B:=_) (C:=_) (D:=_)) 1 from (.axes ..)).seq
      ((show Code (Equiv.refl _) 1 from (.id _)).both (hslot.inv.both (.id _)))).seq hi

def changed_ok (hx : Supported p x) (hs : s ≤ 2*N) (hk : k ≤ 2*N)
    (deck : DeckOK N (e::es)) (small : j.p+1 ≤ N^2)
    (wide : ∀ i, (x j.batch.held).w i ≤ N^94) :
    Code (changed x l h r).addrP.code (p+quantum N) ×
    Code (changed x l h r).addr (p+quantum N) := by
  have hp := (hx j.batch.held).1
  have hv := leave_ok l u _ h _ (hp.pairing (numeral_pending n hs hk deck.rest)) hs small wide
  have sc := cell_le hs
  constructor
  · have digit := numeral_digit u.second u.pos (u.count.trans_le small)
    have digits := (numeral_pi _ digit l.t).up (enough ((idle_le l).trans hs))
    apply Code.up (hp.pairing (digits.pairing (numeral_fields _ ((batch_bound l).trans hs))))
    unfold quantum; omega
  · apply Code.up ((show Code (shiftResult (A:=_) (B:=_) (C:=_) (D:=_)) 1 from
      (.shifted ..)).seq (hv.seq (.fin _)))
    unfold quantum; omega

def advance_ok (hx : Supported p x) (hs : s ≤ 2*N) (hk : k ≤ 2*N)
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
    · apply Code.up (((show Code (stash _ _ _ _ _) 1 from (.store ..)).seq
        (hx i).2).seq (.fin _))
      unfold quantum; omega


end Build
end ThinMatmul.LiveCap.Inventory.Address
