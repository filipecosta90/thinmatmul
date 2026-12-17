import AddressPriceCode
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


def Single (N : ℕ) (e : Stamp) :=
  ReaderSwap.p (glyph e).second (glyph e).n ≤ N^2

def DeckOK (N : ℕ) (es : List Stamp) := es.length ≤ N^20 ∧ ∀ e ∈ es, Single N e

theorem DeckOK.rest (h : DeckOK N (e::es)) : DeckOK N es :=
  ⟨(by have := h.1; rw [List.length_cons] at this; omega),
    fun i hi => h.2 i (List.mem_cons_of_mem _ hi)⟩

def rows (N : ℕ) := row (2*N) (ceiling N)
def reserve (N : ℕ) := (N^20+1)*(rows N+6) + row (2*N) (rows N) + 6
def quantum (N : ℕ) := 4*reserve N + 10*rows N + 10*cells (2*N) + 200

theorem small_scan {v : ℕ} (h : v ≤ N^2) (hw : b ≤ N^94) :
    scan ((v+1)*(v+1)*(b+1)) ≤ ceiling N := by
  unfold ceiling scan
  gcongr

theorem enough {v : ℕ} (h : v ≤ 2*N) : row v (ceiling N) ≤ rows N :=
  Nat.mul_le_mul_right _ (Nat.succ_le_succ h)

theorem cell_le (hs : s ≤ 2*N) : cells s ≤ cells (2*N) :=
  Nat.mul_le_mul_left _ (Nat.succ_le_succ hs)

theorem numeral_move (t : Move) (h : ReaderSwap.p t.second t.n ≤ N^2) :
    Built (Numeral.move t).code (ceiling N) := by
  refine Built.up ⟨Code.move t⟩ ?_
  have pos : 0 < t.n := by unfold Move.n; omega
  have hv := (ReaderSwap.apart (second:=t.second) pos).le.trans h
  have reduced := (ReaderSwap.apart (second:=t.second) pos).le
  unfold ReaderSwap.mass
  apply le_trans _ (small_scan (b:=0) h (Nat.zero_le _))
  unfold scan
  rw [Nat.mul_one]
  gcongr
  omega

theorem numeral_digit (b : Bool) {v : ℕ} (hv : 0 < v)
    (h : ReaderSwap.p b v ≤ N^2) :
    Built (Numeral.digit b v hv).code (ceiling N) := by
  cases v with
  | zero => omega
  | succ v => exact numeral_move ⟨v,b⟩ h

theorem numeral_pi (a : Numeral X) (ok : Built a.code p) (s : ℕ) :
    Built (Numeral.pi s a).code (row s p) :=
  Built.tup (X:=fun _ => X) (w:=fun _ => a.size) (fun _ : Fin s => a.code) (fun _ => ok)

theorem numeral_fields (w : Fin s → ℕ) (hs : s ≤ 2*N) :
    Built (Numeral.fields w).code (rows N) := by
  apply Built.up _ (enough hs)
  refine Built.tup (w:=w) (X:=fun i => Fin (w i)) (fun _ => Equiv.refl _) ?_
  intro i
  exact Built.up ⟨.id _⟩ (by unfold ceiling scan; exact Nat.mul_pos (by decide) (by positivity))

theorem numeral_deck (s : ℕ) (hs : s ≤ 2*N) (h : DeckOK N es) :
    Built (Numeral.deck s es).code ((es.length+1)*(rows N+6)) := by
  induction es with
  | nil =>
    exact Built.up ⟨.unit s⟩ (by simp)
  | cons e es ih =>
    rw [Numeral.deck]
    apply Built.up (((numeral_pi _ (numeral_move (glyph e)
      (h.2 e (by simp))) s).up (enough hs)).pairing (ih h.rest))
    rw [List.length_cons,Nat.succ_mul (es.length+1)]
    omega

theorem numeral_banks (n : ℕ) (hs : s ≤ 2*N) (hk : k ≤ 2*N) :
    Built (Numeral.banks n s k).code (row (2*N) (rows N)) :=
  (numeral_pi _ (numeral_fields (baseWidths n s) hs) k).up
    (Nat.mul_le_mul_right _ (Nat.succ_le_succ hk))

theorem numeral_pending (n : ℕ) (hs : s ≤ 2*N) (hk : k ≤ 2*N) (h : DeckOK N es) :
    Built (Numeral.pending s n k es).code (reserve N) :=
  ((numeral_deck s hs h).pairing (numeral_banks n hs hk)).up
    (by unfold reserve; have := h.1; gcongr)

def Supported (p : ℕ) (x : Board s n k es V) :=
  ∀ i, Built (x i).addrP.code p ∧ Built (x i).addr p

theorem stocked_ok (x : Site n d s jobs V) (i : Fin 3) (hs : s ≤ 2*N)
    (hk : windows n x.chunk ≤ 2*N) (h : DeckOK N (stamps n x.chunk)) :
    Built (stocked x i) (2*reserve N+20) := by
  unfold stocked Numeral.reindex
  apply Built.up
    ((show Built (Equiv.prodAssoc ..) 1 from ⟨.assoc ..⟩).seq
      ((show Built (Equiv.refl _) 1 from ⟨.id _⟩).pairing
        (((numeral_banks n hs hk).pairing (numeral_pending n hs hk h)).seq ⟨.fin _⟩)))
  unfold reserve; omega

theorem initial (x : Site n d s jobs V) (eq : windows n x.chunk = k+1)
    (hs : s ≤ 2*N) (hk : windows n x.chunk ≤ 2*N) (h : DeckOK N (stamps n x.chunk)) :
    Supported (quantum N) (start x eq) := by
  intro i
  constructor
  · exact ((show Built (Equiv.refl _) 1 from ⟨.id _⟩).pairing
      (numeral_banks n hs hk)).up (by unfold quantum reserve; omega)
  · have sc := cell_le hs
    apply Built.up
      (((show Built (Equiv.refl _) 1 from ⟨.id _⟩).both ⟨.swap ..⟩).seq
        (((show Built (Equiv.refl _) 1 from ⟨.id _⟩).both
          ((show Built (pop (n:=n) (s:=s) (k:=k) (es:=stamps n x.chunk)) (cells s)
            from ⟨.initial ..⟩).inv.seq ⟨.cast _⟩)).seq (stocked_ok x i hs hk h)))
    unfold quantum; omega

theorem renewed (x : Board s n (k+1) es V) (h : Supported p x) (hs : s ≤ 2*N) :
    Supported (p+quantum N) (k:=k) (fun i => renew (x i)) := by
  intro i
  have sc := cell_le hs
  exact ⟨((h i).1.pairing (numeral_fields (x i).w hs)).up (by unfold quantum; omega),
    ((show Built (bankShift (X:=(x i).P) (w:=(x i).w) k (pop (n:=n) (es:=es))) (cells s)
      from ⟨.renew ..⟩).seq (h i).2).up (by unfold quantum; omega)⟩

end ThinMatmul.LiveCap.Inventory.Address
