import ChainRaise

/-! It suffices to compile a single active group from the actual chain.
Restoring the spectator and avoiding overlaps are handled here. -/
namespace ThinMatmul.BudgetTransfer.Packed
open ChainRows GroupSize
open IntegralAlgebra (K Prepared padded_group)
open IntegralAlgebra.Initial (width radius reserve)
open SmoothOrders (Reserved lengthAt maxBits needed)
open PackedFourier (Ticket trace played loan)
open PackedBranch (Group Job Shapes batches)
open SingleRun (Three)
open ShortListScale (Φ)
noncomputable section
variable {μ : ℕ} {plain : Bool}
variable {n d L C Q m p : ℕ} {a : Three n d μ}
  (b : Packed L a plain) {w : needed n a.lists → ℕ}
  (R : Reserved n (2^maxBits n) (lengthAt n a.lists) p m w)
  (choice : Group.Reader (K R.1))

def ActiveGroups (Q : ℕ) (fee : Ticket → Limit) (P : ℕ := width n) : Prop :=
  ∀ {s : ℕ} {bs : List (List Job)} {U W : Shapes s}
    (g : Group s (n^50) bs (loan s n) U W) (hl : batches bs ∈ a.lists) (I : ℕ),
    Occurs g b.path.built.path → Regular U → 0 < SingleRun.issued n I (batches bs) →
    (b.arrays R.1).Active n d 7 P Q (n^29) ((radius n+1)^reserve n d)
      (fee ⟨s,bs⟩) (played g I (Nat.pow_pos (by have := b.path.built.hn; omega))
        (a.each (by have := b.path.built.hn; omega) b.path.built.hm
          b.path.built.hd b.path.built.hu hl).1 (padded_group R _ hl) choice)

def carried (fee : Ticket → Limit) (t : Ticket) := wiring+wiring+fee t+wiring

theorem height (hn : 513 ≤ n) (hc : 29 ≤ C) : n^29 ≤ bitCap n C := by
  have h : n ≤ Φ n := Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left (phi_bounds hn).1)
  have le : n^29 ≤ 2^(29*Φ n) := by
    rw [Nat.mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (h.trans (Nat.lt_two_pow_self).le) _
  exact le.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hc))

set_option maxRecDepth 3500 in
set_option maxHeartbeats 800000 in
theorem ready_of_active_width {P : ℕ} {fee : Ticket → Limit} (hc : 110 ≤ C) (fan : P ≤ n^C)
    (ok : b.ActiveGroups R choice Q fee P) :
    b.Ready R choice C (n^C) Q (bitCap n C) (carried fee) := by
  intro s t bs U W π E g mem I V seen
  dsimp only
  intro reg pre post i j
  have h := b.path.built
  have hn := h.hn
  have pos := b.suffix_positive R _ post
  have start := (joined ..).mp reg
  have stop := (joined π W E).mpr ⟨start.1.group g,start.2⟩
  have hl := b.belongs (batches bs)
    (List.mem_map_of_mem (f := fun t : Ticket => batches t.blocks) mem)
  have active := ok g hl I seen start.1 pos.copies
  let f := played g I (Nat.pow_pos (by omega : 0 < n)) (a.each (by omega) h.hm h.hd h.hu hl).1
    (padded_group R _ hl) choice
  have room := b.padded_room R _ reg pre ((PackedFourier.carry π E V f).thenDo post)
  exact (Arrays.carry π E V f i j _ room stop pos active).raise
    (by omega) (by omega) fan le_rfl (height hn (by omega))

theorem ready_of_active {fee : Ticket → Limit} (hc : 110 ≤ C)
    (ok : b.ActiveGroups R choice Q fee) :
    b.Ready R choice C (n^C) Q (bitCap n C) (carried fee) := by
  intro s t bs U W π
  have hn := b.path.built.hn
  exact b.ready_of_active_width R choice hc ((IntegralAlgebra.Initial.width_bound hn).trans
    (Nat.pow_le_pow_right (by omega : 0 < n) (show 31 ≤ C by omega))) ok π

theorem load_groups {fee : Ticket → Limit} (hc : 110 ≤ C)
    (ok : b.ActiveGroups R choice Q fee)
    (cost : Paid n d C Q (finish (bill (carried fee) b.tickets + wiring))) :
    Nonempty (Loaders b R choice C) :=
  b.loaders R choice (b.ready_of_active R choice hc ok) cost

end
end ThinMatmul.BudgetTransfer.Packed
