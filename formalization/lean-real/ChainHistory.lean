import ChainTicket
import ChainStageActive

/-! The three history sums are the input to the column programs. The
conclusion uses the actual arrays, charges and restored rank. -/
namespace ThinMatmul.BudgetTransfer
open ChainRows IntegralAlgebra
open SmoothOrders (Reserved lengthAt maxBits needed commonBits paddedAt charge choices)
open PackedBranch (Group Job Shapes batches)
open PackedFourier (Ticket loan)
open SingleRun (Three transforms)
open ShortListScale (Φ)
noncomputable section
variable {μ : ℕ} {plain : Bool}
variable {n d L M C p m : ℕ} {a : Three n d μ}
  (b : Packed L a plain) {w : needed n a.lists → ℕ}
  (R : Reserved n (2^maxBits n) (lengthAt n a.lists) p m w)
  (small : m ≤ 2^commonBits n) (reader : Group.Reader (K R.1))

namespace Packed

def HistorySums (M : ℕ) : Prop :=
  ∀ {t : ℕ} {bs : List (List Job)} {U W : Shapes t}
      (g : Group t (n^50) bs (loan t n) U W) (hl : batches bs ∈ a.lists) (I : ℕ),
    Occurs g b.path.built.path → GroupSize.Regular U →
    0 < SingleRun.issued n I (batches bs) →
    let pos : 0 < n^50 := Nat.pow_pos (by have := b.path.built.hn; omega)
    xStages b.path.built R g pos hl small reader (b.arrays R.1) I (stageLimit n M) ∧
    yStages b.path.built R g pos hl small reader (b.arrays R.1) I (2^(M*d)) (stageLimit n M) ∧
    zStages b.path.built R g pos hl small reader (b.arrays R.1) I (2^(M*d)) (stageLimit n M)

def due (n d M : ℕ) (f : ℕ → ℕ) (t : Ticket) :=
  wiring + (columnCost n d f (batches t.blocks) + stageLimit n M)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
theorem active_of_history (hm : 1001 ≤ M) (h : b.HistorySums R small reader M) :
    b.ActiveGroups R reader (2^(M*d)) (due n d M (paddedAt w)) := by
  intro s bs U W g hl I seen reg positive
  have hn := b.path.built.hn
  have good := (a.each (by omega) b.path.built.hm b.path.built.hd b.path.built.hu hl).1
  obtain ⟨x,y,z⟩ := h g hl I seen reg positive
  exact Arrays.active_played b.path.built R g (Nat.pow_pos (by omega)) hl small reader
    (b.arrays R.1) rfl (b.width hm) (stageLimit n M) good x y z

theorem history_loaders
    (order : let f := charge (paddedAt w)
             ((transforms n a.lists).map f).sum + 2*d*(f (2^n)+f (2^(n+1))) ≤ 11620*(n*d))
    (hm : 1001 ≤ M) (hc : 2*(36*M+120100)+8 ≤ C/2)
    (h : b.HistorySums R small reader M) :
    Nonempty (Loaders b R reader C) :=
  b.load_groups R reader (by omega) (b.active_of_history R small reader hm h)
    (b.chain_paid (paddedAt w) order (fun _ => stageLimit n M) hm hc
      (fun _ _ => ⟨le_rfl,le_rfl,le_rfl⟩))

end Packed

def Histories : Prop :=
  ∃ L M N : ℕ, 184801 ≤ L ∧ 1001 ≤ M ∧
    ∀ n ≥ N, ∀ hn : 513 ≤ n, ∀ d, Φ n ≤ d → d ≤ n^5 →
    ∀ z, let a := traces hn d z
         Nonempty (Packed L a) → ∃ b : Packed L a,
          ∀ (p : choices n) (m : ℕ) (w : needed n a.lists → ℕ),
          ∀ (R : Reserved n (2^maxBits n) (lengthAt n a.lists) p.val m w)
            (small : m ≤ 2^commonBits n),
          ∃ reader, b.HistorySums R small reader M

private theorem large (x y : ℕ) : ∃ C, x ≤ C ∧ y ≤ C/2 := ⟨x+2*y,by omega,by omega⟩

set_option maxRecDepth 6000 in
theorem groups_of_histories (h : Histories) : GroupEvaluation := by
  obtain ⟨L,M,N,hl,hm,ok⟩ := h
  obtain ⟨C,c₁,c₂⟩ := large (2*(7*L+10267+2)) (2*(36*M+120100)+8)
  refine ⟨L,C,N,hl,c₁,?_⟩
  intro n hn ge d hd hu z a v
  obtain ⟨b,hb⟩ := ok n hn ge d hd hu z v
  refine ⟨b,?_⟩
  intro p m w R small order
  obtain ⟨r,hr⟩ := hb p m w R small
  exact ⟨r,b.history_loaders R small r order hm c₂ hr⟩

theorem construction_of_histories (h : Histories) : Construction :=
  construction_of_groups (groups_of_histories h)

end
end ThinMatmul.BudgetTransfer
