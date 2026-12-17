import ChainWindows

/-! The local window condition in the symmetric case. The construction
in LinearConstruction proves this condition. Here we handle group
composition, column transforms and the total grade estimate. -/
namespace ThinMatmul.BudgetTransfer
open ChainRows IntegralAlgebra
open SmoothOrders (Reserved lengthAt maxBits needed commonBits paddedAt charge choices)
open PackedBranch (Group)
open SingleRun (Three transforms)
open ShortListScale (Φ)
noncomputable section
variable {μ : ℕ} {plain : Bool}
variable {n d L M C p m : ℕ} {a : Three n d μ}

namespace Packed
variable (b : Packed L a plain) {w : needed n a.lists → ℕ}
  (R : Reserved n (2^maxBits n) (lengthAt n a.lists) p m w)
  (small : m ≤ 2^commonBits n)
  (reader : Group.Reader (K R.1))

theorem window_loaders
    (order : let f := charge (paddedAt w)
             ((transforms n a.lists).map f).sum + 2*d*(f (2^n)+f (2^(n+1))) ≤ 11620*(n*d))
    (hm : 1001 ≤ M) (hc : 2*(36*M+120100)+8 ≤ C/2)
    (x : b.Windows R reader) (v : b.Companions R small reader M) :
    Nonempty (Loaders b R reader C) := by
  have hn := b.path.built.hn
  have fan : n^210 ≤ n^C := Nat.pow_le_pow_right (by omega) (by omega)
  exact b.loaders R reader
    (b.ready_of_active_width R reader (by omega) fan (b.window_active R small reader hm x v))
    (b.chain_paid (paddedAt w) order (fun _ => stageLimit n M) hm hc
      (fun _ _ => ⟨le_rfl,le_rfl,le_rfl⟩))

end Packed

def WindowEvaluation : Prop :=
  ∃ L M N : ℕ, 184801 ≤ L ∧ 1001 ≤ M ∧
    ∀ n ≥ N, ∀ hn : 513 ≤ n, ∀ d, Φ n ≤ d → d ≤ n^5 →
    ∀ z, let a := traces hn d z
         Nonempty (Packed L a) → ∃ b : Packed L a,
          ∀ (p : choices n) (m : ℕ) (w : needed n a.lists → ℕ),
          ∀ (R : Reserved n (2^maxBits n) (lengthAt n a.lists) p.val m w)
            (small : m ≤ 2^commonBits n),
          ∃ reader, b.Windows R reader ∧
            (reader = Group.direct _ ∨ b.Companions R small reader M)

private theorem room (x y : ℕ) : ∃ C, x ≤ C ∧ y ≤ C/2 := ⟨x+2*y,by omega,by omega⟩

set_option maxRecDepth 6000 in
theorem groups_of_windows (h : WindowEvaluation) : GroupEvaluation := by
  obtain ⟨L,M,N,hL,hM,windows⟩ := h
  obtain ⟨C,hc,cap⟩ := room (2*(7*L+10267+2)) (2*(36*M+120100)+8)
  refine ⟨L,C,N,hL,hc,?_⟩
  intro n hn ge d hd hu z a v
  obtain ⟨b,hb⟩ := windows n hn ge d hd hu z v
  refine ⟨b,?_⟩
  intro p m w R small order
  obtain ⟨reader,x,hv⟩ := hb p m w R small
  refine ⟨reader,b.window_loaders R small reader order hM cap x ?_⟩
  rcases hv with rfl|hv
  · exact b.direct_vectors R small hM
  · exact hv

theorem construction_of_windows (h : WindowEvaluation) : Construction :=
  construction_of_groups (groups_of_windows h)

end
end ThinMatmul.BudgetTransfer
