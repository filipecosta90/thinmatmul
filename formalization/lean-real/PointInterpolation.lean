import ReadersComplete

/-! Packing batches with arbitrary interpolation points. The global restriction
uses the same root lengths, copies and output dimensions for every
choice of distinct evaluation points inside the reservation. -/
set_option autoImplicit false
set_option maxRecDepth 6800
namespace ThinMatmul.PackedFourier
open MultiTensor PackedRestriction
open PackedHistory (Batch)
open PackedBranch (Dots Shapes config batches)
open SingleRun (run issued admissible columns radix)
open MultiState (Config)
universe u

structure Interpolation (K : Type u) (n : ℕ) (l : List Batch) where
  P : Dimensions
  q : Points K P
  distinct : ∀ a i, i < columns (radix n) l → Function.Injective (q a i)
  room : PackedReserve.Within (columns (radix n) l) (SingleRun.out n l) P
  cap : PackedReserve.Within (columns (radix n) l) P (PackedReserve.reserve n (SingleRun.out n l))

open scoped Classical in
noncomputable def Chain.interpolate {K : Type u} [Lean.Grind.Field K] {s n : ℕ}
    {ts : List Ticket} {F G : Shapes s} (p : Chain s n ts F G) (hn : 0 < n)
    (small : ∀ l ∈ trace ts, admissible n l)
    (supply : ∀ l ∈ trace ts, Interpolation K n l) (I : ℕ) (V : Dots) :
    Restriction ((config I V F).tensor K)
      ((config (run n I (trace ts)) (roll n V ts) G).tensor K) := by
  induction p generalizing I V with
  | done => exact Restriction.pass (Config.distinct _)
  | @step a b bs F J ts W π E g tail ih =>
    let t := Ticket.mk a bs
    let o := supply _ List.mem_cons_self
    let f := PackedReserve.fixed g I (Nat.pow_pos hn) (SingleRun.radix_size n).1
      (SingleRun.columns_spec.mpr (Nat.le_refl _)) (small _ List.mem_cons_self)
      (SingleRun.right n (batches bs)) _ o.q o.distinct o.room o.cap
    exact (carry π E V f).thenDo (ih (fun l h => small l (List.mem_cons_of_mem _ h))
      (fun l h => supply l (List.mem_cons_of_mem _ h)) (issued n I (batches bs)) (pay n V t))

end ThinMatmul.PackedFourier

namespace ThinMatmul.BudgetTransfer
open RunLoans MultiTensor PackedFourier SingleRun IntegralAlgebra

/-- Apply this to the packed witness supplied by RunLoans.packing_batches.
The roots are chosen before the field or the interpolation data. -/
theorem Packed.distinct_points {n d L M : ℕ} {a : Three n d M} {plain : Bool}
    (b : Packed L a plain) :
    ∃ y u : ℕ, y+u+1 = 2^n ∧
      ∀ (K : Type) [Lean.Grind.Field K], (∀ l ∈ a.lists, Interpolation K n l) →
        Nonempty (Restriction
          ((PackedBranch.config (entries L n d) (RunLoans.initial L d)
            (fun _ : Fin (2*d) => MultiState.rootX y u)).tensor K)
          (OuterBlocks.simultaneous K (actualCopies L a) (final L a 1) (final L a 2) (final L a 0))) := by
  let path := b.path
  refine ⟨path.y,path.u,path.size,?_⟩
  intro K ring supply
  let t := path.built
  have hn := t.hn
  let q := t.path.interpolate (by omega)
    (fun _ h => (a.each (by omega) t.hm t.hd t.hu (t.agrees ▸ h)).1)
    (fun l h => supply l (t.agrees ▸ h)) (entries L n d) (RunLoans.initial L d)
  let v := Prepared.balance b.paid path.matchJobs
  have copies : actualCopies L a ≤ SingleRun.run n (entries L n d)
      (trace (path.ts++path.us++path.vs)) := by rw [t.agrees]; exact le_rfl
  exact ⟨q.thenDo (terminal _ copies (v 1) (v 2) (v 0) t.live)⟩

end ThinMatmul.BudgetTransfer
