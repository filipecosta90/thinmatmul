import Adaptive
import ChainRouteConsume

/-! The board at an exact prefix uses the same dimensions as the
chronological shared-width evaluator, with the prefix removed. -/
namespace ThinMatmul.LiveCap.Inventory
open PackedBranch (Job Dots Shapes Plan Layout)
open PackedBranch.Parallel (Flow Method)
open IntegralAlgebra (K)
open PackedHistory (Rank Batch Policy History)
open Adaptive (cfg)
open ReaderPolicy.Shared
noncomputable section
variable {m n s k : ℕ} {hm : 0 < m} {j : Job} {V W : Dots}
    {z : Adaptive} {e : Stamp} {es rs ts : List Stamp}
    {bs cs : List Batch} {P : Policy ℕ bs} {v : History bs}
    {R : Policy ℕ cs} {ws : List (List Stamp)} {x : Board s n k es V}
    {jobs : List Job} {F G : Shapes s} {q : Plan s jobs F G}
    {f : Flow (K hm) s W q V} {y : Board s n k ts W}

theorem Sweep.shape (h : Sweep z x rs P v y) : es = rs ++ ts := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ _ _ ih => exact congrArg (List.cons _) ih

theorem Mapped.consume_at {x : Board s n k (rs ++ ts) V} (h : Mapped (cfg n z) rs ws x f)
    (slice : Segment P v (PackedLink.natural q.policy) R) (length : rs.length = bs.length) :
    ∃ (V' : Dots) (y : Board s n k ts V')
      (jobs' : List Job) (F' : Shapes s) (q' : Plan s jobs' F' G)
      (f' : Flow (K hm) s W q' V'),
      Sweep z x rs P v y ∧ Mapped (cfg n z) [] ws y f' ∧
        policyPair (PackedLink.natural q'.policy) = policyPair R := by
  obtain ⟨V',es',y,jobs',F',q',f',sweep,mapped,same⟩ := h.consume slice length
  have e : ts = es' := List.append_cancel_left sweep.shape
  subst es'
  exact ⟨V',y,jobs',F',q',f',sweep,mapped,same⟩

theorem advance_step {u : Method (K hm) j} (x : Board s n k (e::es) V)
    (l : Layout s j) (h : Rank j.batch) (r : Match (cfg n z) e u) (b : Bool) :
    (advance x l h r (if b then 2 else 1)).w =
    (fun i : Fin s => update 0 i.val b ((glyph e).second,(glyph e).n) j.batch
        (PackedLink.active l.active).roots ((PackedLink.active l.active).exchange h)
        ((x (if b then 2 else 1)).w i)) := by
  have same : ((glyph e).second,(glyph e).n) = (u.second,u.n) := by
    apply Prod.ext r.second.symm
    have pos := r.stamp.valid.1
    rw [r.parameter]; unfold glyph BlockVariance.Move.n; dsimp; omega
  rw [same,PackedLink.exchange]
  refine Eq.trans ?_ (update_eq l u h (x (if b then 2 else 1)).w b).symm
  have eq : ((if b then 2 else 1 : Fin 3) = j.batch.held) ↔
      0 ≠ j.batch.held ∧ b = axis j.batch := by
    unfold axis
    generalize j.batch.held = i
    cases b <;> fin_cases i <;> decide
  by_cases h₁ : (if b then 2 else 1 : Fin 3) = j.batch.held
  · rw [ite_eq_left (eq.mp h₁),h₁,held_advance]
    rfl
  exact (other_width x l h r _ h₁).trans (ite_eq_right (mt eq.mpr h₁)).symm

theorem Sweep.follow_eq (h : Sweep z x rs P v y) (d : Parameters) (t : ℕ)
    (align : ∀ j (lt : j < rs.length), d (t+j) = ((glyph rs[j]).second, (glyph rs[j]).n)) (b : Bool) :
    (y (if b then 2 else 1)).w = fun i : Fin s =>
      follow 0 i.val b d P (ranks v) t ((x (if b then 2 else 1)).w i) := by
  induction h generalizing t with
  | nil => rfl
  | @cons _ _ e _ rs _ _ _ _ _ _ x l h r P v _ _ ih =>
    rw [ih (t+1) (fun j lt => by
      rw [show t+1+j=t+(j+1) by omega]; exact align (j+1) (Nat.succ_lt_succ lt))]
    funext i
    rw [ranks,follow_rank,advance_step]
    exact congrArg (follow _ _ _ _ _ _ _)
      (congrArg (fun a => update _ _ _ a _ _ _ _) (align 0 (Nat.zero_lt_succ _)).symm)

end
end ThinMatmul.LiveCap.Inventory
