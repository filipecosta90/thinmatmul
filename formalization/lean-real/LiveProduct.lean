import LiveCrop

/-! The incoming size of every batch in the aligned ticket divides
the exact padded-digit product. Thus extra class multiplicities,
inactive positions and the shared indices are all usable as one
integer factor in the block's physical implementation. -/
namespace ThinMatmul.LiveCap
open Population (ell r ell_lower level_ell)
open ThinMatmul.Dyadic (level)
open SingleRun (Trace mesh)
open PackedBranch (Job Shapes Dots Layouts Pools finalDots loan pools)
open PackedFourier (Ticket)
open BlockVariance (Move blockMoves tuples parts)
noncomputable section
variable {μ : ℕ} {plain : Bool}

variable {n s : ℕ} {bands pre rest : List ℕ}
  {before after : List (List Job)} {jobs : List Job} {t : Ticket}
open PackedPool (input output pairHistory blockHistory)

theorem batch_mass (p u : ℕ) (w : PackedPool.Choice) (h : w.length ≤ 2*s) :
    input (PackedPool.batch p w) ∣ (p*u)^(2*s) := by
  have eq : input (PackedPool.batch p w) = p^w.length := by
    simp [input,PackedPool.batch,List.map_map,Function.comp_def]
  rw [eq,Nat.mul_pow]
  exact dvd_mul_of_dvd_left (pow_dvd_pow p h) _

theorem pair_mass {w : PackedPool.Moves} (trace : PackedPool.Trace s w)
    (q : Dyadic.Pair) (hq : q.Valid) :
    input (pairHistory w q) ∣ (tuples (BlockVariance.pairMoves s q)).size := by
  have h : q.u-2+1+1 = q.u := by have := hq.1; omega
  rw [BlockVariance.tuples_size,BlockVariance.pairMoves,pairHistory,PackedPool.input_append]
  simp only [List.map_append,List.map_replicate,List.prod_append,List.prod_replicate,
    ReaderSwap.mass,Move.n,h]
  rw [(ReaderSwap.moves (q.u-2+1)).1,(ReaderSwap.moves (q.u-2+1)).2,h]
  exact mul_dvd_mul (batch_mass _ _ _ (trace q hq false).1)
    (batch_mass _ _ _ (trace q hq true).1)

theorem digit_product {I : Type} (l : List I) (a : I → PackedPool.History) (m : I → List Move)
    (ok : ∀ i ∈ l, input (a i) ∣ (tuples (m i)).size) :
    input (l.flatMap a) ∣ (tuples (l.flatMap m)).size := by
  induction l with
  | nil => simp [input,BlockVariance.tuples_size]
  | cons i l ih =>
    have step := mul_dvd_mul (ok i List.mem_cons_self)
      (ih (fun j hj => ok _ (List.mem_cons_of_mem _ hj)))
    rw [List.flatMap_cons,List.flatMap_cons,PackedPool.input_append,BlockVariance.tuples_size,
      List.map_append,List.prod_append]
    rwa [BlockVariance.tuples_size,BlockVariance.tuples_size] at step

theorem trace_product {w : PackedPool.Moves} (trace : PackedPool.Trace s w)
    (b : ℕ) (ls : List ℕ) :
    input (blockHistory w b ls) ∣ (tuples (blockMoves s b ls)).size := by
  apply digit_product
  intro j _
  apply digit_product
  intro q hq
  apply pair_mass trace q
  obtain ⟨lo,_,h⟩ := Dyadic.band_range hq
  exact ⟨by have := Dyadic.visits_pos j b; omega,by rw [h]; exact Dyadic.stride_pos ..⟩

theorem aligned_counts {bs : List (List Job)} {xs : List Pools} {F G : Shapes s}
    (h : Layouts s bs xs F G) (k : ℕ) (cut : bs[k]? = some jobs) :
    ∃ x, xs[k]? = some x ∧ ∀ i, PackedPool.Same (PackedBranch.events jobs i) (x i) := by
  induction h generalizing k with
  | done => simp at cut
  | @step j bs x xs F G H _ counts _ ih =>
    cases k with
    | zero =>
      obtain rfl : j = jobs := Option.some.inj cut
      exact ⟨x,rfl,counts⟩
    | succ k => exact ih k cut

variable {T : SingleRun.Trace s n μ}

theorem events_aligned (align : ZeroTilt.Aligned T bands t)
    (cut : t.blocks = before ++ jobs :: after) (i : Fin 3) :
    PackedPool.Same (PackedBranch.events jobs i)
      (blockHistory (ZeroTilt.moves T i) (level n) (piece n bands before.length)) := by
  have eq : t.blocks[before.length]? = some jobs := by
    rw [cut,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]; rfl
  obtain ⟨F,G,⟨lay⟩⟩ := align.2.2
  obtain ⟨x,hx,count⟩ := aligned_counts lay before.length eq
  have lt := (aligned_cut align cut).2
  change ((blocks n bands).map _)[before.length]? = some x at hx
  rw [List.getElem?_map,List.getElem?_eq_getElem lt,Option.map_some] at hx
  have e := Option.some.inj hx
  subst x
  rw [piece,List.getElem?_eq_getElem lt,Option.getD_some]
  exact count i

theorem divides [Fact (μ^2 ≤ n)] (hn : 513 ≤ n) (align : ZeroTilt.Aligned T bands t)
    (cut : t.blocks = before ++ jobs :: after) (i : Fin 3) :
    input (PackedBranch.events jobs i) ∣
      (tuples (blockMoves s (level n) (piece n bands before.length))).size := by
  have he := (PackedPool.active_equal (events_aligned align cut i)).1
  rw [(PackedBranch.events_spec jobs i).2.1] at he
  apply dvd_trans _ (trace_product ((ZeroTilt.prescribed T i).trace (by omega : 4 ≤ n) Fact.out)
    (level n) (piece n bands before.length))
  rw [he]
  rw [(PackedPool.cancel_skips (blockHistory (ZeroTilt.moves T i) (level n) (piece n bands before.length))).1]
  exact dvd_mul_left _ _

end
end ThinMatmul.LiveCap
