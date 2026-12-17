import LiveDigits

/-! Reindex the chronological prefixes of ticket blocks, retaining
the full incoming dot while charging only previous floor losses. -/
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

theorem layout_lengths {bs : List (List Job)} {xs : List Pools}
    {F G : Shapes s} (h : Layouts s bs xs F G) : bs.length = xs.length := by
  induction h with
  | done => rfl
  | step _ _ _ ih => exact congrArg Nat.succ ih

/-- The dot before block k depends on the trace counts, including
that prefix's successive integer floors. -/
theorem layout_cut {bs : List (List Job)} {xs : List Pools}
    {F G : Shapes s} (h : Layouts s bs xs F G) (i : Fin 3)
    (ok : ∀ x ∈ xs, PackedPool.Valid (x i)) (H : ℕ) (V : Dots) (k : ℕ) :
    finalDots H (bs.take k) V i =
      PackedPool.run H (V i) ((xs.take k).map (fun x => x i)) := by
  induction h generalizing V k with
  | done => simp [finalDots,PackedPool.run]
  | @step j bs x xs F G W _ counts tail ih =>
    cases k with
    | zero => rfl
    | succ k =>
      have eq := (PackedPool.independent H (V i) (PackedBranch.events_spec j i).1
        (ok x List.mem_cons_self) (counts i)).2
      rw [List.take_succ_cons,List.take_succ_cons,List.map_cons,PackedPool.run,← eq,
        finalDots,ih (fun _ h => ok _ (List.mem_cons_of_mem _ h))]
      rfl

def blocks (n : ℕ) (bands : List ℕ) := (parts (ell n ^ 2) bands).reverse

def dots (n s : ℕ) (bs : List (List Job)) :=
  finalDots (n^50) bs (loan s (level n) (ell n))

variable {T : Trace s n μ}

theorem aligned_cut (align : ZeroTilt.Aligned T bands t)
    (cut : t.blocks = before ++ jobs :: after) :
    ((blocks n bands)[before.length]?).getD [] ∈ parts (ell n^2) bands ∧
      before.length < (blocks n bands).length := by
  obtain ⟨F,G,⟨lay⟩⟩ := align.2.2
  have h := layout_lengths lay
  rw [cut,List.length_append,List.length_cons,pools,List.length_map] at h
  have lt : before.length < (blocks n bands).length := by unfold blocks; omega
  rw [List.getElem?_eq_getElem lt,Option.getD_some]
  exact ⟨List.mem_reverse.mp (List.getElem_mem ..),lt⟩

theorem aligned_prefix [Fact (μ^2 ≤ n)] (hn : 513 ≤ n) (hs : 0 < s)
    (group : bands ∈ mesh n) (align : ZeroTilt.Aligned T bands t)
    (k : ℕ) (i : Fin 3) :
    2^(28*scale s n) ≤ dots n s (t.blocks.take k) i := by
  let w := ZeroTilt.moves T
  have trace : PackedPool.Trace s (w i) := (ZeroTilt.prescribed T i).trace (by omega) Fact.out
  obtain ⟨F,G,⟨lay⟩⟩ := align.2.2
  have ok : ∀ x ∈ pools (ZeroTilt.moves T) (level n) (ell n) bands, PackedPool.Valid (x i) := by
    intro x hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx
    exact (PackedPool.block_stats trace _ b).1
  rw [dots,layout_cut lay i ok,pools,← List.map_take,List.map_map]
  have e : loan s (level n) (ell n) i = 2^(29*scale s n) := by
    unfold loan scale r
    congr 1
    ring
  rw [e]
  exact prefix_bound hn hs trace group (List.take_append_drop k _).symm

/-- A prefix can finance any short block, independently of which
pair was chosen for a root or whether the root was active. -/
theorem incoming [Fact (μ^2 ≤ n)] (hn : 513 ≤ n) (hs : 0 < s) (group : bands ∈ mesh n)
    (align : ZeroTilt.Aligned T bands t)
    {tail : List (List Job)} (cut : t.blocks = before ++ tail) (i : Fin 3) :
    2^(28*scale s n) ≤ dots n s before i := by
  have h := aligned_prefix hn hs group align before.length i
  rwa [cut,List.take_left] at h

def piece (n : ℕ) (bands : List ℕ) (k : ℕ) :=
  ((blocks n bands)[k]?).getD []

theorem slack {V F : ℕ} (incoming : 2^(28*scale s n) ≤ V)
    (small : F ≤ 2^(6*scale s n)) : 2^(22*scale s n)*F ≤ V := by
  apply (Nat.mul_le_mul_left _ small).trans
  rw [← pow_add,show 22*scale s n+6*scale s n=28*scale s n by omega]
  exact incoming

theorem block [Fact (μ^2 ≤ n)] (hn : 513 ≤ n) (hs : 0 < s) (group : bands ∈ mesh n)
    (align : ZeroTilt.Aligned T bands t)
    (cut : t.blocks = before ++ jobs :: after) (i : Fin 3) :
    let b := piece n bands before.length
    let V := dots n s before i
    b ∈ parts (ell n^2) bands ∧ b.length ≤ ell n^2 ∧
    2^(28*scale s n) ≤ V ∧ 2^(22*scale s n) * footprint s n b ≤ V := by
  have h := incoming hn hs group align cut i
  have mem := (aligned_cut align cut).1
  have short := BlockVariance.parts_short (Nat.pow_pos (Population.ell_pos n)) _ _ mem
  exact ⟨mem,short,h,slack h (footprint_size hn s short)⟩

end
end ThinMatmul.LiveCap
