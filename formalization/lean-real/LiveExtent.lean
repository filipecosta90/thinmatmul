import LiveUpper

/-! One retained site has polynomially many addresses, with an
absolute exponent independent of the dyadic scale. -/
namespace ThinMatmul.LiveCap
open PackedBranch (Job Shapes Dots Plan Layout Pooled returned inputs outputs events events_spec loan pools)
open Population (r ell)
open ThinMatmul.Dyadic (level)
variable {s n d : ℕ} {jobs : List Job} {V : Dots}
    {F G : Shapes s} {q : Plan s jobs F G} {z : Adaptive}

theorem Site.incoming_bound (u : Site n d s jobs V) (i : Fin 3) :
    V i ≤ 2^(33 * scale s n) := by
  let t : PackedFourier.Ticket := ⟨s,u.before ++ jobs :: u.after⟩
  let w := ZeroTilt.moves u.T i
  have hn := u.hn
  have ok : PackedPool.Trace s w := (ZeroTilt.prescribed u.T i).trace (by omega) u.bound
  obtain ⟨U,W,⟨lay⟩⟩ := u.align.2.2
  have valid : ∀ x ∈ pools (ZeroTilt.moves u.T) (level n) (ell n) u.bands, PackedPool.Valid (x i) := by
    intro x hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx
    exact (PackedPool.block_stats ok _ b).1
  have e : loan s (level n) (ell n) i = 2^(29*scale s n) := by
    unfold loan scale r
    congr 1
    ring
  have size : ((blocks n u.bands).take u.before.length).flatten.length ≤ r n*ell n := by
    have bound : u.bands.length ≤ r n*ell n :=
      PackedPool.group_length (Population.level_ell n).1 (Population.ell_pos n) u.group
    have tall : (blocks n u.bands).flatten.length = u.bands.length := by
      rw [blocks,List.length_flatten,List.map_reverse,List.sum_reverse,← List.length_flatten,
        BlockVariance.parts_flat (Nat.pow_pos (Population.ell_pos n))]
    apply le_trans _ (tall.le.trans bound)
    have e := congrArg (fun bs : List (List ℕ) => bs.flatten.length)
      (List.take_append_drop u.before.length (blocks n u.bands))
    rw [List.flatten_append,List.length_append] at e
    exact (Nat.le_add_right ..).trans_eq e
  have h : dots n s (t.blocks.take u.before.length) i ≤ 2^(33 * scale s n) := by
    unfold dots
    rw [layout_cut lay i valid,pools,← List.map_take,List.map_map,e]
    refine (pool_upper ok (n^50) (level n) (2^(29*scale s n))
      ((blocks n u.bands).take u.before.length) (Nat.pow_pos (by omega))).trans ?_
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have t₁ : 4*s*(r n*ell n) ≤ 4*scale s n := by
      rw [scale,← mul_assoc,← mul_assoc,← mul_assoc 4 s]
      exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 3 ≠ 0) (ell n))
    have := (Nat.mul_le_mul_left (4*s) size).trans t₁
    omega
  rw [u.input_eq]; simpa only [t,List.take_left] using h

theorem Site.jobs_size (u : Site n d s jobs V) (mark : Marked (Adaptive.cfg n z) u.chunk q) :
    jobs.length ≤ 4*r n*ell n^2 := by
  have h (l : List ℕ) :
      (l.flatMap (fun k => (SingleRun.Trace.bandPairs n k).reverse)).length ≤ r n*l.length := by
    induction l with
    | nil => simp
    | cons k l ih =>
      rw [List.flatMap_cons,List.length_append,List.length_reverse,SingleRun.Trace.bandPairs,
        Dyadic.band_length,List.length_cons,Nat.mul_succ,add_comm (_*_)]
      exact Nat.add_le_add (Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)) ih
  have h' : (ZeroTilt.pairs n u.chunk).length ≤ r n*ell n^2 :=
    (h u.chunk.reverse).trans (by rw [List.length_reverse]; exact Nat.mul_le_mul_left _ u.short.2)
  obtain ⟨b₀,eq,_,_,_,size,_⟩ := mark.clock
  conv_lhs at h' => rw [eq]
  rw [size,mul_assoc]
  exact Nat.mul_le_mul_left _ h'

theorem Site.product (u : Site n d s jobs V) (mark : Marked (Adaptive.cfg n z) u.chunk q) :
    s*jobs.length ≤ 4*scale s n := by
  refine (Nat.mul_le_mul_left s (u.jobs_size mark)).trans ?_
  rw [scale,show s*(4*r n*ell n^2) = 4*(s*r n*ell n^2) by ring]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (Population.ell_pos n) (by decide)))

private theorem cube (k : ℕ) : (2*k)^3 ≤ 64*2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases hk : k < 4
    · interval_cases k <;> decide
    have u := Nat.pow_le_pow_left (show 4*(2*(k+1)) ≤ 5*(2*k) by omega) 3
    rw [mul_pow,mul_pow 5] at u
    rw [pow_succ 2 k]
    omega

theorem Site.scale_bound (u : Site n d s jobs V) : scale s n ≤ 512*(n*d) := by
  have hn := u.hn
  have a : ell n ^ 3 ≤ 64 * r n :=
    (Nat.pow_le_pow_left (Population.level_ell n).2 3).trans (cube _)
  have b := (Population.mesh_size (by omega : 257 ≤ n)).2.2
  refine (Nat.mul_le_mul (Nat.mul_le_mul_right (r n) u.narrow) a).trans ?_
  rw [show 2*d*r n*(64*r n) = (r n*r n)*(128*d) by ring]
  exact (Nat.mul_le_mul_right _ b).trans_eq (by ring)

end ThinMatmul.LiveCap
