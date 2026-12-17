import ThinMatmul.SamplerCounting

/-!
The packet sampler in Lemma A.2.  We count all rectangular obstructions
exactly, then use Bernoulli's inequality on integers to show that the
union bound is strict. No probabilistic or asymptotic hypothesis.
-/
namespace ThinMatmul.Sampler
open ScanCost PacketExpansion
set_option exponentiation.threshold 2500
set_option maxRecDepth 4096

/-- Bernoulli's inequality with the denominators cleared. -/
theorem bernoulli (x y m : Nat) :
    (x + m*y) * x^m ≤ x * (x+y)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.pow_succ, Nat.pow_succ, ← Nat.mul_assoc x ((x+y)^m)]
    refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ ih)
    rw [Nat.succ_mul]
    calc
      _ = ((x + m*y + y)*x) * x^m := by grind
      _ ≤ ((x + m*y)*(x+y)) * x^m :=
        Nat.mul_le_mul_right _ (by grind)
      _ = _ := by ac_rfl

/-- If a draw hits with probability at least 1/1536, the failure rate
in 2304 independent draws is below 1/4. The integer comparison at
the end amounts to 4 · 6^9 < 7^9. -/
theorem draw_gap {x y : Nat} (pos : 0 < x) (small : x ≤ 1536*y) :
    4 * x^2304 < (x+y)^2304 := by
  have step : 7*x^256 ≤ 6*(x+y)^256 := by
    apply Nat.le_of_mul_le_mul_left _ pos
    calc
      x * (7 * x^256) = (7*x)*x^256 := by ac_rfl
      _ ≤ (6*(x+256*y))*x^256 := Nat.mul_le_mul_right _ (by omega)
      _ = 6 * ((x+256*y)*x^256) := by rw [Nat.mul_assoc]
      _ ≤ 6 * (x * (x+y)^256) := Nat.mul_le_mul_left _ (bernoulli x y 256)
      _ = _ := by ac_rfl
  have h := Nat.pow_le_pow_left step 9
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h
  apply Nat.lt_of_mul_lt_mul_left (a := 6^9)
  rw [← Nat.mul_assoc]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by decide : 6^9*4 < 7^9)
    (Nat.pow_pos pos)) h

theorem draw_budget {N m n b : Nat} (h : 4 * m^2304 < N^2304) (le : m ≤ N)
    (pm : 0 < m) (pb : 0 < b) (ample : 2304*b ≤ n) :
    4^b * m^n < N^n := by
  have h' := Nat.pow_lt_pow_left h (Nat.ne_of_gt pb)
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h'
  have a := Nat.mul_lt_mul_of_lt_of_le h' (Nat.pow_le_pow_left le (n-2304*b))
    (Nat.pow_pos (Nat.lt_of_lt_of_le pm le))
  rwa [Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add, Nat.add_sub_of_le ample] at a

theorem sample_general {w d k D b : Nat} (hw : 0 < w) (space : d+4*w ≤ 2*b)
    (hk : 0 < k) (hk' : k ≤ d) (ample : 2304*b ≤ D*k) :
    ∃ sample : Nat → List (Fin (4*w)), (∀ p < d, (sample p).length = D) ∧
      Hits sample d k := by
  let m := 4*w - cutoff w 384
  have hi : w ≤ cutoff w 384 * 384 :=
    (cutoff_le_iff (by decide : 0 < 384)).mp (Nat.le_refl _)
  have lo : cutoff w 384 ≤ w :=
    (cutoff_le_iff (by decide : 0 < 384)).mpr (by omega)
  have pm : 0 < m := by unfold m; omega
  have gap : 4*m^2304 < (4*w)^2304 := by
    have id : m + cutoff w 384 = 4*w := by unfold m; omega
    rw [← id]
    exact draw_gap pm (by omega)
  have hd : 0 < d := Nat.lt_of_lt_of_le hk hk'
  have pos : 0 < b := by omega
  have budget := draw_budget gap (by unfold m; omega) pm pos ample
  let l := List.range d
  let a := List.finRange (4*w)
  have lsize : l.length = d := List.length_range
  have asize : a.length = 4*w := List.length_finRange
  have nb : (sets l k).length * (sets a (cutoff w 384)).length ≤ 4^b := by
    refine Nat.le_trans (Nat.mul_le_mul List.filter_sublist.length_le
        List.filter_sublist.length_le) ?_
    rw [subsets_length, subsets_length, lsize, asize, ← Nat.pow_add]
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) space
    rw [Nat.pow_mul] at h
    exact h
  have bound : (sets l k).length * (sets a (cutoff w 384)).length *
      (m^(D*k) * a.length^(D*(l.length-k))) < a.length^(D*l.length) := by
    rw [lsize, asize, ← Nat.mul_assoc]
    have p : 0 < 4*w := by omega
    have h := Nat.mul_lt_mul_of_pos_right
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ nb) budget)
      (Nat.pow_pos (n := D*(d-k)) p)
    rwa [← Nat.pow_add, ← Nat.left_distrib, Nat.add_sub_of_le hk'] at h
  let test := fun (r : List (Fin (4*w))) i => decide (i ∉ r)
  have cnt : ∀ r, r.Sublist a → r.length = cutoff w 384 → a.countP (test r) = m := by
    intro r hr ht
    have nd : a.Nodup := List.nodup_finRange _
    rw [show test r = fun x => decide (x ∉ r) from rfl,
        miss_count nd (hr.nodup nd) hr.subset, ht, asize]
  have perm : ∀ r s, r.Perm s → ∀ i, test r i = test s i := by
    intro r s h i
    simp [test, h.mem_iff]
  obtain ⟨f,flen,hf⟩ := no_rectangles D k _ m List.nodup_range
      (List.nodup_finRange _) test cnt perm bound
  refine ⟨f, fun i hi => flen i (List.mem_range.mpr hi), ?_⟩
  intro ps np sp kp ts nt kt
  apply Classical.byContradiction
  intro miss
  apply hf ps np sp kp ts nt (fun i _ => List.mem_finRange i) kt
  intro p hp i hi
  exact decide_eq_true fun hit => miss ⟨p,hp,i,hit,hi⟩

/-- Matches the packet-size constant 6/ξ = 2304 of Lemma A.2. -/
theorem exists_sample {w d k D : Nat} (hw : 0 < w) (fit : 4*w ≤ d)
    (hk : 0 < k) (hk' : k ≤ d) (ample : 2304*d ≤ D*k) :
    ∃ sample : Nat → List (Fin (4*w)), (∀ p < d, (sample p).length = D) ∧
      Hits sample d k :=
  sample_general hw (b := d) (by omega) hk hk' ample

/-- A version covering w up to d, including a single starting position. -/
theorem exists_sample_small {w d k D : Nat} (hw : 0 < w) (fit : w ≤ d)
    (hk : 0 < k) (hk' : k ≤ d) (ample : 6912*d ≤ D*k) :
    ∃ sample : Nat → List (Fin (4*w)), (∀ p < d, (sample p).length = D) ∧
      Hits sample d k :=
  sample_general hw (b := 3*d) (by omega) hk hk' (by omega)

end ThinMatmul.Sampler
