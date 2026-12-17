import ThinMatmul.ReaderResidueParts

/-!
# Number of positions in a fixed part

The dyadic mesh uses r = 2^a. A window starts at an arbitrary lowest
dyadic level b₀, and spans at most ℓ levels. For d the stride at b₀,
every length in the window is bounded by (2r·2^ℓ)d. The index within
its residue together with the two shared indices codes a position.
-/

namespace ThinMatmul.ReaderResidue
open ThinMatmul.ReaderSwap ThinMatmul.Copies
variable {a b b₀ ℓ N L d v w : Nat}

def stride (a b : Nat) := 2^(b-a)

theorem stride_pos (a b : Nat) : 0 < stride a b := Nat.pow_pos (by decide)

theorem stride_formula (a b : Nat) : stride a b = max 1 (2^b / 2^a) := by
  by_cases e : a ≤ b
  · rw [Nat.pow_div e (by decide)]
    exact (Nat.max_eq_right (stride_pos a b)).symm
  · have h := Nat.pow_lt_pow_right (a := 2) (by decide) (show b < a by omega)
    simp [stride,Nat.div_eq_of_lt h,show b-a = 0 by omega]

theorem stride_divides (a : Nat) (lo : b₀ ≤ b) : stride a b₀ ∣ stride a b :=
  Nat.pow_dvd_pow _ (by omega)

theorem stride_ratio (a : Nat) (hi : b ≤ b₀+ℓ) :
    stride a b ≤ 2^ℓ * stride a b₀ := by
  unfold stride
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem mesh_length (a b : Nat) : 2^(b+1) ≤ 2 * 2^a * stride a b := by
  unfold stride
  rw [Nat.pow_succ]
  rw [Nat.mul_comm _ 2,Nat.mul_assoc,← Nat.pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem window_length (a : Nat) (hi : b ≤ b₀+ℓ) (len : L ≤ 2^(b+1)) :
    L ≤ (2*2^a*2^ℓ)*stride a b₀ := by
  rw [Nat.mul_assoc (2*2^a)]
  exact Nat.le_trans len (Nat.le_trans (mesh_length a b)
    (Nat.mul_le_mul_left _ (stride_ratio a hi)))

theorem radii (hN : 2 ≤ N) (lo : 2^(ℓ-1) < N) :
    2^((ℓ+1)/2) ≤ N ∧ 2^ℓ ≤ N^2 := by
  constructor
  · by_cases h : 2 ≤ ℓ
    · exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.le_of_lt lo)
    · exact Nat.le_trans (Nat.pow_le_pow_right (i := (ℓ+1)/2) (j := 1)
        (by decide) (by omega)) hN
  · have h := Nat.mul_le_mul (Nat.le_of_lt lo) hN
    rw [← Nat.pow_succ,← Nat.pow_two] at h
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) h

theorem monomial_bound (hN : 2 ≤ N) (hr : 2^a ≤ N) (hl : 2^ℓ ≤ N^2) :
    2*2^a*2^ℓ ≤ N^4 := by
  refine Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul hN hr) hl) ?_
  rw [← Nat.pow_two,← Nat.pow_add]
  exact Nat.le_refl _

theorem shared_bound (cfg : Nat → Nat → Pair) (bases : Nat → Nat)
    (pos : ∀ i, 0 < bases i) (hl : 2^ℓ ≤ N^2) (used : b ≤ ℓ) :
    window cfg bases (N^92) b ≤ N^94 := by
  apply Nat.le_trans (window_bound cfg bases pos _ _)
  have h := Nat.le_trans (Nat.pow_le_pow_right (by decide) used) hl
  exact Nat.le_trans (Nat.mul_le_mul_right _ h) (Nat.le_of_eq (Nat.pow_add N 2 92).symm)

abbrev Slot (hd : 0 < d) (t : Fin d) (v w L : Nat) :=
  Fin v × Fin w × {i : Fin L // label hd i.val = t}

def index {M : Nat} (hd : 0 < d) (t : Fin d) (fit : L ≤ M*d)
    (x : Slot hd t v w L) : Fin (v*w*M) :=
  combine (combine x.1 x.2.1) ⟨x.2.2.val.val / d,
    (Nat.div_lt_iff_lt_mul hd).mpr (Nat.lt_of_lt_of_le x.2.2.val.isLt fit)⟩

theorem combine_inj {i j : Nat} {x x' : Fin i} {y y' : Fin j}
    (eq : combine x y = combine x' y') : x = x' ∧ y = y' := by
  have p : 0 < j := Nat.lt_of_le_of_lt (Nat.zero_le _) y.isLt
  exact ⟨by simpa using congrArg (major p) eq,by simpa using congrArg (minor p) eq⟩

theorem index_inj {M : Nat} (hd : 0 < d) (t : Fin d) (fit : L ≤ M*d)
    (x y : Slot hd t v w L) (eq : index hd t fit x = index hd t fit y) : x = y := by
  obtain ⟨xy,ij⟩ := combine_inj eq
  obtain ⟨h₁,h₂⟩ := combine_inj xy
  refine Prod.ext h₁ (Prod.ext h₂ (Subtype.ext (Fin.ext ?_)))
  have h₃ : x.2.2.val.val / d = y.2.2.val.val / d := congrArg Fin.val ij
  exact (label_pos hd _).symm.trans (by
    rw [x.2.2.property.trans y.2.2.property.symm,h₃,label_pos])

theorem part_size (N : Nat) (sv : v ≤ N^94) (sw : w ≤ N^94) {M : Nat} (sm : M ≤ N^4) :
    v*w*M ≤ N^192 := by
  apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul sv sw) sm)
  rw [← Nat.pow_add,← Nat.pow_add]
  exact Nat.le_refl _

theorem list_bound {I : Type} {M : Nat} (code : I → Fin M)
    (inj : ∀ i j, code i = code j → i = j) (l : List I) (nd : l.Nodup) : l.length ≤ M := by
  have h : (l.map code).Nodup := List.Pairwise.map _ (fun i j ne e => ne (inj i j e)) nd
  have sub : l.map code ⊆ List.finRange M := fun i _ => List.mem_finRange i
  simpa using h.length_le_of_subset sub

theorem positions (hN : 2 ≤ N) (hr : 2^a ≤ N) (hl : 2^ℓ ≤ N^2)
    (hi : b ≤ b₀+ℓ) (len : L ≤ 2^(b+1)) (sv : v ≤ N^94) (sw : w ≤ N^94)
    (t : Fin (stride a b₀)) (l : List (Slot (stride_pos a b₀) t v w L)) (nd : l.Nodup) :
    l.length ≤ N^192 := by
  have fit := window_length a hi len
  exact Nat.le_trans (list_bound (index _ t fit) (index_inj _ t fit) l nd)
    (part_size N sv sw (monomial_bound hN hr hl))

end ThinMatmul.ReaderResidue
