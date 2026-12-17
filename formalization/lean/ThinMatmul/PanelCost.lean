import ThinMatmul.PanelAssembly
import ThinMatmul.ScanCost

/-!
# Product count for the block construction

The schedule stores all entries and all rows above the marginal cutoff.
For each stored position there is one main product per coordinate and
one correction per occupied group for each ordered pair of layouts.
-/

namespace ThinMatmul.Panel
open ThinMatmul.DisjointRecovery ThinMatmul.ScanCost
variable {t d : Nat} {D H I J : Type}

def options (alpha : Schedule D) : Schedule (Option D) where
  entries := none :: alpha.entries.map some
  covers
    | none => by simp
    | some i => by simp [alpha.covers i]

theorem option_letters (alpha : Schedule D) :
    (options alpha).entries.countP (fun i => !i.isNone) = alpha.size ∧
    (options alpha).entries.countP Option.isNone = 1 := by
  simp only [options, Schedule.size]
  induction alpha.entries <;> simp_all

def extra (alpha : Schedule D) (t : Nat) :=
  (indices (options alpha) t).filter (fun k => decide (t ≤ 8 * card (free k)))

def storage (alpha : Schedule D) (t : Nat) :=
  (indices alpha t).map (fun x i => some (x i)) ++ extra alpha t

theorem storage_covers (alpha : Schedule D) (k : Key t D)
    (hk : t ≤ 8 * card (free k) ∨ ∃ x : Word t D, k = fun i => some (x i)) :
    k ∈ storage alpha t := by
  apply List.mem_append.mpr
  rcases hk with hk|⟨x,rfl⟩
  · exact .inr (List.mem_filter.mpr ⟨indices_cover _ _,decide_eq_true hk⟩)
  · exact .inl (List.mem_map.mpr ⟨x,indices_cover _ _,rfl⟩)

theorem recovery_in_storage [DecidableEq D] (alpha : Schedule D) (hs : List (Word t D))
    (h : Word t D) (S : Mask t) (size : 2 * card S = t) :
    only (fun k => k ∈ storage alpha t) (recover hs h S) :=
  only_mono _ _ _ (recover_stored hs h S size) (storage_covers alpha)

theorem counted_free (k : Key t D) :
    (List.ofFn k).countP Option.isNone = card (free k) := by
  have eq : (List.finRange t).map k = List.ofFn k := by
    apply List.ext_getElem
    · simp
    · intros; simp
  rw [← eq, List.countP_map]; rfl

theorem extra_count (alpha : Schedule D) (t : Nat) :
    (extra alpha t).length = count (options alpha).entries Option.isNone 1 8 t := by
  unfold extra count
  rw [← indices_roundtrip, List.countP_map, List.countP_eq_length_filter]
  congr 2
  funext k
  simp [counted_free, cutoff_le_iff, Nat.mul_comm]

theorem extra_bound (alpha : Schedule D) (large : 16^8 ≤ alpha.size) (t : Nat) :
    (extra alpha t).length * 8^t ≤ alpha.size^t := by
  rw [extra_count]
  obtain ⟨hm,hr⟩ := option_letters alpha
  exact (word_counts _ Option.isNone (a := 1) (b := 8) (by decide) (by decide)
    hm hr (by simpa using large) t).1

theorem storage_bound (alpha : Schedule D) (large : 16^8 ≤ alpha.size) (t : Nat) :
    (storage alpha t).length * 2^t ≤ alpha.size^t * (2^t + 1) := by
  have hp : (extra alpha t).length * 2^t ≤ alpha.size^t :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2 ≤ 8) t))
      (extra_bound alpha large t)
  rw [storage, List.length_append, List.length_map, indices_size, Nat.add_mul, Nat.mul_add,
    Nat.mul_one]
  omega

theorem card_compl (S : Mask d) : card (compl S) + card S = d := by
  have a : card (fun _ : Fin d => true) = d := by
    unfold card
    rw [List.countP_eq_length.mpr (by simp), List.length_finRange]
  have h := diff_size (S := fun _ => true) (J := S) (fun _ _ => rfl)
  rw [a] at h
  exact h

variable [DecidableEq D]

theorem group_count (alpha : Schedule D) (z : D) (xs : List (Word d D))
    (C A : Mask d) :
    (groups xs C A).length ≤ alpha.size ^ card (compl (diff C A)) := by
  let F := diff C A
  let fill := fun (k : Key d D) i => (k i).getD z
  apply count_codes alpha _ (uniq_nodup _) _ (fun k => coord (compl F) (fill k))
    (fun _ _ => coord_len _ _)
  intro i hi j hj eq
  obtain ⟨x,_,rfl⟩ := (mem_image ..).mp hi
  obtain ⟨y,_,rfl⟩ := (mem_image ..).mp hj
  apply (clip_eq ..).mpr
  intro a ha
  have he := (coord_eq ..).mp eq a (by simp [F,compl,ha])
  simpa [clip,fill,ha] using he

theorem group_bound (alpha : Schedule D) (z : D) (xs : List (Word d D))
    (pos : 0 < alpha.size) (C A : Mask d) (sep : d ≤ 8 * card (diff C A)) :
    (groups xs C A).length ≤ alpha.size ^ (d - d/8) := by
  apply Nat.le_trans (group_count alpha z xs C A)
  have := card_compl (diff C A)
  apply Nat.pow_le_pow_right pos
  omega

theorem flat_bound (l : List I) (f : I → List J) (b : Nat)
    (h : ∀ i ∈ l, (f i).length ≤ b) :
    (l.flatMap f).length ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih (fun j hj => h j (by simp [hj]))) (h i (by simp))

abbrev Slot (d : Nat) (D H : Type) := Word d D ⊕ H × H × Key d D

variable [DecidableEq H] (xs : List (Word d D)) (hs : List H) (C : H → Mask d)

def slots : List (Slot d D H) :=
  xs.map Sum.inl ++ hs.flatMap (fun j =>
    (hs.filter (fun h => decide (h ≠ j))).flatMap (fun h =>
      (groups xs (C j) (C h)).map (fun k => Sum.inr (j,h,k))))

theorem slots_bound (alpha : Schedule D) (z : D) (pos : 0 < alpha.size)
    (sep : ∀ j ∈ hs, ∀ h ∈ hs, h ≠ j → d ≤ 8 * card (diff (C j) (C h))) :
    (slots xs hs C).length ≤ xs.length + hs.length * (hs.length * alpha.size ^ (d-d/8)) := by
  rw [slots,List.length_append,List.length_map]
  apply Nat.add_le_add_left
  apply flat_bound
  intro j hj
  refine Nat.le_trans (flat_bound _ _ _ ?_) (Nat.mul_le_mul_right _
    (List.length_filter_le _ hs))
  intro h hh
  obtain ⟨ha,ne⟩ := List.mem_filter.mp hh
  rw [List.length_map]
  exact group_bound alpha z xs pos _ _ (sep j hj h ha (of_decide_eq_true ne))

/-- At the manuscript's d = 512t, even p ≥ 2 is enough for this
    correction estimate. Only the storage estimate uses p ≥ 16^8. -/
theorem correction_budget {p : Nat} (large : 2 ≤ p) (size : d = 512*t) :
    (p^t * (p^t * p^(d-d/8))) * 2^t ≤ p^d := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left large t))
  rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
  apply Nat.pow_le_pow_right (by omega)
  omega

theorem slots_relative (alpha : Schedule D) (z : D) (large : 2 ≤ alpha.size)
    (size : d = 512*t) (allX : xs.length = alpha.size ^ d) (allH : hs.length = alpha.size ^ t)
    (sep : ∀ j ∈ hs, ∀ h ∈ hs, h ≠ j → d ≤ 8 * card (diff (C j) (C h))) :
    (slots xs hs C).length * 2 ^ t ≤ alpha.size ^ d * (2^t + 1) := by
  have b := slots_bound xs hs C alpha z (by omega) sep
  rw [allX,allH] at b
  apply Nat.le_trans (Nat.mul_le_mul_right _ b)
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_one]
  exact Nat.add_le_add_left (correction_budget large size) _

/-- Combining the storage and correction estimates costs at most a
    3/2^t relative excess in the number of products. -/
theorem joint_budget {a b x y r : Nat} (positive : 0 < r)
    (ha : a*r ≤ x*(r+1)) (hb : b*r ≤ y*(r+1)) :
    (a*b)*r ≤ (x*y)*(r+3) := by
  apply Nat.le_of_mul_le_mul_right _ positive
  calc
    (a*b)*r*r = (a*r)*(b*r) := by grind
    _ ≤ (x*(r+1))*(y*(r+1)) := Nat.mul_le_mul ha hb
    _ = x*y*((r+1)*(r+1)) := by grind
    _ ≤ x*y*((r+3)*r) := Nat.mul_le_mul_left _ (by grind)
    _ = (x*y)*(r+3)*r := by grind

end ThinMatmul.Panel
