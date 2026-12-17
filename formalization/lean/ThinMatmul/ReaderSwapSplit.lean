import ThinMatmul.ReaderSwapDual
import ThinMatmul.BinaryBasis

/-!
# The binary split in a single residue

Identify the finite quotient with the reversed middle interval in
the polynomial split, and prove that the ordinary block in copy
coordinates is precisely the image of U on each parallel split.
The exchanged action is independent of the choice of lift.
-/

namespace ThinMatmul.ReaderSwap
open ThinMatmul.Panel ThinMatmul.PolynomialSplit Lean.Grind
universe u
variable {K : Type u} [CommRing K] {n m c : Nat} {second : Bool}

theorem horner (x : Rows K (m+1)) (k : Nat) :
    combine 1 m x k = total (List.finRange (m+1)) (fun i => shift i.val (x i) k) := by
  induction m generalizing k with
  | zero => simp [combine,List.finRange_succ,shift,Semiring.add_zero]
  | succ m ih =>
    rw [combine,List.finRange_succ,total_cons,total_map,add_at]
    have h : shift (0 : Fin (m+2)).val (x 0) k = x 0 k := by simp [shift]
    rw [h]
    apply congrArg (x 0 k + ·)
    cases k with
    | zero =>
      simp [shift,total_zero]
    | succ k =>
      rw [shift,ite_eq_left (by omega),Nat.succ_sub_one,ih]
      apply total_congr
      intro i _
      simp [tail,shift]

def segment (b c : Nat) (x : Rows K m) (k : Fin c) :=
  total (List.finRange m) (fun j => shift j.val (x j) (b+k.val))

theorem segment_rev (x : Rows K (m+1)) (k : Fin c) :
    segment n c x k = BinarySplit.Q 1 n c x (c-1-k.val) := by
  simp only [BinarySplit.Q,middle,ite_eq_left (show c-1-k.val < c by omega),
    show n+c-1-(c-1-k.val) = n+k.val by omega]
  exact (horner x _).symm

theorem segment_kernel (hm : 0 < m) (size : m = n+c) (x : Rows K m) (hx : Fits (n+1) x) :
    (∀ k, segment n c x k = 0) ↔ ∃ f, Fits n f ∧ BinarySplit.U 1 f = x := by
  cases m with
  | zero => omega
  | succ m =>
    rw [← BinarySplit.kernel (b := n) (r := 1) (c := c) (by omega) hx]
    constructor
    · intro h
      funext i
      by_cases hi : i < c
      · have e' := h ⟨c-1-i,by omega⟩
        rw [segment_rev] at e'
        simp only [show c-1-(c-1-i) = i by omega] at e'
        exact e'
      · simp [BinarySplit.Q,middle,hi]
    · intro h k
      rw [segment_rev,h]
      rfl

/-- The off-diagonal block of the reader basis does not affect the
    exchanged diagonal. This holds for any choice of polynomial lift. -/
theorem exchange_action {t a : Nat} (ht : t ≤ a) (x : Rows K (m+1)) :
    BinarySplit.Q 1 (n+a) c (shiftRows t x) =
      PolynomialSplit.transpose c t (BinarySplit.Q 1 n (c+a) x) := by
  funext i
  rw [BinarySplit.Q,combine_shift]
  simp only [PolynomialSplit.transpose,PolynomialSplit.low,drop,BinarySplit.Q,middle]
  by_cases h : i < c
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left (by omega),shift,ite_eq_left (by omega),
      show n+a+c-1-i-t = n+(c+a)-1-(t+i) by omega]
  · simp [h]

def row (x : Array K second n) (i : Fin (n+1)) : Rows K (p second n) :=
  fun j k => if h : k < n+1 then x (i,j) ⟨k,h⟩ else 0

theorem fits_row (x : Array K second n) (i : Fin (n+1)) : Fits (n+1) (row x i) := by
  intro j k hk
  simp [row,Nat.not_lt.mpr hk]

theorem quotient_row (x : Array K second n) (i : Fin (n+1)) (k : Fin (a1 second n)) :
    quotient x (i,k) = segment n (a1 second n) (row x i) k := rfl

theorem kernel_iff (hn : 0 < n) (x : Array K second n) :
    Kernel x ↔ ∀ i, ∃ f, Fits n f ∧ BinarySplit.U 1 f = row x i := by
  have eq (i : Fin (n+1)) := segment_kernel (Nat.lt_trans hn (apart hn)) rfl
    (row x i) (fits_row x i)
  constructor
  · intro h i
    exact (eq i).mp fun k => h (i,k)
  · intro h t
    exact (eq t.1).mpr (h t.1) t.2

abbrev Children (K : Type u) (second : Bool) (n : Nat) :=
  Fin (n+1) → Rows K (p second n+1)

def Valid (f : Children K second n) := ∀ i, Fits n (f i)

def synthesis (f : Children K second n) : Array K second n :=
  fun z k => BinarySplit.U 1 (f z.1) z.2 k.val

theorem row_synthesis (f : Children K second n) (hf : Valid f) (i : Fin (n+1)) :
    row (synthesis f) i = BinarySplit.U 1 (f i) := by
  funext j k
  unfold row synthesis
  split
  · rfl
  · exact (BinarySplit.U_fits 1 (hf i) j k (by omega)).symm

theorem synthesis_kernel (hn : 0 < n) (f : Children K second n) (hf : Valid f) :
    Kernel (synthesis f) :=
  (kernel_iff hn _).mpr fun i => ⟨f i,hf i,(row_synthesis f hf i).symm⟩

theorem onto_kernel (hn : 0 < n) (x : Array K second n) (hx : Kernel x) :
    ∃ f, Valid f ∧ synthesis f = x := by
  have h := (kernel_iff hn _).mp hx
  refine ⟨fun i => Classical.choose (h i),fun i => (Classical.choose_spec (h i)).1,?_⟩
  funext z k
  exact (congrFun (congrFun (Classical.choose_spec (h z.1)).2 z.2) k.val).trans
    (by simp [row])

theorem one_to_one (hn : 0 < n) (f g : Children K second n) (hf : Valid f) (hg : Valid g)
    (e : synthesis f = synthesis g) : f = g := by
  have mono {m : Nat} (h : n < m) (v w : Rows K (m+1)) (hv : Fits n v)
      (hw : Fits n w) (he : BinarySplit.U 1 v = BinarySplit.U 1 w) : v = w := by
    cases m with
    | zero => omega
    | succ m => exact BinarySplit.injective (by omega) hv hw he
  funext i
  apply mono (apart hn) _ _ (hf i) (hg i)
  rw [← row_synthesis f hf i,← row_synthesis g hg i,e]

/-- The first diagonal is a bijection, with inverse obtained by restoring
    the kernel vector and then solving the U equations. -/
theorem ordinary_diagonal (hn : 0 < n) (x : Array K second n) (hx : Ordinary hn x) :
    ∃ f, Valid f ∧ project hn (synthesis f) = x ∧
      ∀ g, Valid g → project hn (synthesis g) = x → g = f := by
  obtain ⟨f,hf,e⟩ := onto_kernel hn (restore x) (restored hn x)
  refine ⟨f,hf,by rw [e,project_restore hn x hx],?_⟩
  intro g hg eq
  apply one_to_one hn g f hg hf
  rw [e,← eq,restore_project hn _ (synthesis_kernel hn g hg)]

end ThinMatmul.ReaderSwap
