import LiveCut

/-! A fixed product simultaneously admits every actual monomial
length. The high power of two in the entry shape pays for the
monomial coordinate. Shared-index lengths come from the dot crop. -/
namespace ThinMatmul.LiveChart.Cut
open PackedBranch (Job Dots Shapes Plan)
open Population (ell)
open LiveCap (Site Marked)
open ThinMatmul.Dyadic (level Pair)
open ReaderPolicy.DyadicBlock
open ReaderResidue (Shape)
open BlockVariance (blockMoves parts Tuple)
noncomputable section
variable {n d s I : ℕ} {V : Dots} {jobs : List Job} {F : Shapes s}
    {u : Site n d s jobs V} {ls : List ℕ} (t : Cut u F ls)

theorem powers {b k : ℕ} (hn : 4 ≤ n) (hr : 2^level n ≤ n) (h : k ≤ ell n)
    (ts : List (Fin (ReaderResidue.stride (level n) b))) :
    cells (entries b k hn hr h ts) = (n^92*(n^92*2^(b+k)))^ts.length := by
  induction ts with
  | nil => simp [cells,entries]
  | cons a ts ih =>
    rw [List.length_cons,pow_succ',← ih]
    rfl

theorem cell_count : cells t.ps = (n^92)^(2*s) * (2^(t.base+ls.length))^s := by
  rw [ps,powers,List.length_replicate]
  rw [pow_mul (n^92),← mul_pow,pow_two,mul_assoc]

theorem all : (List.ofFn (MultiState.Shape.x ∘ F)).prod = (2^t.top)^s := by
  have e : MultiState.Shape.x ∘ F = fun _ => 2^t.top := funext t.size
  rw [e,List.ofFn_const,List.prod_replicate_nat]

include t in
theorem count_pos : 0 < (parts (ell n) u.chunk).length :=
  List.length_pos_of_mem t.member

theorem divides (I : ℕ) : cells t.ps ∣ u.passive I F := by
  rw [cell_count,Site.passive,t.all]
  apply Nat.mul_dvd_mul
  · apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_right
    apply dvd_mul_of_dvd_right
    exact pow_dvd_pow _ (Nat.le_mul_of_pos_right _ t.count_pos)
  · exact pow_dvd_pow_of_dvd (pow_dvd_pow _ t.extent) _

theorem kept_pos (u : Site n d s jobs V) (i : Fin 3) :
    0 < V i/u.space ∧ 0 < u.kept i := by
  have p : 0 < u.space := LiveCap.volume_pos u.hn _ _ _
  have h := Nat.div_pos ((Nat.le_mul_of_pos_left u.space
    (Nat.two_pow_pos _)).trans (u.large i).2) p
  exact ⟨h,Nat.mul_pos h p⟩

def free (I : ℕ) := u.passive I F / cells t.ps

theorem exact_size (I : ℕ) : t.free I * cells t.ps = u.passive I F :=
  Nat.div_mul_cancel (t.divides I)

theorem free_pos (pos : 0 < I) : 0 < t.free I := by
  have pn : 0 < n := by have := u.hn; omega
  have sh : 0 < LiveCap.shared s n u.chunk := Nat.pow_pos (Nat.pow_pos pn)
  have h : 0 < u.passive I F := by
    rw [Site.passive,t.all]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos pos (Nat.mul_pos (kept_pos u 2).1 sh))
      (kept_pos u 1).2) (Nat.pow_pos (Nat.two_pow_pos _))
  rw [← t.exact_size] at h
  exact Nat.pos_of_mul_pos_right h

theorem split_exists : ∃ e : Tuple t.rest × Tuple (bundle (D u ls) t.ps) ≃ Tuple u.word,
    ∀ x y, BlockVariance.center ℝ u.word (e (x,y)) =
      BlockVariance.center ℝ t.rest x + BlockVariance.center ℝ (bundle (D u ls) t.ps) y := by
  obtain ⟨e,h⟩ := reorder t.perm
  exact ⟨(combine _ _).trans e,fun x y => (h _).trans (add _ _ x y)⟩

end
end ThinMatmul.LiveChart.Cut
