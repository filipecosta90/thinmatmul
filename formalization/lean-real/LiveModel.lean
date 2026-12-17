import LivePart
import LiveReader
import ChainSplitSelected
import ChainLive
import ChainActiveRows

/-! The quantitative part of a retained block follows from the
dyadic partition alone. It does not depend on the held ranks, the
branch data, or the assignment of active addresses. -/
namespace ThinMatmul.LiveChart
open IntegralAlgebra WindowPower ReaderPolicy ChainRows.Prefix.Machine
open Initial (radius reserve)
open PackedHistory (History Batch)
open VectorBranch (On Selected)
open Population (ell r)
open ThinMatmul.Dyadic (level)
open BlockVariance (parts blockMoves Tuple Move)
open MultiTensor (delta)
open scoped Classical
noncomputable section
variable {m n D s p : ℕ} {hm : 0 < m} {X Y : Type}
    {xs : List X} {ys : List Y} {l : List Batch} {bs : List ℕ}

theorem reserve_room (hn : 513 ≤ n) (hs : s ≤ 4*D) : s ≤ reserve n D := by
  have big := LiveCap.large hn
  rw [reserve]
  apply hs.trans
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (by
    have := Nat.mul_le_mul (show 32 ≤ r n from big.2.1) big.1
    omega)

theorem windows (short : bs.length ≤ ell n^2) :
    (parts (ell n) bs).length ≤ 2*ell n := by
  have pos := Population.ell_pos n
  apply Nat.le_of_mul_le_mul_right _ pos
  have sz := BlockVariance.parts_count pos bs
  rw [pow_two] at short
  have := Nat.le_mul_of_pos_right (ell n) pos
  rw [Nat.mul_assoc]
  omega

theorem duration (hn : 513 ≤ n) (hd : D ≤ n^5) (hs : s ≤ 4*D)
    (ws : List ℕ) (small : ws.length ≤ ell n) :
    s * DyadicBlock.ticks (level n) ws.reverse ≤ n^7 := by
  let hn' : 2 ≤ n := by omega
  let hr : 2^level n ≤ n := (Population.mesh_size (by omega)).2.1
  let ps := DyadicBlock.entries 0 ws.length (show 4 ≤ n by omega) hr small
    (List.replicate s ⟨0,ReaderResidue.stride_pos _ _⟩)
  have sz : ps.length = s := by simp [ps,DyadicBlock.entries]
  have eq := (LiveCap.ordered (E 1) (level n) ws.reverse hn' hr ps).length_eq
  rw [Residues.move_count,sz] at eq
  change s * (DyadicBlock.Dual.perRoot (level n) ws.reverse).length ≤ _
  rw [eq]
  exact (Nat.le_succ _).trans (count hn hd hs (by
    rw [List.length_reverse,pow_two]
    exact small.trans (Nat.le_mul_of_pos_right _ (Population.ell_pos n))))

abbrev Family (m n s : ℕ) (g : On xs → ℝ) (l : List Batch) :=
  History l → WindowData (E m) n s g

def Timed {g : On xs → ℝ} (n s : ℕ) (ds : List ℕ) (W : Family m n s g l) : Prop :=
  ∀ j, (W j).reset.moves = s*DyadicBlock.ticks (level n) ds.reverse

theorem durations {g : On xs → ℝ} {ws : List (Family m n s g l)} {ps : List (List ℕ)}
    (timed : List.Forall₂ (Timed n s) ps ws) (W : Family m n s g l) (hw : W ∈ ws) :
    ∃ ds ∈ ps, Timed n s ds W := by
  induction timed with
  | nil => cases hw
  | @cons a b as bs h _ ih =>
    rcases List.mem_cons.mp hw with rfl|hw
    · exact ⟨_,List.mem_cons_self,h⟩
    obtain ⟨ds,mem,h⟩ := ih hw
    exact ⟨ds,List.mem_cons_of_mem _ mem,h⟩

theorem model (hn : 513 ≤ n) (hd : D ≤ n^5) (hs : s ≤ 4*D)
    (short : bs.length ≤ ell n^2)
    (F : History l → Y → X → K hm)
    {ms : List Move} (same : ms.Perm (blockMoves s (level n) bs))
    (f : Tuple ms × Fin p ≃ On xs)
    (e : ∀ j : History l, (Σ _ : Selected 0 j, On ys) ↪ On xs)
    (ws : List (Family m n s (grade f) l))
    (timed : List.Forall₂ (Timed n s) (parts (ell n) bs) ws)
    (valid : ∀ j, WindowData.independent (ws.map (· j)) ∧
      ∀ w y, WindowData.allowed (ws.map (· j)) (e j ⟨w,y⟩))
    (test : ∀ j (w : Selected 0 j) (y : On ys) (x : On xs),
      (extension hm).h.map (WindowData.totalMap (ws.map (· j)) (delta (e j ⟨w,y⟩)) x) =
        F w.val y.val x.val) : Space.Model n D xs ys F := by
  obtain ⟨rows,nd,outer⟩ := law hn hd hs short (radius n+1) (Schedule.fin p)
    (List.nodup_finRange _) same f
  refine ⟨s,grade f,rows,e,ws,hs,reserve_room hn hs,nd,outer,
    timed.length_eq.symm.le.trans (windows short),?_,?_,?_,
    fun j => (valid j).1,fun j => (valid j).2,test⟩
  · intro W hw i j
    obtain ⟨_,_,h⟩ := durations timed W hw
    exact (h i).trans (h j).symm
  · intro W hw j
    obtain ⟨ds,mem,h⟩ := durations timed W hw
    exact (h j).le.trans (duration hn hd hs ds (BlockVariance.parts_short
      (Population.ell_pos _) _ _ mem))
  · exact fun W _ j x => Edge.SplitHeight.selected hn ((W j).setup x)

end
end ThinMatmul.LiveChart
