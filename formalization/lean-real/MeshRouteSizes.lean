import MeshDepth

/-! Propagate an absolute height bound across every block on a
schedule, then use the actual mesh length to keep the bound within
the simultaneous allocation. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh.RouteSize
open Scale PackedBranch ShortListScale
open Population (ell r)
variable {s N c n H : ℕ} {F G : Shapes s} {j : Job}

theorem Live.mono (h : Live H j) (le : H ≤ N) : Live N j :=
  fun pos => ⟨(h pos).1.trans le,(h pos).2.trans le⟩

theorem group {ls : List (List Job)} {V : Dots} (g : Group s H ls V F G) (hc : 0<c)
    (cap : ∀ l ∈ ls, ∀ j ∈ l, j.p+1 ≤ c) (start : Fits N F) :
    Fits (c^(batches ls).length*N) G ∧
      ∀ l ∈ ls, ∀ j ∈ l, Live (c^(batches ls).length*N) j := by
  induction g generalizing N with
  | done => simpa [batches]
  | @step l bs V F G J p x ok tail ih =>
    obtain ⟨next,signs⟩ := plan p hc (cap _ List.mem_cons_self) start
    have w := ih (fun a ha => cap _ (List.mem_cons_of_mem _ ha)) next
    rw [show (batches (l::bs)).length = (batches bs).length + l.length by
      simp [batches,Nat.add_comm],pow_add,Nat.mul_assoc]
    refine ⟨w.1,?_⟩
    intro u hu j hj
    rcases List.mem_cons.mp hu with rfl|tail
    · exact (signs j hj).mono (Nat.le_mul_of_pos_left _ (Nat.pow_pos hc))
    exact w.2 _ tail _ hj

theorem route {ts : List Loan} (g : Route s n ts F G) (hc : 0<c)
    (cap : ∀ t ∈ ts, ∀ l ∈ t.blocks, ∀ j ∈ l, j.p+1 ≤ c) (start : Fits N F) :
    ∀ t ∈ ts, ∀ l ∈ t.blocks, ∀ j ∈ l, Live (c^(SingleRun.moves (Loan.trace ts))*N) j := by
  induction g generalizing N with
  | done => simp
  | @step a b bs F G L ts W π E g tail ih =>
    let head := Loan.mk a bs L
    obtain ⟨x,y⟩ := (join π F E).mp start
    obtain ⟨next,signs⟩ := group g hc (cap head List.mem_cons_self) x
    have z := (join π G E).mpr
      ⟨next,y.mono (Nat.le_mul_of_pos_left _ (Nat.pow_pos hc))⟩
    have w := ih (fun t ht => cap _ (List.mem_cons_of_mem _ ht)) z
    rw [show SingleRun.moves (Loan.trace (head::ts)) =
      SingleRun.moves (Loan.trace ts)+(batches bs).length by
      simp [head,SingleRun.moves,Loan.trace,Nat.add_comm],pow_add,Nat.mul_assoc]
    intro t ht l hl j hj
    rcases List.mem_cons.mp ht with rfl|ht
    · exact (signs l hl j hj).mono (Nat.le_mul_of_pos_left _ (Nat.pow_pos hc))
    exact w t ht _ hl _ hj

variable {A C d : ℕ} {z : Size}

theorem cap (u : Itinerary z C A n d) (hn : 513≤n) (hd : Φ n ≤ d) :
    (2*r n)^(SingleRun.moves (Loan.trace u.ts))*2^(n+1) ≤ fuel C n d := by
  have r₁ := (Population.mesh_size (n:=n) (by omega)).2.1
  have le : 2*r n ≤ 2^(ell n+1) := by
    rw [pow_succ,Nat.mul_comm 2]
    exact Nat.mul_le_mul_right _ (le_trans (by omega) (Population.ell_lower n))
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left le _)).trans ?_
  rw [← pow_mul,← pow_add]
  refine le_trans ?_ (room u hn hd).exp_le
  apply Nat.pow_le_pow_right (by decide)
  have steps := u.moves
  have small := Itinerary.size_le hn hd
  have m := Nat.le_mul_of_pos_right (SingleRun.moves (Loan.trace u.ts)) (Population.ell_pos n)
  rw [Nat.mul_comm (ell n+1),Nat.mul_add]
  omega

theorem actual (u : Itinerary z C A n d) (hn : 513≤n) (hd : Φ n ≤ d)
    (t : Loan) (ht : t ∈ u.ts) (l) (hl : l ∈ t.blocks) (j) (hj : j ∈ l) :
    Live (fuel C n d) j ∧ j.p+1 ≤ 2*fuel C n d := by
  have h := Population.mesh_size (n:=n) (by omega)
  have x := route u.route (Nat.mul_pos (by decide : 0<2) h.1)
    (fun t ht l hl j hj => (u.jobs t ht l hl j hj).1) u.cap
  have v : r n ≤ n := by have := h.2.1;omega
  exact ⟨(x t ht l hl j hj).mono (cap u hn hd),
    (u.jobs t ht l hl j hj).1.trans (Nat.mul_le_mul_left 2 (v.trans (room u hn hd).n_le))⟩

end ThinMatmul.Aspect.Mesh.RouteSize
