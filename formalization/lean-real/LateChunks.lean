import BorderPairBudget
import LateBand

/-! A group ends at a whole dyadic interval. The list of jobs
is in construction order, so the last chunk is executed first. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5600
namespace ThinMatmul.Border.Global
open Real Filter Topology
noncomputable section
variable {m n r : ℕ} {x y z C : ℝ}
open Paired ThinMatmul.Dyadic
variable {j u g M : ℕ} {jobs : Tail.Jobs}

theorem moves_add (x y : Tail.Jobs) :
    Tail.moves (x++y) = Tail.moves y ++ Tail.moves x := by
  induction x with
  | nil => simp [Tail.moves]
  | cons p l ih =>
    obtain ⟨t,i⟩ := p
    simp [Tail.moves,ih]

theorem moves_size (x : Tail.Jobs) : (Tail.moves x).length = 2*x.length := by
  induction x with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨t,i⟩ := p
    simp [Tail.moves,ih,mul_add]

theorem separate_jobs {x y : List ℝ} (e : jobs.map Prod.fst = x++y) :
    ∃ a b : Tail.Jobs, jobs = a++b ∧ a.map Prod.fst=x ∧ b.map Prod.fst=y := by
  refine ⟨jobs.take x.length,jobs.drop x.length,(List.take_append_drop _ _).symm,?_,?_⟩
  · rw [List.map_take,e,List.take_left]
  · rw [List.map_drop,e,List.drop_left]

structure BlockList (n u j M g : ℕ) (a : Tail.Jobs) (l : Chunks) : Prop where
  groups : Groups (2*2^u) 1 (2^n) l
  code_eq : code l = Tail.moves a
  count : l.length ≤ g
  bounds : ∀ d ∈ l, d.2 = j ∧ (Tail.moves d.1).length ≤ 2*(M*2^u)

theorem split_intervals (eq : jobs.map Prod.fst = times ℝ (schedule u n)) (hn : n ≤ M)
    (budget : n ≤ g*j) :
    ∃ l, BlockList n u j M g jobs l := by
  induction g generalizing n jobs with
  | zero =>
    have e : n=0 := by simpa using budget
    subst n
    simp [times,schedule] at eq
    subst jobs
    exact ⟨[],.nil _,rfl,le_rfl,by simp⟩
  | succ g ih =>
    let b := n-j
    let d := n-b
    have f : b+d=n := by unfold d b;omega
    have p : b ≤ g*j := by unfold b;rw [Nat.succ_mul] at budget;omega
    have q : d ≤ j := by unfold d b;omega
    have x : jobs.map Prod.fst = times ℝ (schedule u b) ++ times ℝ (region u b d) := by
      rw [eq,← f,region_split,times,times,times,List.map_append]
    obtain ⟨a,y,split,e,z⟩ := separate_jobs x
    obtain ⟨l,w⟩ := ih e (by omega) p
    obtain ⟨len,hi⟩ := region_bound (u:=u) (show b+d ≤ M by omega)
    have amount : (y.map Prod.fst).sum ≤ (j:ℝ) := by
      rw [z];exact (region_sum ..).trans (Nat.cast_le.mpr q)
    refine ⟨(y,j)::l,?_,?_,by simp [w.count],?_⟩
    · have m := Groups.cons (region_path u b d) z hi amount w.groups
      rw [f] at m
      exact m
    · rw [split,moves_add,← w.code_eq]
      rfl
    · intro a' v
      rcases List.mem_cons.mp v with rfl | f
      · refine ⟨rfl,?_⟩
        have t := congrArg List.length z
        simp only [times,List.length_map] at t
        dsimp only
        rw [moves_size,t]
        exact Nat.mul_le_mul_left _ len
      · exact w.bounds _ f

end
end ThinMatmul.Border.Global
