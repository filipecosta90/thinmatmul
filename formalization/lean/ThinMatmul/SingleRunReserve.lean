import ThinMatmul.SingleRunDigits
import ThinMatmul.PackedBranchDyadic

/-!
# A single set of roots in each dyadic run

Within a move and on a fixed pair, each root occurs at most once. The
adaptive policy and ranks determine the active visits. Add a skipped
visit for every other root to form the pooled history.
-/
namespace ThinMatmul.SingleRun
open Population (ell r ell_lower level_ell)
open ThinMatmul.Dyadic (level)
open PackedHistory
open PackedBranch (Group Job Layouts Shapes pools)
open PackedPool (Choice Moves Plan Prescribed Rounded play play_stats)
variable {n d M s : Nat} {l : List Batch} {plan : Plan}

def visits : {l : List Batch} → Policy (Fin s) l → History l → List (Fin s)
  | [],_,_ => []
  | _::_,(a,p),(i,x) => a.roots ++ visits (p (a.exchange i)) x

theorem visit_count (p : Policy (Fin s) l) (x : History l) :
    (visits p x).length = (l.map Batch.s).sum := by
  induction l with
  | nil => simp [visits]
  | cons b l ih =>
    obtain ⟨a,p⟩ := p
    obtain ⟨i,x⟩ := x
    rw [visits,List.length_append,a.size,ih,List.map_cons,List.sum_cons]

theorem play_limit (p : Policy (Fin s) l) (x : History l)
    (nd : (visits p x).Nodup) : (play p x).length ≤ s := by
  rw [(play_stats p x).1,← visit_count p x]
  have e : (List.finRange s).length = s := List.length_finRange
  exact Nat.le_trans (nd.length_le_of_subset fun _ _ => List.mem_finRange _) (Nat.le_of_eq e)

structure Schedule (s n M : Nat) (plan : Plan) where
  policy : ∀ q i, Policy (Fin s) (plan q i)
  ranks : ∀ q i, History (plan q i)
  distinct : ∀ q, q.Valid → ∀ i, (visits (policy q i) (ranks q i)).Nodup
  rounded : ∀ q, q.Valid → ∀ i, Rounded q.u (n+2*M) (2*n) i (plan q i)

namespace Schedule

def moves (a : Schedule s n M plan) : Moves := fun q i =>
  let v := play (a.policy q i) (a.ranks q i)
  v ++ List.replicate (s - v.length) none

theorem length (a : Schedule s n M plan) (q : Dyadic.Pair) (hq : q.Valid) (i : Bool) :
    (a.moves q i).length = s := by
  have h := play_limit _ _ (a.distinct q hq i)
  simp only [moves,List.length_append,List.length_replicate]
  omega

theorem prescribed (a : Schedule s n M plan) : Prescribed s n M plan a.moves := by
  intro q hq i
  refine ⟨by rw [a.length q hq i]; omega,a.rounded q hq i,?_⟩
  exact ⟨Fin s,inferInstance,a.policy q i,a.ranks q i,
    s-(play (a.policy q i) (a.ranks q i)).length,.refl _⟩

end Schedule

theorem loan_eq (s n : Nat) (i : Fin 3) :
    PackedBranch.loan s (level n) (ell n) i = 2^(loan 29 n*s) := by
  unfold PackedBranch.loan loan r
  congr 1
  ac_rfl

theorem room_ell (hn : 257 ≤ n) : 8 ≤ ell n := by
  by_cases h : ell n ≤ 7
  · have e := Nat.le_trans (ell_lower n) (Nat.pow_le_pow_right (by decide) h)
    omega
  · omega

noncomputable def reserve {f : Fin 3 → Plan} {bs : List (List Job)} {F G : Shapes s}
    (hn : 257 ≤ n) (hd : n ≤ d) (run : s ∈ sizes n d) (hm : M^2 ≤ n)
    (a : ∀ i, Schedule s n M (f i)) {bands : List Nat}
    (g : bands ∈ BlockVariance.groups n (level n) (r n*ell n))
    (layout : Layouts s bs (pools (fun i => (a i).moves) (level n) (ell n) bands) F G) :
    Group s (n^50) bs (PackedBranch.loan s (level n) (ell n)) F G :=
  PackedBranch.reserved (by omega) hm (fun i => (a i).prescribed)
    (members (by omega) hd run).1 (level_ell n).1 (room_ell hn) (ell_lower n) g layout

end ThinMatmul.SingleRun
