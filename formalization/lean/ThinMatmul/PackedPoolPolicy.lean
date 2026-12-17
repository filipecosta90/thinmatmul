import ThinMatmul.PackedPoolGroup
import ThinMatmul.PackedHistoryCount

/-!
# Pooled digits from the actual ranked exchange sets

Run an arbitrary history-dependent policy on all active batches of
one move on a fixed dot. Root positions may be permuted and unused
roots contribute skipped splits. We use only the batched counts to
bound exchanges and prove independence from the rank choices.
-/
namespace ThinMatmul.PackedPool
open PackedHistory (Batch Rank Policy Active)
open ThinMatmul.Dyadic (Pair)
variable {R : Type} [DecidableEq R] {b : Batch} {l : List Batch}

def marks (A : Active R b) (i : Rank b) : Choice :=
  A.roots.map (fun a => some (decide (a ∈ A.exchange i)))

theorem marks_count (A : Active R b) (i : Rank b) :
    (marks A i).count (some true) = b.k := by
  rw [marks,List.count_eq_countP,List.countP_map,List.countP_eq_length_filter]
  apply Eq.trans _ (A.legal i).2
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (List.Nodup.sublist (List.filter_sublist) A.distinct)
    (List.Nodup.sublist (A.legal i).1 A.distinct)).mpr
  intro a
  rw [List.mem_filter]
  simp
  exact fun h => (A.legal i).1.subset h

def play : {l : List Batch} → Policy R l → PackedHistory.History l → Choice
  | [], _, _ => []
  | _::_, (A,P), (i,x) => marks A i ++ play (P (A.exchange i)) x

theorem play_stats (P : Policy R l) (x : PackedHistory.History l) :
    (play P x).length = (l.map Batch.s).sum ∧
    (play P x).count (some true) = (l.map Batch.k).sum ∧
    (play P x).count none = 0 := by
  induction l with
  | nil => simp [play]
  | cons b l ih =>
    obtain ⟨A,P⟩ := P
    obtain ⟨i,x⟩ := x
    obtain ⟨len,num,skip⟩ := ih (P (A.exchange i)) x
    rw [play,List.length_append,List.count_append,List.count_append,marks_count,len,num,skip]
    simp [marks,A.size]
    apply List.count_eq_zero_of_not_mem
    simp

theorem play_perm {S : Type} [DecidableEq S]
    (P : Policy R l) (x : PackedHistory.History l)
    (Q : Policy S l) (y : PackedHistory.History l) :
    (play P x).Perm (play Q y) := by
  obtain ⟨a,b,c⟩ := play_stats P x
  obtain ⟨d,e,f⟩ := play_stats Q y
  have := count_choice (play P x)
  have := count_choice (play Q y)
  apply List.perm_iff_count.mpr
  rintro (_|(_|_)) <;> omega

/-- A policy for the active batches in a move. The placement and
number of skipped roots are immaterial to the return ratio. -/
def Realized (l : List Batch) (w : Choice) : Prop :=
  ∃ (R : Type) (d : DecidableEq R) (P : Policy R l) (x : PackedHistory.History l) (s : Nat),
    w.Perm (@play R d l P x ++ List.replicate s none)

theorem realized_same {w v : Choice} (hw : Realized l w) (hv : Realized l v) (p : Nat) :
    Same (batch p w) (batch p v) := by
  obtain ⟨R,d,P,x,s,g⟩ := hw
  obtain ⟨S,e,Q,y,t,h⟩ := hv
  have perm := play_perm P x Q y
  intro a b
  unfold batch
  rw [(g.map _).count_eq,(h.map _).count_eq,List.map_append,List.map_append,
    List.count_append,List.count_append,(perm.map _).count_eq]
  simp [List.count_replicate]

variable {b₀ u a c n M : Nat}

def Rounded (u a c : Nat) (second : Bool) (l : List Batch) : Prop :=
  ∀ b ∈ l, b.k = if second then b.s*a/(c*u) else b.s*(c-a)/(c*u-a)

theorem realized_rate {w : Choice} {second : Bool} (hu : 2 ≤ u) (ha : a ≤ c)
    (hc : 0 < c) (round : Rounded u a c second l) (hw : Realized l w) : Rate u w := by
  obtain ⟨R,d,P,x,s,g⟩ := hw
  obtain ⟨len,num,noneCount⟩ := play_stats P x
  rw [Rate,g.length_eq,g.count_eq,List.length_append,List.count_append,len,num]
  simp only [List.count_replicate,show ((none : Option Bool) == some true) = false from rfl,
    Bool.false_eq_true,ite_false,Nat.add_zero]
  apply Nat.le_trans _ (Nat.le_add_right _ _)
  clear g len num noneCount x P
  induction l with
  | nil => simp
  | cons b l ih =>
    have tail := ih fun y hy => round y (List.mem_cons_of_mem _ hy)
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.mul_add,
      round b List.mem_cons_self]
    apply Nat.add_le_add _ tail
    obtain ⟨f,s⟩ := rounded_rate hu ha hc b.s
    cases second
    · exact f
    · exact s

theorem freq_bound (hn : 4 ≤ n) (hm : M^2 ≤ n) : n+2*M ≤ 2*n := by
  by_cases h : M ≤ 1
  · omega
  · have := Nat.mul_le_mul_right M (show 2 ≤ M by omega)
    rw [Nat.pow_two] at hm
    omega

abbrev Plan := Pair → Bool → List Batch
abbrev Moves := Pair → Bool → Choice

def Prescribed (b₀ n M : Nat) (plan : Plan) (w : Moves) :=
  ∀ q, q.Valid → ∀ i,
    (w q i).length ≤ 2*b₀ ∧
    Rounded q.u (n+2*M) (2*n) i (plan q i) ∧ Realized (plan q i) (w q i)

theorem Prescribed.trace {plan : Plan} {w : Moves} (hn : 4 ≤ n) (hm : M^2 ≤ n)
    (h : Prescribed b₀ n M plan w) : Trace b₀ w := by
  intro q hq i
  obtain ⟨len,round,mem⟩ := h q hq i
  exact ⟨len,realized_rate hq.1 (freq_bound hn hm) (by omega) round mem⟩

end ThinMatmul.PackedPool
