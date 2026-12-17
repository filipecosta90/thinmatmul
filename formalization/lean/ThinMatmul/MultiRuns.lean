import ThinMatmul.LayerTrace
import ThinMatmul.MultiRules

/-! A precise cost bound for implementing the pullback of a restriction.
The word vectors may have infinitely many ambient coordinates. All sums
and all requested output values use the specified finite schedules. -/
namespace ThinMatmul.MultiState
open Lean.Grind ThinMatmul.MultiTensor ThinMatmul.ScanCircuit
open ThinMatmul.PackedDigit ThinMatmul.Panel
universe u
variable {K : Type u} [Field K] {I J T Z : Type} {W P A c c' : Nat}
  {u : List I} {v : List J} {w : List T} {f : I → J → K} {g : J → T → K}

def Runs (W P A c : Nat) (u : List I) (v : List J) (f : I → J → K) : Prop :=
  ∃ a : Layer.Trace K I J, a.Small W P A ∧ a.count ≤ c ∧
    ∀ x j, j ∈ v → a.eval x j = sumOn u (fun i => f i j * x i)

def Injects (u : List I) (e : I → J) :=
  ∀ i ∈ u, ∀ j ∈ u, e i = e j → i = j

namespace Runs

theorem weaken {D b : Nat} (h : Runs W P A c u v f) (hA : A ≤ D) (hc : c ≤ b) :
    Runs W P D b u v f := by
  obtain ⟨a,small,count,eq⟩ := h
  exact ⟨a,a.weaken small (Nat.le_refl _) (Nat.le_refl _) hA,Nat.le_trans count hc,eq⟩

theorem comp (p : Runs W P A c u v f) (q : Runs W P A c' v w g) :
    Runs W P A (c+c') u w (fun i k => sumOn v (fun j => f i j * g j k)) := by
  obtain ⟨a,sa,ca,ea⟩ := p
  obtain ⟨b,sb,cb,eb⟩ := q
  refine ⟨a.comp b,(a.small_comp b).mpr ⟨sa,sb⟩,by rw [a.count_comp]; omega,?_⟩
  intro x k hk
  rw [a.eval_comp,eb _ _ hk]
  simp only [sum_mul]
  rw [PacketRecovery.packet_swap (fun i j => f i j * g j k * x i)]
  apply congr_sum
  intro j hj
  rw [ea x j hj,mul_sum]
  exact congr_sum _ (fun i _ => by grind)

theorem wire [DecidableEq J] (nd : u.Nodup) (e : I → J) (h : Injects u e) :
    Runs W P A c u v (fun i j => (delta (e i) j : K)) := by
  classical
  let back (j : J) := if h : ∃ i ∈ u, e i = j then some (Classical.choose h) else none
  refine ⟨.wire .start back,True.intro,Nat.zero_le _,?_⟩
  intro x j _
  change ((back j).map x).getD 0 = _
  by_cases hj : ∃ i ∈ u, e i = j
  · obtain ⟨hi,hit⟩ := Classical.choose_spec hj
    simp only [back,dite_eq_left hj,Option.map_some,Option.getD_some]
    letI : DecidableEq I := Classical.typeDecidableEq _
    refine Eq.trans (pick u nd _ hi x).symm ?_
    apply congr_sum
    intro i hu
    have iff : e i = j ↔ Classical.choose hj = i :=
      ⟨fun eq => h _ hi _ hu (hit.trans eq.symm),fun eq => eq ▸ hit⟩
    simp only [delta,iff]
  · have z : ∀ i ∈ u, e i ≠ j := fun i h e => hj ⟨i,h,e⟩
    simp only [back,dite_eq_right hj,Option.map_none,Option.getD_none]
    have t : sumOn u (fun _ => (0:K)) = 0 := by
      clear h nd z hj
      induction u <;> simp_all only [sumOn_cons,sumOn_nil,Semiring.add_zero]
    refine Eq.trans t.symm ?_
    exact congr_sum _ (fun i hi => by simp [delta,z i hi,Semiring.zero_mul])

theorem parallel [DecidableEq Z] (l : List Z) (nd : l.Nodup) (pos : 0 < l.length)
    (p : Runs W P A c u v f) :
    Runs W P (A*l.length) c (cross u l) (cross v l)
      (fun i j => f i.1 j.1 * delta i.2 j.2) := by
  obtain ⟨a,sa,ca,ea⟩ := p
  let h : Fin l.length := ⟨0,pos⟩
  let b := a.passive (Schedule.fin l.length) h
  let read (i : I × Fin l.length) := some (i.1,l.get i.2)
  let key := fun z => if m : z ∈ l then (⟨l.idxOf z,List.idxOf_lt_length_of_mem m⟩ : Fin l.length) else h
  have hit (z : Z) (hz : z ∈ l) : l.get (key z) = z := by
    simp only [key,dite_eq_left hz,List.get_eq_getElem]
    exact List.getElem_idxOf _
  let d := ((Layer.Trace.start.wire read).comp b).wire (fun j : J × Z => some (j.1,key j.2))
  refine ⟨d,?_,?_,?_⟩
  · change ((Layer.Trace.start.wire read).comp b).Small W P _
    apply (Layer.Trace.small_comp _ _).mpr
    exact ⟨True.intro,by simpa [b,Schedule.size_fin] using a.small_passive (Schedule.fin _) h sa⟩
  · unfold d
    rw [Layer.Trace.count,Layer.Trace.count_comp,Layer.Trace.count,Layer.Trace.count]
    unfold b; rw [Layer.Trace.count_passive]; omega
  · intro x j hj
    obtain ⟨hj,hz⟩ := member hj
    change ((Layer.Trace.start.wire read).comp b).eval x (j.1,key j.2) = _
    rw [Layer.Trace.eval_comp]
    unfold b
    rw [Layer.Trace.eval_passive,ea _ _ hj,pair_sum]
    apply congr_sum
    intro i _
    change f i j.1 * x (i,l.get (key j.2)) = _
    rw [hit _ hz]
    refine Eq.trans (pick _ nd _ hz (fun z => f i j.1 * x (i,z))).symm ?_
    apply congr_sum
    intro z _
    change _ = f i j.1 * delta z j.2 * x (i,z)
    by_cases he : j.2 = z
    · simp [delta,he,Semiring.one_mul,Semiring.mul_one]
    · simp [delta,he,Ne.symm he,Semiring.zero_mul,Semiring.mul_zero]

end Runs
end ThinMatmul.MultiState
