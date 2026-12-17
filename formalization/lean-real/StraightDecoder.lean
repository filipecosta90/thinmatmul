import StraightPeel

namespace ThinMatmul.Sampler.Greedy
open Lean.Grind RecursivePacket PacketPeeling
universe u
variable {w : Nat}

def secondGraph (n : Nat) : { g : Fin (2*n) → List (Fin (4*n)) //
    PacketPeeling.Layer g (List.finRange (2*n)) (2*(2*n)) } := by
  rw [← show 2*(2*n) = 4*n by omega]
  exact ⟨graph _,graph_layer _⟩

def code : (m : Nat) → Code (2^m)
  | 0 => .one
  | m+1 => (show 2^(m+1)=2*2^m from Nat.pow_succ').symm ▸
    Code.join (code m) (graph (2^m)) (secondGraph _).1 (graph_layer _) (secondGraph _).2

def plan : {w : Nat} → Code w → (Fin (4*w) → Bool) → Plan w
  | _, .one, _ => .one
  | _, @Code.join n inner A B _ _, lost =>
    let y := repair B (List.finRange (2*n)) (lost ∘ last) ((2*n+767)/768)
      ((List.finRange (4*n)).filter (lost ∘ middle))
    let x := repair A (List.finRange n) (fun _ => false) 1
      ((List.finRange (2*n)).filter (lost ∘ first))
    .join y.2 (plan inner (fun i => decide (i ∈ y.1))) x.2

theorem plan_correct (c : Code w) (lost : Fin (4*w) → Bool)
    (few : 384 * (List.finRange (4*w)).countP lost < w) :
    let p := plan c lost
    p.cost ≤ 96*w ∧
    ∀ {K : Type u} [AddCommGroup K] (x : Fin w → K) (v : Fin (4*w) → K),
      (∀ i, lost i = false → v i = c.encode x i) → p.eval v = x := by
  induction c with
  | one =>
    refine ⟨by simp [plan,Plan.cost], ?_⟩
    intro K _ x v ok
    have clean := List.countP_eq_zero.mp (show (List.finRange (4*1)).countP lost = 0 by omega)
    funext i
    have e : i = 0 := Fin.ext (by omega)
    subst i
    exact ok 0 (by simpa using clean 0 (List.mem_finRange _))
  | @join n inner A B ha hb ih =>
    rw [lost_count] at few
    have sy : ((List.finRange (4*n)).filter (lost ∘ middle)).Sublist
        (List.finRange (4*n)) := List.filter_sublist
    have sx : ((List.finRange (2*n)).filter (lost ∘ first)).Sublist
        (List.finRange (2*n)) := List.filter_sublist
    obtain ⟨ht, nt, cy, okY⟩ :=
      repair_y B _ (lost ∘ last) hb (sy.nodup (List.nodup_finRange _))
        (by rw [← List.countP_eq_length_filter]; omega)
    obtain ⟨cx, okX⟩ :=
      repair_x A _ ha (sx.nodup (List.nodup_finRange _))
        (by rw [← List.countP_eq_length_filter]; omega)
    let t := (repair B (List.finRange (2*n)) (lost ∘ last) ((2*n+767)/768)
      ((List.finRange (4*n)).filter (lost ∘ middle))).1
    obtain ⟨cp, ok⟩ := ih (fun i => decide (i ∈ t))
      (by rw [count_sublist (ht.trans sy)]; omega)
    rw [plan]
    refine ⟨by unfold Plan.cost; unfold t at cp; omega, ?_⟩
    intro K _ x v given
    simp only [Code.encode] at given
    let y := inner.encode (checkSum A x)
    have knownY : ∀ i, i ∉ (List.finRange (4*n)).filter (lost ∘ middle) →
        (v ∘ middle) i = y i := by
      intro i hi
      have h : lost (middle i) = false := by simpa using hi
      simpa [y] using given (middle i) h
    have knownZ : ∀ i ∈ List.finRange (2*n), (lost ∘ last) i = false →
        (v ∘ last) i = ((B i).map y).sum := by
      intro i _ h
      simpa [checkSum,y] using given (last i) h
    have recY := run_correct B _ _ okY y (v ∘ last) knownZ _ knownY
    have recZ := ok (checkSum A x) _ (fun i hi => recY i (by simpa using hi))
    have knownX : ∀ i, i ∉ (List.finRange (2*n)).filter (lost ∘ first) →
        (v ∘ first) i = x i := by
      intro i hi
      have h : lost (first i) = false := by simpa using hi
      simpa using given (first i) h
    unfold t at recZ
    rw [Plan.eval]
    rw [recZ]
    funext i
    exact run_correct A _ _ okX x (checkSum A x) (fun _ _ _ => rfl) _ knownX i (by simp)


end ThinMatmul.Sampler.Greedy
