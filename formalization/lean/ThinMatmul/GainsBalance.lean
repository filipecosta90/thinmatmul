import ThinMatmul.GainsBalanceStep

/-!
Lemma E.1 with finite constants. Lists are stored with the most
recent step at the head. A schedule pairs each step with a single
chosen coordinate. The computed state contains the two raw totals,
so estimates are stated directly for those sums.
-/
namespace ThinMatmul.Gains
open Lean.Grind OrderedRing
universe v
variable {I : Type} [DecidableEq I]
variable {K : Type v} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
variable {axes : List I} {z : I → K} {t H : K} {l : List K} {X : State I K}

inductive Mesh : List K → Prop
  | nil : Mesh []
  | cons {l : List K} {t : K} (prev : Mesh l) (ht : 0 < t) (ht' : 2*t ≤ 1) (fine : Fine t)
      (earlier : ∀ s ∈ l, s ≤ 2*t) : Mesh (t::l)

def duration (L : Log K) (l : List K) := (l.map (step L)).sum
def cubes (l : List K) := (l.map fun t => t^3).sum

def evaluate (L : Log K) (z : I → K) : List (K × I) → State I K
  | [] => initial z
  | (t,i)::l => next L z (evaluate L z l) t i

structure Controlled (z : I → K) (X : State I K) (H : K) : Prop where
  upper : ∀ j, X.d j ≤ 2*H
  abs : ∀ j, Within (4*H) (X.d j)
  drift : ∀ j, Within (4*H) (Gains.drift (z j) (X.d j) (X.v j))

structure Invariant (L : Log K) (axes : List I) (z : I → K) (l : List K) (X : State I K) : Prop where
  zero : mass axes X.d = 0
  unit : ∀ j, Within 1 (X.v j)
  control : ∀ H, 0 ≤ H → (∀ s ∈ l, s ≤ H) → Controlled z X H
  linear : ∀ j, Within (4*cubes l) (X.g j-z j*duration L l-X.d j)
  mixed : ∀ j k, j ≠ k → Within (1032*cubes l) (residual z X (duration L l) j k)

omit [DecidableEq I] in
theorem initial_invariant (L : Log K) (law : Law axes z) : Invariant L axes z [] (initial z) := by
  constructor
  · change mass axes (fun _ => (0:K)) = 0
    clear law
    induction axes with
    | nil => rfl
    | cons j l ih =>
      change (0:K) + mass l (fun _ => 0) = 0
      rw [ih]
      grind
  · intro j
    exact within_one (law.unit j).1 (law.unit j).2
  · intro H h _
    constructor <;> intro j <;> simp only [initial, drift, Within] <;> grind
  · intro j
    simp only [initial, duration, cubes, List.map_nil, List.sum_nil, Within]
    grind
  · intro j k _
    simp only [residual, potential, initial, drift, duration, cubes, List.map_nil, List.sum_nil, Within]
    grind

theorem control_step (L : Log K) (law : Law axes z) (hd : mass axes X.d = 0)
    (h : Controlled z X H) (ht : 0 < t) (ht' : 2*t ≤ 1) (hc : t ≤ H)
    {i : I} (hi : X.d i ≤ 0) : Controlled z (next L z X t i) H := by
  have upper := discrepancy_upper law ht ht' hc h.upper hi
  have ab := discrepancy_abs law (mass_discrepancy law hd i t) (show 0 ≤ H by grind) upper
  refine ⟨upper,ab,?_⟩
  intro j
  simp only [next,discrepancy]
  rw [drift_update ht ht']
  exact (h.drift j).update ((h.abs j).mid (ab j)) (by grind) (by grind)

theorem average_error (L : Log K) (law : Law axes z) (inv : Invariant L axes z l X)
    (ht : 0 < t) (ht' : 2*t ≤ 1) (earlier : ∀ s ∈ l, s ≤ 2*t)
    {i : I} (hi : X.d i ≤ 0) (j : I) : Within (16*t) (average X t i j-z j) := by
  have h := inv.control (2*t) (by grind) earlier
  have h' := control_step L law inv.zero h ht ht' (by grind) hi
  have e := mid_bound _ _ _ _ _ (h.abs j) (h'.abs j) (h.drift j) (h'.drift j)
  rw [show 8*(2*t) = 16*t by grind] at e
  exact e

theorem advance_invariant (L : Log K) (law : Law axes z) (inv : Invariant L axes z l X)
    (ht : 0 < t) (ht' : 2*t ≤ 1) (hf : Fine t) (earlier : ∀ s ∈ l, s ≤ 2*t)
    {i : I} (hi : X.d i ≤ 0) : Invariant L axes z (t::l) (next L z X t i) := by
  have dur : duration L (t::l) = step L t + duration L l := rfl
  have cube : cubes (t::l) = t^3+cubes l := rfl
  constructor
  · exact mass_discrepancy law inv.zero i t
  · intro j
    have b := bit_bounds (K:=K) i j
    exact (inv.unit j).update (within_one b.1 b.2) (by grind) (by grind)
  · intro H hh hx
    have h := inv.control H hh (fun s hs => hx _ (by simp [hs]))
    exact control_step L law inv.zero h ht ht' (hx t (by simp)) hi
  · intro j
    rw [dur, cube, linear_step]
    have m := (inv.linear j).add (linear_cost L law ht ht' hf i j)
    rwa [show 4*cubes l+4*t^3 = 4*(t^3+cubes l) by grind] at m
  · intro j k ne
    rw [dur, cube, residual_step L z X _ ht ht' i ne]
    have h := average_error L law inv ht ht' earlier hi
    have m := (inv.mixed j k ne).add (cross_cost L law ht ht' hf j k (h j) (h k))
    rwa [show 1032*cubes l+1032*t^3 = 1032*(t^3+cubes l) by grind] at m

theorem greedy (L : Log K) (law : Law axes z) (h : Mesh l) :
    ∃ s : List (K × I), s.map Prod.fst = l ∧ Invariant L axes z l (evaluate L z s) := by
  induction h with
  | nil => exact ⟨[],rfl,initial_invariant L law⟩
  | @cons l t _ ht ht' hf earlier ih =>
    obtain ⟨s,hs,hx⟩ := ih
    obtain ⟨i,hi⟩ := exists_low law hx.zero
    exact ⟨(t,i)::s, by simp [hs], advance_invariant L law hx ht ht' hf earlier hi⟩

theorem mesh_half (h : Mesh l) : ∀ t ∈ l, t ≤ 1/2 := by
  induction h with
  | nil => simp
  | cons _ ht ht' hf earlier ih =>
    intro t h
    rcases List.mem_cons.mp h with rfl|h
    · grind
    · exact ih _ h

omit [DecidableEq I] in
theorem potential_bound (law : Law axes z) (hx : ∀ j, Within 1 (X.v j))
    (hc : Controlled z X (1/2)) (j k : I) : Within 10 (potential z X j k) := by
  have b (i : I) := within_one (law.unit i).1 (law.unit i).2
  have c := within_self (show (0:K) ≤ 2 by grind)
  have e := ((((c.mul (b j)).mul (hc.drift k)).add ((c.mul (b k)).mul (hc.drift j))).add
    ((hx j).mul (hx k))).sub ((b j).mul (b k))
  rw [show (2:K)*1*(4*(1/2))+2*1*(4*(1/2))+1*1+1*1 = 10 by grind] at e
  exact e

/-- Lemma E.1, with explicit finite errors. For the mesh in the paper
the duration is n ln 2 and the sum of cubes is bounded. -/
theorem balancing (L : Log K) (law : Law axes z) (h : Mesh l) :
    ∃ s : List (K × I), s.map Prod.fst = l ∧
      (∀ j, Within (2+4*cubes l) ((evaluate L z s).g j - z j*duration L l)) ∧
      (∀ j k, j ≠ k → Within (10+1032*cubes l)
        ((evaluate L z s).b j k - 2*z j*z k*duration L l)) := by
  obtain ⟨s,hs,hx⟩ := greedy L law h
  have hc := hx.control _ (by grind) (mesh_half h)
  refine ⟨s,hs,?_,?_⟩
  · intro j
    have e := (hx.linear j).add (hc.abs j)
    rwa [AddCommGroup.sub_add_cancel,
      show 4*cubes l+4*(1/2) = 2+4*cubes l by grind] at e
  · intro j k ne
    have e := (hx.mixed j k ne).add (potential_bound law hx.unit hc j k)
    unfold residual at e
    rwa [AddCommGroup.sub_add_cancel, Semiring.add_comm _ 10] at e

end ThinMatmul.Gains
