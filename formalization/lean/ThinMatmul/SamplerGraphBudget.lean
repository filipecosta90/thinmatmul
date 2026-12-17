import ThinMatmul.SamplerEntropy

/-!
The union bound for the degree-16 graph in Lemma A.2.
At level s we forbid confinement of the 16s edges from any s
distinct sources to any 10s of the u possible targets.
-/
namespace ThinMatmul.Sampler

/-- A single integer inequality absorbs the constants in both
binomial bounds, leaving a factor of 1/2 for each source. -/
theorem graph_constant {u s : Nat} (h : 384*s ≤ 2*u) :
    2 * (30*(2*u)) * (30*u)^10 * (10*s)^16 ≤
      u^16 * ((11*s)*(11*(10*s))^10) := by
  have t : 192*s ≤ u := by omega
  have k : 2*2*30^11*10^16 ≤ 11^11*10^10*192^5 := by decide
  calc
    _ = (2*2*30^11*10^16) * (u^11*s^16) := by
      rw [Nat.mul_pow, Nat.mul_pow, Nat.pow_succ u 10, Nat.pow_succ 30 10]
      ac_rfl
    _ ≤ (11^11*10^10*192^5) * (u^11*s^16) := Nat.mul_le_mul_right _ k
    _ = (11^11*10^10) * (u^11*s^11) * (192*s)^5 := by
      rw [Nat.mul_pow 192, show s^16 = s^11*s^5 from Nat.pow_add _ 11 5]
      ac_rfl
    _ ≤ (11^11*10^10) * (u^11*s^11) * u^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left t _)
    _ = _ := by
      rw [Nat.mul_pow 11, Nat.mul_pow 10, show u^16 = u^11*u^5 from Nat.pow_add _ 11 5,
          Nat.pow_succ 11 10, Nat.pow_succ s 10]
      ac_rfl

theorem graph_rectangles {u s : Nat} (pos : 0 < s) (small : 384*s ≤ 2*u) :
    2^s * ((sets (List.finRange (2*u)) s).length *
           (sets (List.finRange u) (10*s)).length) * (10*s)^(16*s) ≤ u^(16*s) := by
  let a := (sets (List.finRange (2*u)) s).length
  let b := (sets (List.finRange u) (10*s)).length
  have ba : a * (11*s)^s ≤ (30*(2*u))^s := by
    simpa only [List.length_finRange] using sets_bound (List.finRange (2*u)) s
      (by rw [List.length_finRange]; omega) (by rw [List.length_finRange]; omega)
  have bb : b * ((11*(10*s))^10)^s ≤ ((30*u)^10)^s := by
    rw [← Nat.pow_mul, ← Nat.pow_mul]
    simpa only [List.length_finRange] using sets_bound (List.finRange u) (10*s)
      (by rw [List.length_finRange]; omega) (by rw [List.length_finRange]; omega)
  have h := Nat.pow_le_pow_left (graph_constant small) s
  rw [Nat.mul_pow, Nat.mul_pow _ _ s, Nat.mul_pow _ _ s,
      Nat.mul_pow (u^16) _ s, Nat.mul_pow (11*s) _ s] at h
  have p : 0 < (11*s)^s * ((11*(10*s))^10)^s :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (Nat.pow_pos (by omega)))
  apply Nat.le_of_mul_le_mul_right _ p
  rw [Nat.pow_mul (10*s), Nat.pow_mul u]
  change 2^s * (a*b) * _ * _ ≤ _
  calc
    _ = 2^s * (a * (11*s)^s) * (b * ((11*(10*s))^10)^s) * ((10*s)^16)^s := by ac_rfl
    _ ≤ 2^s * (30*(2*u))^s * ((30*u)^10)^s * ((10*s)^16)^s :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ ba) bb)
    _ ≤ _ := h

abbrev Box (u : Nat) := List (Fin (2*u)) × List (Fin u)

def confined (u : Nat) (e : Box u) :=
  restrictTo (List.finRange (2*u)) (fun r i => decide (i ∈ r)) e

def level (u s : Nat) : List (Box u) :=
  rectangles (List.finRange (2*u)) (List.finRange u) s (10*s)

def levels (u : Nat) : Nat → List (Box u)
  | 0 => []
  | s+1 => levels u s ++ level u (s+1)

theorem level_subset {s n u : Nat} (pos : 0 < s) (le : s ≤ n) :
    level u s ⊆ levels u n := by
  induction n with
  | zero => omega
  | succ n ih =>
    intro e he
    rw [levels, List.mem_append]
    rcases Nat.eq_or_lt_of_le le with eq|lt
    · exact .inr (eq ▸ he)
    · exact .inl (ih (by omega) he)

def graph_space (u : Nat) := instances (List.finRange (2*u)) (List.finRange u) 16

def graph_mass (u : Nat) (l : List (Box u)) :=
  (l.map (fun e => (graph_space u).countP (confined u e))).sum

theorem graph_level {u s : Nat} (pos : 0 < s) (small : 384*s ≤ 2*u) :
    2^s * graph_mass u (level u s) ≤ (graph_space u).length := by
  have cnt : ∀ r : List (Fin u), r.Sublist (List.finRange u) → r.length = 10*s →
      (List.finRange u).countP (fun i => decide (i ∈ r)) = 10*s := by
    intro r hr ht
    have h := List.nodup_finRange u
    exact (hits_count h (hr.nodup h) hr.subset).trans ht
  unfold graph_mass level graph_space confined
  rw [rect_sum _ 16 s (10*s) (10*s) (List.nodup_finRange _)
        (fun r i => decide (i ∈ r)) cnt, instances_length,
      List.length_finRange, List.length_finRange, ← Nat.mul_assoc, ← Nat.mul_assoc]
  have h := Nat.mul_le_mul_right (u^(16*(2*u-s))) (graph_rectangles pos small)
  rw [← Nat.pow_add, ← Nat.left_distrib, Nat.add_sub_of_le (by omega : s ≤ 2*u)] at h
  exact h

/-- The sum of the first n terms is at most 1 - 2^(-n), times the
size of the sample space. -/
theorem graph_levels {u n : Nat} (small : 384*n ≤ 2*u) :
    2^n * graph_mass u (levels u n) + (graph_space u).length ≤
      2^n * (graph_space u).length := by
  induction n with
  | zero => simp [levels, graph_mass]
  | succ n ih =>
    have a := ih (by omega)
    have b := graph_level (show 0 < n+1 from Nat.succ_pos n) small
    have c : graph_mass u (levels u (n+1)) =
        graph_mass u (levels u n) + graph_mass u (level u (n+1)) := by
      rw [levels, graph_mass, List.map_append, List.sum_append_nat]; rfl
    rw [c, Nat.mul_add, Nat.pow_succ' (m := 2), Nat.mul_assoc, Nat.mul_assoc 2 (2^n)]
    rw [Nat.pow_succ', Nat.mul_assoc] at b
    rw [Nat.mul_assoc 2 (2^n)]
    omega

theorem exists_outgoing (u : Nat) (pu : 0 < u) :
    ∃ g : Fin (2*u) → List (Fin u), (∀ i, (g i).length = 16) ∧
      ∀ s : List (Fin (2*u)), s.Nodup → 0 < s.length → 384*s.length ≤ 2*u →
      ∀ t : List (Fin u), t.Nodup → t.length = 10*s.length →
        ¬ ∀ i ∈ s, ∀ j ∈ g i, j ∈ t := by
  let n := (2*u)/384
  have full : 0 < (graph_space u).length := by
    rw [graph_space, instances_length, List.length_finRange]
    exact Nat.pow_pos pu
  have mass := graph_levels (by unfold n; omega : 384*n ≤ 2*u)
  have strict : graph_mass u (levels u n) < (graph_space u).length := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2^n)
    omega
  obtain ⟨g,hg,good⟩ := avoid (graph_space u) (levels u n) (confined u) strict
  refine ⟨g,fun i => spec hg i (List.mem_finRange _),?_⟩
  intro s ns pos small t nt ts all
  obtain ⟨a,ha,pa⟩ := canon (List.nodup_finRange (2*u)) ns (fun i _ => List.mem_finRange i)
  obtain ⟨b,hb,pb⟩ := canon (List.nodup_finRange u) nt (fun i _ => List.mem_finRange i)
  obtain ⟨sa,al⟩ := sets_spec.mp ha
  obtain ⟨sb,bl⟩ := sets_spec.mp hb
  have lev : (a,b) ∈ level u s.length :=
    mem_rectangles.mpr ⟨sa,al,sb,bl.trans ts⟩
  apply good (a,b) (level_subset pos (by unfold n; omega) lev)
  unfold confined restrictTo
  apply event_spec.mpr
  intro i hi hia
  apply List.all_eq_true.mpr
  intro j hj
  exact decide_eq_true (pb.mem_iff.mpr (all i (pa.mem_iff.mp (of_decide_eq_true hia)) j hj))

end ThinMatmul.Sampler
