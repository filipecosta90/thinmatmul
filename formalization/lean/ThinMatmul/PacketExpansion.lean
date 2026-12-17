import ThinMatmul.PacketPeeling
import ThinMatmul.ScanCost

/-!
# Finite graph and sampler implications in Lemma A.2

A graph is specified by its incoming edges at each check. Parallel edges
are counted with multiplicity. No random existence or derandomization
argument is assumed beyond the explicit deterministic hypotheses below.
-/

namespace ThinMatmul.PacketExpansion
open ThinMatmul.PacketPeeling ThinMatmul.ScanCost
variable {v : Nat} {C : Type}

section Graph

variable (G : C → List (Fin v)) (checks : List C)

/-- The 16 choices of each input need not have distinct endpoints. -/
def Regular : Prop :=
  ∀ i : Fin v, (checks.flatMap G).count i = 16

/-- Count neighbors only once per check, regardless of the number of
incident edges from the chosen set of inputs. -/
def neighbor (s : List (Fin v)) (c : C) := decide (0 < (missing s (G c)).length)

def Expands : Prop :=
  ∀ s : List (Fin v), s.Nodup → 0 < s.length → 384*s.length ≤ v →
    10*s.length < checks.countP (neighbor G s)

private theorem add_input (edges : List (Fin v)) {i : Fin v} {s : List (Fin v)}
    (hi : i ∉ s) :
    (missing (i::s) edges).length = edges.count i + (missing s edges).length := by
  induction edges with
  | nil => simp [missing]
  | cons j edges ih =>
    unfold missing at *
    rw [List.count_cons]
    by_cases h : j = i
    · subst j
      simp [hi] at * <;> omega
    · by_cases hj : j ∈ s <;> simp [h,hj] at * <;> omega

theorem incident_edges (reg : Regular G checks) (s : List (Fin v)) (hs : s.Nodup) :
    (checks.map (fun c => (missing s (G c)).length)).sum = 16 * s.length := by
  suffices h : (missing s (checks.flatMap G)).length = 16 * s.length by
    simpa only [missing, List.filter_flatMap, List.length_flatMap] using h
  induction s with
  | nil => simp [missing]
  | cons i s ih =>
    have hn := List.nodup_cons.mp hs
    rw [add_input _ hn.1, reg i, ih hn.2, List.length_cons]
    omega

theorem total_edges (reg : Regular G checks) :
    (checks.map (fun c => (G c).length)).sum = 16*v := by
  have h := incident_edges G checks reg (List.finRange v) (List.nodup_finRange _)
  have all : ∀ c, missing (List.finRange v) (G c) = G c := by
    intro c
    exact List.filter_eq_self.mpr (fun i _ => decide_eq_true (List.mem_finRange i))
  simpa only [all, List.length_finRange] using h

/-- Each neighbor has at least two incident edges, with a deficit of
exactly one allowed for each singleton. -/
theorem incidence_bound (s : List (Fin v)) :
    2 * checks.countP (neighbor G s) ≤
      (checks.map (fun c => (missing s (G c)).length)).sum +
        checks.countP (singleton G s) := by
  induction checks with
  | nil => simp
  | cons c l ih =>
    rw [List.countP_cons, List.countP_cons, List.map_cons, List.sum_cons]
    simp only [neighbor, PacketPeeling.singleton, decide_eq_true_eq] at *
    split <;> split <;> omega

theorem singleton_bound (reg : Regular G checks) (exp : Expands G checks)
    (s : List (Fin v)) (hs : s.Nodup) (pos : 0 < s.length) (small : 384*s.length ≤ v) :
    4*s.length < checks.countP (singleton G s) := by
  have h := incidence_bound G checks s
  rw [incident_edges G checks reg s hs] at h
  have hn := exp s hs pos small
  omega

/-- Ready for the two certified peeling stages, including their edge budget. -/
theorem layer (reg : Regular G checks) (exp : Expands G checks) :
    Layer G checks v :=
  ⟨Nat.le_of_eq (total_edges G checks reg), singleton_bound G checks reg exp⟩

end Graph

section Sampler

variable {d k w : Nat} (sample : Nat → List (Fin (4*w)))

/-- No pair of k packets and ceil(w/384) codeword positions is disjoint.
This condition is exactly the family of bad pairs excluded in Appendix A. -/
def Hits (d k : Nat) : Prop :=
  ∀ ps : List Nat, ps.Nodup → ps ⊆ List.range d → ps.length = k →
  ∀ ts : List (Fin (4*w)), ts.Nodup → ts.length = cutoff w 384 →
    ∃ p ∈ ps, ∃ i ∈ ts, i ∈ sample p

def available (d : Nat) (good : Nat → Bool) := (List.range d).filter good

def holes (d : Nat) (good : Nat → Bool) :=
  (List.finRange (4*w)).filter (fun i =>
    !(available d good).any (fun p => decide (i ∈ sample p)))

theorem holes_nodup (d : Nat) (good : Nat → Bool) :
    (holes sample d good).Nodup :=
  (List.filter_sublist).nodup (List.nodup_finRange _)

theorem erased_iff (good : Nat → Bool) (i : Fin (4*w)) :
    i ∈ holes sample d good ↔ ∀ p ∈ available d good, i ∉ sample p := by
  simp [holes]

/-- Every available set meeting the packet threshold leaves strictly fewer
than w/384 erasures, including when w is a multiple of 384. -/
theorem erasure_bound (hits : Hits sample d k) (good : Nat → Bool)
    (enough : k ≤ (List.range d).countP good) :
    384 * (holes sample d good).length < w := by
  rw [List.countP_eq_length_filter] at enough
  apply Nat.lt_of_not_ge
  intro large
  have many : cutoff w 384 ≤ (holes sample d good).length :=
    (cutoff_le_iff (by decide : 0 < 384)).mpr (by omega)
  let ps := (available d good).take k
  let ts := (holes sample d good).take (cutoff w 384)
  have sub : ps.Sublist (List.range d) :=
    (List.take_sublist k (available d good)).trans List.filter_sublist
  have sub' : ts.Sublist (holes sample d good) := List.take_sublist _ _
  obtain ⟨p,hp,i,hi,h⟩ := hits ps (sub.nodup List.nodup_range) sub.subset
    (List.length_take_of_le enough) ts (sub'.nodup (holes_nodup sample d good))
    (List.length_take_of_le many)
  exact (erased_iff sample good i).mp (sub'.subset hi) p (List.mem_of_mem_take hp) h

/-- Specialize to the masks of the packet reconstruction theorem. -/
theorem marked_erasures {R : Type} (mark : R → Bool) (row : List R)
    {a b : Nat} (hb : 0 < b) (len : row.length = d)
    (want : cutoff (a*d) b ≤ row.countP mark)
    (hits : Hits sample d (cutoff (a*d) (2*b))) :
    384 * (holes sample d
      (CyclicScans.succeeds (score a b d (marksOf row mark)) d)).length < w := by
  apply erasure_bound sample hits
  apply (cutoff_le_iff (by omega : 0 < 2*b)).mpr
  subst d
  exact word_coverage row mark hb want

end Sampler

end ThinMatmul.PacketExpansion
