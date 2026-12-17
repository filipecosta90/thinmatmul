import Std

/-!
Peeling one layer of the integer packet decoder. A check is an ordered list
of input positions, so parallel edges count with multiplicity. The schedule
depends only on the graph and erasures. No inversion is needed.
-/

namespace ThinMatmul.PacketPeeling
open Lean.Grind

universe u
variable {I C : Type} [DecidableEq I] {K : Type u} [AddCommGroup K]

def missing (s : List I) (edges : List I) := edges.filter (fun i => decide (i ∈ s))
def known (s : List I) (edges : List I) := edges.filter (fun i => decide (i ∉ s))
def remove (s : List I) (i : I) := s.filter (fun j => decide (j ≠ i))

theorem split_length (s edges : List I) :
    (known s edges).length + (missing s edges).length = edges.length := by
  induction edges with
  | nil => rfl
  | cons j l ih =>
    unfold known missing at *
    by_cases h : j ∈ s <;> simp [h] at * <;> omega

theorem split_value (s edges : List I) (x : I → K) :
    ((known s edges).map x).sum + ((missing s edges).map x).sum = (edges.map x).sum := by
  induction edges with
  | nil => simp [known, missing, AddCommMonoid.add_zero]
  | cons j l ih =>
    unfold known missing at *
    by_cases h : j ∈ s <;> simp [h] at *
    · rw [← AddCommMonoid.add_assoc, AddCommMonoid.add_comm _ (x j),
        AddCommMonoid.add_assoc, ih]
    · rw [AddCommMonoid.add_assoc, ih]

theorem remove_subset (s : List I) (i : I) : remove s i ⊆ s :=
  fun _ h => (List.mem_filter.mp h).1

theorem remove_lt {s : List I} {i : I} (h : i ∈ s) : (remove s i).length < s.length :=
  List.length_filter_lt_length_iff_exists.mpr ⟨i,h,by simp⟩

theorem mem_missing {s edges : List I} {i : I} (h : missing s edges = [i]) : i ∈ s := by
  have hm : i ∈ missing s edges := by rw [h]; simp
  exact of_decide_eq_true (List.mem_filter.mp hm).2

theorem spent {s edges : List I} {i : I} (h : missing s edges = [i]) :
    missing (remove s i) edges = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro j hj hm
  have hj' : j ∈ remove s i := of_decide_eq_true hm
  have hjs := remove_subset s i hj'
  have hw : j ∈ missing s edges := List.mem_filter.mpr ⟨hj, decide_eq_true hjs⟩
  have hji : j = i := by simpa [h] using hw
  exact (_root_.of_decide_eq_true (List.mem_filter.mp hj').2) hji

/-- The potential only charges checks with at least one unknown edge. -/
def remaining (s edges : List I) :=
  if (missing s edges).isEmpty then 0 else edges.length

def potential (G : C → List I) (checks : List C) (s : List I) :=
  (checks.map (fun c => remaining s (G c))).sum

theorem remaining_le {s t : List I} (h : t ⊆ s) (edges : List I) :
    remaining t edges ≤ remaining s edges := by
  unfold remaining
  have impl : missing s edges = [] → missing t edges = [] := by
    intro he
    apply List.filter_eq_nil_iff.mpr
    intro j hj hj'
    have mem : j ∈ missing s edges :=
      List.mem_filter.mpr ⟨hj, decide_eq_true (h (of_decide_eq_true hj'))⟩
    simp [he] at mem
  split <;> split <;> simp_all

theorem potential_le (G : C → List I) (checks : List C) (s : List I) :
    potential G checks s ≤ (checks.map (fun c => (G c).length)).sum := by
  unfold potential
  induction checks with
  | nil => exact Nat.le_refl _
  | cons c l ih =>
    apply Nat.add_le_add _ ih
    unfold remaining
    dsimp only
    split <;> omega

theorem potential_mono (G : C → List I) (checks : List C) {s t : List I} (h : t ⊆ s) :
    potential G checks t ≤ potential G checks s := by
  unfold potential
  induction checks with
  | nil => exact Nat.le_refl _
  | cons c l ih => exact Nat.add_le_add (remaining_le h (G c)) ih

theorem charge_once (G : C → List I) (checks : List C)
    {c : C} {s : List I} {i : I} (hc : c ∈ checks) (h : missing s (G c) = [i]) :
    (G c).length + potential G checks (remove s i) ≤ potential G checks s := by
  induction checks with
  | nil => simp at hc
  | cons a l ih =>
    have s' := remove_subset s i
    rcases List.mem_cons.mp hc with hca | hcl
    · subst a
      have h' := potential_mono G l s'
      unfold potential at *
      simp only [List.map_cons, List.sum_cons]
      have h0 : remaining (remove s i) (G c) = 0 := by simp [remaining, spent h]
      have h1 : remaining s (G c) = (G c).length := by simp [remaining, h]
      omega
    · have h' := ih hcl
      have h'' := remaining_le s' (G a)
      unfold potential at *
      simp only [List.map_cons, List.sum_cons]
      omega

structure Repair (I C : Type) where
  dst : I
  check : C
  sources : List I

def work (p : List (Repair I C)) :=
  (p.map fun r => r.sources.length + 1).sum

def update (x : I → K) (i : I) (v : K) : I → K :=
  fun j => if j = i then v else x j

def run (z : C → K) (p : List (Repair I C)) (x : I → K) :=
  p.foldl (fun y r => update y r.dst (z r.check - (r.sources.map y).sum)) x

theorem recover_one {i : I} {s edges : List I} (h : missing s edges = [i])
    (x y : I → K) (given : ∀ j, j ∉ s → y j = x j) :
    (edges.map x).sum - ((known s edges).map y).sum = x i := by
  have hk : (known s edges).map y = (known s edges).map x :=
    List.map_congr_left fun j hj => given j (of_decide_eq_true (List.mem_filter.mp hj).2)
  rw [hk, ← split_value s edges x, h, List.map_singleton, List.sum_cons, List.sum_nil]
  rw [AddCommMonoid.add_zero, AddCommGroup.sub_eq_add_neg,
    AddCommMonoid.add_comm _ (x i), AddCommMonoid.add_assoc,
    AddCommGroup.add_neg_cancel, AddCommMonoid.add_zero]

variable (G : C → List I) (checks : List C) (lost : C → Bool)

/-- The certificate is independent of scalar values and the ring. -/
inductive Peels : List I → List (Repair I C) → List I → Prop
  | stop (s : List I) : Peels s [] s
  | repair {s t : List I} {p : List (Repair I C)} {i : I} {c : C}
    (hc : c ∈ checks) (alive : lost c = false) (h : missing s (G c) = [i])
    (next : Peels (remove s i) p t) :
    Peels s (⟨i,c,known s (G c)⟩::p) t

theorem work_le {p : List (Repair I C)} {s t : List I}
    (ok : Peels G checks lost s p t) : work p ≤ potential G checks s := by
  induction ok with
  | stop => simp [work]
  | @repair s t p i c hc alive h next ih =>
    have hc' := charge_once G checks hc h
    have hlen := split_length s (G c)
    rw [h] at hlen
    simp only [List.length_singleton] at hlen
    unfold work at *
    simp only [List.map_cons, List.sum_cons]
    omega

theorem run_correct {p : List (Repair I C)} {s t : List I}
    (ok : Peels G checks lost s p t)
    (x : I → K) (z : C → K)
    (hz : ∀ c ∈ checks, lost c = false → z c = ((G c).map x).sum)
    (y : I → K) (hy : ∀ j, j ∉ s → y j = x j) :
    ∀ j, j ∉ t → run z p y j = x j := by
  induction ok generalizing y with
  | stop => exact hy
  | @repair s t p i c hc alive h next ih =>
    unfold run
    rw [List.foldl_cons]
    apply ih
    intro j hj
    unfold update
    split
    · rename_i hji
      subst j
      rw [hz c hc alive]
      exact recover_one h x y hy
    · rename_i hji
      exact hy j (fun hjs => hj (List.mem_filter.mpr ⟨hjs, decide_eq_true hji⟩))

def singleton (s : List I) (c : C) :=
  decide ((missing s (G c)).length = 1)

theorem usable {s : List I}
    (more : checks.countP lost < checks.countP (singleton G s)) :
    ∃ c ∈ checks, lost c = false ∧ ∃ i, missing s (G c) = [i] := by
  apply Classical.byContradiction
  intro no
  apply Nat.not_le.mpr more
  apply List.countP_mono_left
  intro c hc h
  by_cases hl : lost c = true
  · exact hl
  · have hlen : (missing s (G c)).length = 1 := of_decide_eq_true h
    apply False.elim
    refine no ⟨c, hc, by simpa using hl, ?_⟩
    cases eq : missing s (G c) with
    | nil => simp [eq] at hlen
    | cons i l =>
      rw [eq, List.length_cons] at hlen
      exact ⟨i, by rw [List.eq_nil_of_length_eq_zero (by omega : l.length = 0)]⟩

/-- Repeatedly choose a surviving check with one missing edge until the
number of holes drops below k. All checks, including those already used,
are counted in the expansion hypothesis on the graph. -/
theorem peel {s : List I} {k : Nat} (hk : 0 < k)
    (few : checks.countP lost ≤ 4*k)
    (expansion : ∀ u : List I, u.Sublist s → 0 < u.length →
      4*u.length < checks.countP (singleton G u)) :
    ∃ t p, t.Sublist s ∧ t.length < k ∧ Peels G checks lost s p t := by
  suffices aux : ∀ n : Nat, ∀ u : List I, u.Sublist s → u.length ≤ n →
      ∃ t p, t.Sublist u ∧ t.length < k ∧ Peels G checks lost u p t from
    aux s.length s (.refl _) (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro u h hu
    exact ⟨u, [], .refl _, by omega, .stop u⟩
  | succ n ih =>
    intro u hu hfuel
    by_cases hs : u.length < k
    · exact ⟨u, [], .refl _, hs, .stop u⟩
    have big := expansion u hu (by omega)
    obtain ⟨c, hc, alive, i, hi⟩ := usable G checks lost
      (s := u) (by omega)
    have lt := remove_lt (mem_missing hi)
    have sub : (remove u i).Sublist u := List.filter_sublist
    obtain ⟨t, p, ht, htk, ok⟩ :=
      ih (remove u i) (sub.trans hu) (by omega)
    exact ⟨t, _, ht.trans sub, htk, .repair hc alive hi ok⟩

/-- A layer of arity v has at most 16v edges and the unique-edge
property of Appendix A on every nonempty set of size at most v/384. -/
structure Layer (v : Nat) : Prop where
  edges : (checks.map (fun c => (G c).length)).sum ≤ 16*v
  expansion : ∀ u : List I, u.Nodup → 0 < u.length → 384*u.length ≤ v →
    4*u.length < checks.countP (singleton G u)

/-- First use the surviving checks A_(2w)y. The remaining number of
erasures is strictly below (w/2)/384, the recursive threshold. -/
theorem peel_y {w : Nat} (layer : Layer G checks (2*w))
    {s : List I} (hn : s.Nodup)
    (small : 384*(s.length + checks.countP lost) < w) :
    ∃ t p, t.Sublist s ∧ 768*t.length < w ∧ work p ≤ 32*w ∧
      Peels G checks lost s p t := by
  let k := (w+767)/768
  have hk : 0 < k := by unfold k; omega
  have few : checks.countP lost ≤ 4*k := by unfold k; omega
  have exp : ∀ u : List I, u.Sublist s → 0 < u.length →
      4*u.length < checks.countP (singleton G u) := by
    intro u hu hpos
    have hlen := hu.length_le
    exact layer.expansion u (hu.nodup hn) hpos (by omega)
  obtain ⟨t, p, ht, htk, ok⟩ := peel G checks lost hk few exp
  have budget := Nat.le_trans (work_le G checks lost ok)
    (Nat.le_trans (potential_le G checks s) layer.edges)
  unfold k at htk
  exact ⟨t,p,ht,by omega,by omega,ok⟩

/-- Once the recursive call has recovered all check symbols A_w x,
repair every missing input of x. -/
theorem peel_x {w : Nat} (layer : Layer G checks w)
    {s : List I} (hn : s.Nodup) (small : 384*s.length < w) :
    ∃ p, work p ≤ 16*w ∧ Peels G checks (fun _ => false) s p [] := by
  have few : checks.countP (fun _ => false) ≤ 4*1 := by simp
  have exp : ∀ u : List I, u.Sublist s → 0 < u.length →
      4*u.length < checks.countP (singleton G u) := by
    intro u hu hpos
    have hlen := hu.length_le
    exact layer.expansion u (hu.nodup hn) hpos (by omega)
  obtain ⟨t, p, ht, htk, ok⟩ := peel G checks _ (by decide : 0 < 1) few exp
  have ht0 := List.eq_nil_of_length_eq_zero (by omega : t.length = 0)
  subst t
  exact ⟨p, Nat.le_trans (work_le G checks _ ok)
    (Nat.le_trans (potential_le G checks s) layer.edges), ok⟩

theorem total_bound {w first middle last : Nat} (h₁ : first ≤ 32*w)
    (h₂ : middle ≤ 96*(w/2)) (h₃ : last ≤ 16*w) :
    first + middle + last ≤ 96*w := by omega

end ThinMatmul.PacketPeeling
