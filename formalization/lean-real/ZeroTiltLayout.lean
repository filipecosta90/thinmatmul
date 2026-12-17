import ZeroTiltPool
import ThinMatmul.ClockReplay
import ThinMatmul.PackedFourierChain

/-!
# Reading pooled event counts off a chronological list of jobs

Only the batch and its incoming digit alphabet matter. Reordering
roots, reversing the order inside a block and inserting inactive
digits do not affect any active count.
-/
namespace ThinMatmul.ZeroTilt
open PackedHistory (Batch)
open PackedBranch (Job Shapes Layouts pools batches events prototype prototype_spec)
open PackedFourier (Ticket)
open SingleRun (Trace mesh)
open ThinMatmul.Dyadic (Pair level)
open Population (ell)
open PackedPool (Same word)
noncomputable section
variable {μ : ℕ}
variable {s n : ℕ}

def tag (x : Job) := (x.batch,x.p+1)

def expected (T : Trace s n μ) (q : Pair) :=
  ((T.plan q false).map fun b => (b,2*q.u-1)) ++ ((T.plan q true).map fun b => (b,2*q.u-2))

def Aligned (T : Trace s n μ) (bands : List ℕ) (t : Ticket) : Prop :=
  t.size=s ∧ batches t.blocks=T.group bands ∧
    ∃ F G, Nonempty (Layouts s t.blocks (pools (moves T) (level n) (ell n) bands) F G)

abbrev Aligneds (T : Trace s n μ) := List.Forall₂ (Aligned T) (mesh n).reverse

def SizedTickets (n : ℕ) (ts : List Ticket) : Prop :=
  ∀ t ∈ ts, ∀ l ∈ t.blocks, ∀ j ∈ l, ClockPlan.Sized (2*2^n) j ∧ j.p+3 ≤ n^2

theorem SizedTickets.append {ts us : List Ticket} (p : SizedTickets n ts) (q : SizedTickets n us) :
    SizedTickets n (ts ++ us) := fun t ht => (List.mem_append.mp ht).elim (p t) (q t)

def FromRoot (T : Trace s n μ) (y z : ℕ) : Prop :=
  ∃ (jobs : List Job) (B : List MultiState.Shape),
    ClockPlan.Play jobs (List.replicate s (MultiState.rootX y z)) B ∧
    (∀ b ∈ B, b.x = 1 ∧ b.y = 1 ∧ b.z = 1) ∧
    (∀ j ∈ jobs, ClockPlan.Sized (2*2^n) j) ∧
    jobs.map tag = (Dyadic.schedule (level n) n).reverse.flatMap (expected T)

private def bits (b : Batch) : PackedPool.Choice :=
  (List.ofFn (prototype b)).map fun i => some (decide (i ≠ 0))

private theorem bit_count (b : Batch) :
    (bits b).length = b.s ∧ (bits b).count none = 0 ∧
    (bits b).count (some false) = b.s-b.k := by
  have h (l : List (Fin 4)) :
      (l.map fun i => some (decide (i ≠ 0))).count (some false) = l.count 0 := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons,List.count_cons,List.count_cons,ih]
      by_cases r : a = 0 <;> simp [r]
  refine ⟨by simp [bits],List.count_eq_zero_of_not_mem (by simp [bits]),?_⟩
  exact (h _).trans (prototype_spec b).2.1

private theorem bits_perm {l : List Batch} {R : Type} [DecidableEq R]
    (P : PackedHistory.Policy R l) (x : PackedHistory.History l) :
    (l.flatMap bits).Perm (PackedPool.play P x) := by
  induction l with
  | nil => exact .nil
  | cons b l ih =>
    obtain ⟨A,P⟩ := P
    obtain ⟨i,x⟩ := x
    rw [List.flatMap_cons,PackedPool.play]
    apply List.Perm.append _ (ih (P (A.exchange i)) x)
    obtain ⟨len,no,ordinary⟩ := bit_count b
    have ml : (PackedPool.marks A i).length = b.s := by rw [PackedPool.marks,List.length_map,A.size]
    have mn : (PackedPool.marks A i).count none = 0 :=
      List.count_eq_zero_of_not_mem (by simp [PackedPool.marks])
    have mt := PackedPool.marks_count A i
    have := PackedPool.count_choice (bits b)
    have := PackedPool.count_choice (PackedPool.marks A i)
    have := b.fit
    apply List.perm_iff_count.mpr
    rintro (_|(_|_)) <;> omega

private theorem bits_same {l : List Batch} {w : PackedPool.Choice} (p : ℕ)
    (h : PackedPool.Realized l w) :
    Same (PackedPool.batch p (l.flatMap bits)) (PackedPool.batch p w) := by
  obtain ⟨R,d,P,x,t,h⟩ := h
  intro a b
  unfold PackedPool.batch
  rw [(h.map _).count_eq,List.map_append,List.count_append,((bits_perm P x).map _).count_eq]
  simp [List.count_replicate]

private def emitted (j : Fin 3) (x : Batch × ℕ) :=
  if x.1.held = j then PackedPool.batch x.2 (bits x.1) else []

private theorem job (x : Job) (j : Fin 3) : x.events j = emitted j (tag x) := by
  by_cases e : x.batch.held = j
  · simp only [Job.events,emitted,tag,e,ite_true]
    rw [bits,PackedPool.batch,List.map_map]
    rfl
  · simp [Job.events,emitted,tag,e,Ne.symm e]

private theorem emitted_map (j : Fin 3) (l : List Batch) (p : ℕ) :
    ((l.map fun b => (b,p)).flatMap (emitted j)) =
      PackedPool.batch p ((selected j l).flatMap bits) := by
  unfold selected
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons,List.flatMap_cons,ih,List.filter_cons]
    by_cases h : b.held = j
    · simp [emitted,h,PackedPool.batch]
    · simp [emitted,h]

private theorem pair_same (T : Trace s n μ) (j : Fin 3) (q : Pair) (hq : q.Valid) :
    Same ((expected T q).flatMap (emitted j)) (PackedPool.pairHistory (moves T j) q) := by
  rw [expected,List.flatMap_append,emitted_map,emitted_map]
  exact (bits_same _ ((prescribed T j q hq false).2.2)).append
    (bits_same _ ((prescribed T j q hq true).2.2))

theorem block_same (T : Trace s n μ) (bands : List ℕ) (jobs : List Job)
    (h : jobs.map tag = (pairs n bands).flatMap (expected T)) (j : Fin 3) :
    Same (events jobs j) (PackedPool.blockHistory (moves T j) (level n) bands) := by
  have eq : events jobs j = (jobs.map tag).flatMap (emitted j) := by
    simp only [events,List.flatMap_map,job]
  rw [eq,h,List.flatMap_assoc]
  have active := PackedPool.same_flatMap (pairs n bands)
    (fun q => (expected T q).flatMap (emitted j)) (PackedPool.pairHistory (moves T j))
    (fun q h => pair_same T j q (by
      obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
      exact (Trace.band_mem (List.mem_reverse.mp h)).1))
  have perm : (pairs n bands).Perm (bands.flatMap (Trace.bandPairs n)) :=
    (List.reverse_perm _).flatMap (fun _ _ => List.reverse_perm _)
  intro p b
  rw [active p b,(perm.flatMap_right _).count_eq,List.flatMap_assoc]
  rfl

def tags (T : Trace s n μ) (bands : List ℕ) := (pairs n bands).flatMap (expected T)

theorem tags_batches (T : Trace s n μ) (bands : List ℕ) {jobs : List Job}
    (h : jobs.map tag = tags T bands) : jobs.map Job.batch = T.group bands := by
  have eq := congrArg (List.map Prod.fst) h
  rw [group_eq]
  have e (q : Pair) : (expected T q).map Prod.fst = T.pair q := by
    rw [expected,List.map_append,List.map_map,List.map_map]
    change (T.plan q false).map id ++ (T.plan q true).map id = _
    rw [List.map_id,List.map_id]
    rfl
  rw [tags,List.map_flatMap,List.map_map] at eq
  simp only [e] at eq
  exact eq

theorem tags_merge (T : Trace s n μ) (l : List (List ℕ)) :
    l.reverse.flatMap (tags T) = tags T l.flatten := by
  induction l with
  | nil => simp [tags,pairs]
  | cons b l ih =>
    rw [List.reverse_cons,List.flatMap_append,List.flatMap_singleton,ih,List.flatten_cons]
    simp only [tags,pairs,List.reverse_append,List.flatMap_append]

theorem tags_full (T : Trace s n μ) (hn : 257 ≤ n) :
    (mesh n).reverse.flatMap (tags T) =
      (Dyadic.schedule (level n) n).reverse.flatMap (expected T) := by
  rw [tags_merge,mesh,BlockVariance.groups_flat
    (Nat.mul_pos (Population.mesh_size hn).1 (Population.ell_pos n)),
    List.range_eq_range',← SharpGains.itinerary_eq]
  rfl

end
end ThinMatmul.ZeroTilt
