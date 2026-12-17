import ThinMatmul.RecursivePacketAdder
import ThinMatmul.Transpose

/-!
# Supplying the threshold left inverse to the marked-row scans

Use the recursive repair schedules as linear programs. Their values on
coordinate inputs give explicit dense coefficients for the existing
`PacketRecovery.decode` interface. The schedules themselves use at most
96w group operations regardless of the dense representation.
-/

namespace ThinMatmul.RecursivePacket

open Lean.Grind ThinMatmul.PacketRecovery ThinMatmul.PacketPeeling
open ThinMatmul.Transpose

universe u
variable {I R C : Type} {K : Type u} [CommRing K] {w d D k : Nat}

section Pairing

variable (l : List R) (x : R → K)

def combine (v : R → I → K) : I → K := fun i => pairing l (fun r => v r i) x

theorem pairing_sub (a b : R → K) :
    pairing l (fun r => a r - b r) x = pairing l a x - pairing l b x := by
  induction l with
  | nil => simp only [pairing, List.map_nil, List.sum_nil]; grind
  | cons r l ih =>
    simp only [pairing, List.map_cons, List.sum_cons] at ih ⊢
    grind

theorem pairing_sum (v : R → I → K) (s : List I) :
    pairing l (fun r => (s.map (v r)).sum) x = (s.map (combine l x v)).sum := by
  induction l with
  | nil =>
    induction s with
    | nil => rfl
    | cons i s ih =>
      simp only [pairing, combine, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at *
      grind
  | cons r l ih =>
    simp only [pairing, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    clear ih
    induction s with
    | nil => simp; grind
    | cons i s ih =>
      simp only [List.map_cons, List.sum_cons]
      have eq : combine (r :: l) x v i = v r i * x r + combine l x v i := by
        simp [combine, pairing]
      grind

theorem run_pairing [DecidableEq I] (z : R → C → K)
    (p : List (Repair I C)) (v : R → I → K) :
    combine l x (fun r => run (z r) p (v r)) =
      run (combine l x z) p (combine l x v) := by
  induction p generalizing v with
  | nil => rfl
  | cons a p ih =>
    let f (r : R) := update (v r) a.dst (z r a.check - (a.sources.map (v r)).sum)
    have upd : combine l x f =
        update (combine l x v) a.dst
          (combine l x z a.check - (a.sources.map (combine l x v)).sum) := by
      funext i
      by_cases e : i = a.dst
      · subst i
        simp only [combine, f, update, ite_true]
        rw [pairing_sub, pairing_sum]
      · simp only [combine, f, update, e, ite_false]
    simp only [PacketPeeling.run, List.foldl_cons]
    rw [← upd]
    exact ih f

theorem Plan.pairing (p : Plan w) (v : R → Fin (4*w) → K) :
    combine l x (fun r => p.eval (v r)) = p.eval (combine l x v) := by
  induction p with
  | one => rfl
  | join py p px ih =>
    simp only [eval]
    rw [run_pairing, ih, run_pairing]
    rfl

end Pairing

theorem symbols_nodup (d D : Nat) : (symbols d D).entries.Nodup := by
  unfold symbols Schedule.pair Schedule.fin
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    exact List.Pairwise.map _ (fun _ _ h e => h (Prod.mk.inj e).2) (List.nodup_finRange _)
  · refine (List.nodup_finRange d).imp ?_
    intro i j ne a ha b hb eq
    obtain ⟨i', _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j', _, rfl⟩ := List.mem_map.mp hb
    exact ne (Prod.mk.inj eq).1

def masked (good : Nat → Bool) (y : Symbol d D → K) (s : Symbol d D) :=
  if good s.1.val then y s else 0

theorem decode_pairing (c : Decoder K w d D) (good : Nat → Bool)
    (y : Symbol d D → K) (i : Fin w) :
    decode c good y i = pairing (symbols d D).entries (c i) (masked good y) := by
  unfold decode pairing
  congr 1
  apply List.map_congr_left
  intro s _
  unfold masked
  split <;> simp [Semiring.mul_zero]

def Plan.coefficients (p : Plan w) (pick : Fin (4*w) → Symbol d D) :
    Decoder K w d D := fun i s => p.eval (fun j => basis (pick j) s) i

theorem Plan.decode_eval (p : Plan w) (pick : Fin (4*w) → Symbol d D)
    (good : Nat → Bool) (y : Symbol d D → K) :
    decode (p.coefficients pick) good y = p.eval (masked good y ∘ pick) := by
  funext i
  rw [decode_pairing]
  let f : Symbol d D → Fin (4*w) → K := fun s j => basis (pick j) s
  have h := p.pairing (symbols d D).entries (masked good y) f
  have e : combine (symbols d D).entries (masked good y) f = masked good y ∘ pick :=
    funext fun j => pairing_basis _ (symbols_nodup _ _) (pick j) _
  rw [e] at h
  exact congrFun h i

section Sample
open ThinMatmul.PacketExpansion

variable (sample : Nat → List (Fin (4*w))) (hs : ∀ p < d, (sample p).length = D)

/-- Packet positions are copies, with repeated positions allowed. -/
def position (s : Symbol d D) : Fin (4*w) :=
  (sample s.1.val)[s.2.val]'(by rw [hs _ s.1.isLt]; exact s.2.isLt)

def Code.sampled (c : Code w) (hs : ∀ p < d, (sample p).length = D) :
    Encoder w d D := Compile.rewire c.compile (position sample hs)

theorem Code.sampled_cost (c : Code w) :
    (c.sampled sample hs).cost ≤ 96*w :=
  Nat.le_trans (Compile.rewire_cost _ _) (Nat.le_trans c.compile_cost c.additions_le)

theorem Code.sampled_eval (c : Code w) (x : Fin w → K) :
    (c.sampled sample hs).eval x = c.encode x ∘ position sample hs := by
  rw [sampled, Compile.rewire_eval, compile_eval]

include hs in
theorem pick_positions (good : Nat → Bool) (hd : 0 < d) (hD : 0 < D) :
    ∃ pick : Fin (4*w) → Symbol d D,
      ∀ i, i ∉ holes sample d good →
        good (pick i).1.val = true ∧ position sample hs (pick i) = i := by
  suffices h : ∀ i, ∃ s : Symbol d D, i ∉ holes sample d good →
      good s.1.val = true ∧ position sample hs s = i from
    ⟨fun i => Classical.choose (h i), fun i => Classical.choose_spec (h i)⟩
  intro i
  by_cases hv : i ∈ holes sample d good
  · exact ⟨(⟨0,hd⟩,⟨0,hD⟩), fun h => False.elim (h hv)⟩
  have found : ∃ p ∈ available d good, i ∈ sample p := by
    apply Classical.byContradiction
    intro h
    exact hv ((erased_iff sample good i).mpr fun p hp hi => h ⟨p,hp,hi⟩)
  obtain ⟨p,hp,hi⟩ := found
  have bound := List.mem_range.mp (List.mem_filter.mp hp).1
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hi
  refine ⟨(⟨p,bound⟩,⟨j,by rwa [← hs p bound]⟩), fun _ => ?_⟩
  exact ⟨(List.mem_filter.mp hp).2, eq⟩

/-- A single choice of packet wiring and at most 96w group operations
recovers every input over every abelian group. Failed packets may be arbitrary. -/
theorem Code.recover_sampled (c : Code w)
    (hd : 0 < d) (hD : 0 < D) (hits : Hits sample d k)
    (good : Nat → Bool) (hk : k ≤ (List.range d).countP good) :
    ∃ (p : Plan w) (pick : Fin (4*w) → Symbol d D), p.cost ≤ 96*w ∧
      ∀ {A : Type u} [AddCommGroup A] (x : Fin w → A) (v : Symbol d D → A),
        (∀ s, good s.1.val = true → v s = c.encode x (position sample hs s)) →
        p.eval (v ∘ pick) = x := by
  let t := holes sample d good
  have h : 384*t.length < w := erasure_bound sample hits good hk
  have sub : t.Sublist (List.finRange (4*w)) := List.filter_sublist
  obtain ⟨p, cost, ok⟩ := Code.correct.{u} c (fun i => decide (i ∈ t))
    (by rw [count_sublist sub]; exact h)
  obtain ⟨pick, choose⟩ := pick_positions sample hs good hd hD
  refine ⟨p, pick, cost, ?_⟩
  intro A _ x v given
  apply ok
  intro i hi
  obtain ⟨live, whereAt⟩ := choose i (by simpa using hi)
  exact (given _ live).trans (congrArg (c.encode x) whereAt)

/-- Dense decoder rows exported to PacketRecovery.Threshold are the
coordinate coefficients of the sparse, value-independent repair program. -/
theorem Code.threshold (c : Code w)
    (hd : 0 < d) (hD : 0 < D) (hits : Hits sample d k) :
    ∃ C : (Nat → Bool) → Decoder K w d D, Threshold (c.sampled sample hs) C k := by
  suffices h : ∀ good : Nat → Bool, ∃ C : Decoder K w d D,
      k ≤ (List.range d).countP good → LeftInverse (c.sampled sample hs) C good from
    ⟨fun good => Classical.choose (h good), fun good => Classical.choose_spec (h good)⟩
  intro good
  by_cases enough : k ≤ (List.range d).countP good
  · obtain ⟨p,pick,_,ok⟩ := Code.recover_sampled.{u} sample hs c hd hD hits good enough
    refine ⟨p.coefficients pick, ?_⟩
    intro _ x j
    rw [Plan.decode_eval, Code.sampled_eval]
    apply congrFun _ j
    apply ok
    intro s live
    simp [masked, live]
  · exact ⟨fun _ _ => 0, fun h => False.elim (enough h)⟩

end Sample
end ThinMatmul.RecursivePacket
