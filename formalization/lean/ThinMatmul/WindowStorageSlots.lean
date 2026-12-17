import ThinMatmul.WindowStorage

/-!
# Typed names of stored slots

Every cached word has the required length. Convert it to a tuple
without a default slot or any assumption that the schedule is nonempty.
This preserves the list order and all multiplicities.
-/

namespace ThinMatmul.WindowPower
open Lean.Grind Std ThinMatmul.Layer ThinMatmul.WeightedScan ThinMatmul.GradedMoments
attribute [local instance] Semiring.natCast
universe u v
variable {S : Type} {A : Type v} {K : Type u} {P : Nat}

def packTuple : (t : Nat) → (w : List S) → w.length = t → Tuple S t
  | 0, _, _ => ()
  | t+1, a::l, h => (a, packTuple t l (Nat.succ.inj h))

theorem pack_entries (t : Nat) (w : List S) (h : w.length = t) :
    entries t (packTuple t w h) = w := by
  induction t generalizing w with
  | zero => exact (List.eq_nil_of_length_eq_zero h).symm
  | succ t ih =>
    cases w with
    | nil => contradiction
    | cons a w => exact congrArg (a :: ·) (ih w (Nat.succ.inj h))

theorem entries_inj (t : Nat) (x y : Tuple S t) (h : entries t x = entries t y) : x = y := by
  induction t with
  | zero => exact Subsingleton.elim (α:=Unit) x y
  | succ t ih =>
    rw [entries,entries,List.cons.injEq] at h
    exact Prod.ext h.1 (ih _ _ h.2)

variable [Field A] [LE A] [DecidableLE A] [LT A] [LawfulOrderLT A]
    [IsLinearOrder A] [OrderedRing A] (bs : List (Band S A))
    (all : Schedule S) (t : Nat) (γ : A) (n : Nat)

theorem cache_word (x : Nat × List S) (hx : x ∈ cacheList bs all t γ n) :
    x.2.length = t := by
  obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp hx
  have hit := ((b.saved_iff all t γ n x.1 x.2).mp hb).2.2
  exact ((WeightedRows.mem_words _ _ _).mp ((Cutoff.stored_iff _ _ _ _).mp hit).1).1

def cacheSlots : List (Nat × Tuple S t) :=
  (cacheList bs all t γ n).attach.map fun x =>
    (x.val.1,packTuple t x.val.2 (cache_word bs all t γ n x.val x.property))

theorem cacheSlots_length :
    (cacheSlots bs all t γ n).length = (cacheList bs all t γ n).length := by
  rw [cacheSlots,List.length_map,List.length_attach]

theorem cacheSlots_exact :
    (cacheSlots bs all t γ n).map (fun x => (x.1,entries t x.2)) = cacheList bs all t γ n := by
  simp only [cacheSlots,List.map_map,Function.comp_def,pack_entries]
  exact List.attach_map_subtype_val _

section Correct
variable [CommRing K] (l : List (Step K S P)) (bs : List (Band S A))
    (all : Schedule S) (t : Nat) (γ : A) (n : Nat)

theorem cacheSlots_iff (j : Nat) (s : Tuple S t) :
    (j,s) ∈ cacheSlots bs all t γ n ↔ (checked l bs t γ n).stored j s := by
  rw [← cache_iff l bs all,← cacheSlots_exact]
  constructor
  · intro h
    exact List.mem_map.mpr ⟨(j,s),h,rfl⟩
  · intro h
    obtain ⟨⟨k,r⟩,mem,eq⟩ := List.mem_map.mp h
    have z := Prod.mk.inj eq
    exact (show (k,r) = (j,s) from Prod.ext z.1 (entries_inj t r s z.2)) ▸ mem

theorem cacheSlots_term (j : Nat) (s : Tuple S t) (z : GradedExpansion.Term K (Tuple S t))
    (hz : z ∈ (checked l bs t γ n).expand j s) :
    z.depth = 0 ∨ (z.depth,z.slot) ∈ cacheSlots bs all t γ n := by
  rw [cacheSlots_iff l]
  exact (checked l bs t γ n).stops j s z hz

end Correct

theorem cacheSlots_bound (E : Exponential A) (localExp : LocalBounds E) (pos : 0 ≤ γ)
    (laws : ∀ b ∈ bs, Distributed (b.z n) γ all.entries) :
    ((cacheSlots bs all t γ n).length:A) ≤
      (visits bs:A)*2*(all.size:A)^t*E.e (-(2*(t:A)*γ)) := by
  rw [cacheSlots_length]
  exact cache_bound bs all t γ n E localExp pos laws

end ThinMatmul.WindowPower
