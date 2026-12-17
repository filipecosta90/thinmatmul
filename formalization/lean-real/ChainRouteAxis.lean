import ChainRoutePlaced

/-! The two shared coordinates belong to different dots. Each chart
returns the updated coordinate first. Replay the completed exchange
sets of a frame to find which dot is currently first on this root. -/
namespace ThinMatmul.ReaderPolicy
open PackedHistory
variable {bs : List Batch}

namespace Shared

/-- The initial order is held leg 1 first, held leg 2 second. -/
def axis (b : Batch) : Bool := decide (b.held = 2)

def remember (leg : Fin 3) (i : Nat) : {bs : List Batch} → Policy Nat bs →
    List (List Nat) → Bool → Bool
  | [],_,_,v => v
  | _::_,_,[],v => v
  | b::_,(A,P),x::xs,v => remember leg i (P x) xs
      (if leg ≠ b.held ∧ i ∈ A.roots then axis b else v)

@[simp] theorem remember_nil (leg : Fin 3) (i : Nat) (P : Policy Nat bs) (v : Bool) :
    remember leg i P [] v = v := by cases bs <;> rfl

theorem prefix_eq (P : Policy Nat bs) (w : History bs) (u : List (List Nat))
    (t : Nat) (f : Frame Nat) (e : ideal P w u t = some f) :
    f.prefixSets = u ++ (execute P w).take t := by
  induction bs generalizing t u with
  | nil => contradiction
  | cons b bs ih =>
    obtain ⟨A,P⟩ := P
    obtain ⟨r,w⟩ := w
    cases t with
    | zero => cases e; simp
    | succ t =>
      rw [ideal] at e
      rw [ih _ _ _ _ e,execute,List.take_succ_cons,List.append_assoc]
      rfl

theorem remember_succ (leg : Fin 3) (i : Nat) (P : Policy Nat bs) (w : History bs)
    (u : List (List Nat)) (t : Nat) (f : Frame Nat) (e : ideal P w u t = some f) (v : Bool) :
    remember leg i P ((execute P w).take (t+1)) v =
      if f.reads leg i then axis f.batch else remember leg i P ((execute P w).take t) v := by
  induction bs generalizing t u v with
  | nil => contradiction
  | cons b bs ih =>
    obtain ⟨A,P⟩ := P
    obtain ⟨r,w⟩ := w
    cases t with
    | zero =>
      cases e
      simp only [execute,List.take_succ_cons,List.take_zero,remember,remember_nil]
      rfl
    | succ t =>
      rw [ideal] at e
      rw [execute,List.take_succ_cons,List.take_succ_cons,remember,remember]
      exact ih _ _ _ _ e _

def front (leg : Fin 3) (i : Nat) (P : Policy Nat bs) (w : History bs) (t : Nat) :=
  remember leg i P ((execute P w).take t) false

def change (leg : Fin 3) (P : Policy Nat bs) (f : Frame Nat) (i : Nat) :=
  remember leg i P f.prefixSets false != axis f.batch

theorem change_eq (leg : Fin 3) (i : Nat) (P : Policy Nat bs) (w : History bs)
    (t : Nat) (f : Frame Nat) (e : ideal P w [] t = some f) :
    change leg P f i = (front leg i P w t != axis f.batch) := by
  rw [change,prefix_eq P w [] t f e,List.nil_append]
  rfl

end Shared

namespace Setup
open Lean.Grind BlockVariance BlockVariance.Reader Shared
universe u
variable {K : Type u} [CommRing K] {N : Nat} {l : List (Reader K N)}
    {a : Reader K N} (s : Setup l)

def oriented : Setup l := {s with other := Shared.change s.leg s.policy}

/-- Address the dot held at `axis`, even when the last active split
on this root changed the order of the two coordinates. -/
def width (i : Cursor a l) (q : Word l) (w : History s.batches) (t : Nat) (axis : Bool) :=
  let p := s.oriented.current i q t
  (p.orient (front s.leg i.index s.policy w t != axis)).v

theorem width_limits (i : Cursor a l) (q : Word l) (w : History s.batches) (t : Nat)
    (axis : Bool) (hn : 4 ≤ N) (initial : N^92 ≤ least (a.shape (i.label q)))
    (le : t ≤ a.m) (few : t ≤ 4*N^2) :
    N^91 ≤ s.width i q w t axis ∧ s.width i q w t axis ≤ N^94 :=
  ⟨Nat.le_trans (s.oriented.least_bound i q hn initial t le few) (least_le _ _).1,
    (ReaderResidue.Shape.orient _ _).first⟩

end Setup
end ThinMatmul.ReaderPolicy
