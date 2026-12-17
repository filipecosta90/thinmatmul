import ChainRouteClock

/-! The adaptive flow needs a shared width before a rank is known.
Compute it from the completed ranks alone. This function does not take
a word of classes, a final history, a residue, or a held integer. -/
namespace ThinMatmul.ReaderPolicy.Shared
open PackedHistory ReaderSwap
variable {bs : List Batch}

def ranks : {bs : List Batch} → History bs → List Nat
  | [],_ => []
  | _::_,(r,w) => r.val::ranks w

abbrev Parameters := Nat → Bool × Nat

def params {N m : Nat} (D : ReaderResidue.Digits N m) : Parameters := fun t =>
  if h : t < m then (D.second ⟨t,h⟩,D.n ⟨t,h⟩) else (false,1)

@[simp] theorem params_at {N m : Nat} (D : ReaderResidue.Digits N m) (k : Fin m) :
    params D k.val = (D.second k,D.n k) := by rw [params,dite_eq_left k.isLt]

def step (x : Bool × Nat) (bit : Bool) (v : Nat) :=
  next x.1 bit x.2 (rounded x.1 x.2 v)

def update (leg : Fin 3) (i : Nat) (z : Bool) (d : Bool × Nat)
    (b : Batch) (roots marked : List Nat) (v : Nat) :=
  if (leg ≠ b.held ∧ i ∈ roots) ∧ z = axis b then step d (decide (i ∈ marked)) v else v

def follow (leg : Fin 3) (i : Nat) (z : Bool) (d : Parameters) :
    {bs : List Batch} → Policy Nat bs → List Nat → Nat → Nat → Nat
  | [],_,_,_,v => v
  | _::_,_,[],_,v => v
  | b::_,(A,P),n::ns,t,v =>
    if h : n < b.M then
      let x := A.exchange ⟨n,h⟩
      follow leg i z d (P x) ns (t+1) (update leg i z (d t) b A.roots x v)
    else v

@[simp] theorem follow_nil (leg : Fin 3) (i : Nat) (z : Bool) (d : Parameters)
    (P : Policy Nat bs) (t v : Nat) : follow leg i z d P [] t v = v := by cases bs <;> rfl

theorem follow_rank (leg : Fin 3) (i : Nat) (z : Bool) (d : Parameters)
    {b : Batch} (A : Active Nat b) (P : List Nat → Policy Nat bs) (n : Rank b)
    (ns : List Nat) (t v : Nat) :
    follow leg i z d (bs:=b::bs) (A,P) (n.val::ns) t v =
      follow leg i z d (P (A.exchange n)) ns (t+1)
        (update leg i z (d t) b A.roots (A.exchange n) v) := by
  rw [follow,dite_eq_left n.isLt]

theorem follow_succ (leg : Fin 3) (i : Nat) (z : Bool) (d : Parameters)
    (P : Policy Nat bs) (w : History bs) (xs : List (List Nat))
    (f : Frame Nat) (k : Nat) (hit : ideal P w xs k = some f) (t v : Nat) :
    follow leg i z d P ((ranks w).take (k+1)) t v =
      update leg i z (d (t+k)) f.batch f.roots ((execute P w)[k]?.getD [])
        (follow leg i z d P ((ranks w).take k) t v) := by
  induction bs generalizing xs k t v with
  | nil => contradiction
  | cons b bs ih =>
    obtain ⟨A,P⟩ := P
    obtain ⟨n,w⟩ := w
    cases k with
    | zero =>
      cases hit
      rw [ranks,List.take_succ_cons,follow_rank,List.take_zero,follow_nil,List.take_zero,follow_nil]
      rfl
    | succ k =>
      rw [ideal] at hit
      rw [ranks,List.take_succ_cons,List.take_succ_cons,follow_rank,follow_rank,
        execute,List.getElem?_cons_succ,show t+(k+1) = t+1+k by omega]
      exact ih _ _ _ _ hit _ _

theorem found (P : Policy Nat bs) (w : History bs) (xs : List (List Nat))
    (k : Nat) (le : k < bs.length) : ∃ f, ideal P w xs k = some f := by
  induction bs generalizing k xs with
  | nil => contradiction
  | cons b bs ih =>
    obtain ⟨A,P⟩ := P
    obtain ⟨n,w⟩ := w
    cases k with
    | zero => exact ⟨_,rfl⟩
    | succ k => exact ih _ _ _ k (Nat.lt_of_succ_lt_succ le)

end ThinMatmul.ReaderPolicy.Shared

namespace ThinMatmul.ReaderPolicy.Setup
open Lean.Grind BlockVariance BlockVariance.Reader PackedHistory Shared
universe u
variable {K : Type u} [CommRing K] {N : Nat} {l : List (Reader K N)}
    {a : Reader K N} (s : Setup l)

theorem width_eq_follow (i : Cursor a l) (q : Word l) (w : History s.batches)
    (timed : s.layout = DyadicBlock.clock l) (valid : s.Valid q w)
    (guard : ∀ (k : Fin a.m) (f : Frame Nat), s.oriented.source i k q = some f →
      s.oriented.Room i k f (s.oriented.current i q k.val))
    (z : Bool) (v : Nat) (start : ((a.shape (i.label q)).orient z).v = v)
    (t : Nat) (le : t ≤ a.m) (few : t ≤ s.batches.length) :
    s.width i q w t z =
      follow s.leg i.index z (params a.D) s.policy ((ranks w).take t) 0 v := by
  induction t with
  | zero =>
    rw [List.take_zero,follow_nil]
    unfold width front
    rw [List.take_zero,remember_nil]
    cases z <;> exact start
  | succ t ih =>
    let k : Fin a.m := ⟨t,le⟩
    obtain ⟨f,hit⟩ := found s.policy w [] k.val few
    change s.width i q w (k.val+1) z = follow _ _ _ _ _ ((ranks w).take (k.val+1)) _ _
    rw [follow_succ _ _ _ _ _ _ _ _ _ hit, Nat.zero_add, params_at,
      ← ih (by omega) (by omega)]
    by_cases read : f.reads s.leg i.index
    · have source := (s.oriented.exact_source i k q w valid f).mpr
        ⟨by change ideal _ _ _ (s.layout.time i k) = _; rw [timed]; exact hit,read⟩
      rw [s.width_read i k q w timed valid f hit read (guard k f source)]
      unfold update
      by_cases b : z = axis f.batch
      · unfold Frame.reads at read; rw [ite_eq_left b,ite_eq_left (And.intro read b)]; rfl
      rw [ite_eq_right b,ite_eq_right (fun h => b h.2)]
    rw [s.width_skip i k q w timed valid f hit read]
    exact (ite_eq_right (fun h => read h.1)).symm

end ThinMatmul.ReaderPolicy.Setup
