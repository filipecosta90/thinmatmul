import ThinMatmul.ReaderPolicySplit
import ThinMatmul.ReaderPolicyRecover

/-!
# Exact selectors on the prescribed history

Every label tuple with the correct classes on active readers works.
The constructor below also gives a concrete such tuple for each history
when all possible reading moves have been assigned digits.
-/
namespace ThinMatmul.ReaderPolicy
open Lean.Grind PackedHistory BlockVariance BlockVariance.Reader
universe u
variable {K : Type u} [CommRing K] {N B : Nat}
    {l : List (Reader K N)} {a : Reader K N} {bs : List Batch}

namespace Layout
variable (d : Layout l)

def encode : {l : List (Reader K N)} → Layout l → Bits Nat → Word l
  | [],_,_ => ()
  | a::_,d,x =>
    ((fun k => ⟨x (d.time .here k) 0,⟨0,ReaderSwap.width_pos (a.D.pos k)⟩⟩),
      d.tail.encode (fun t j => x t (j+1)))

theorem encoding (x : Bits Nat) (i : Cursor a l) (k : Fin a.m) :
    (i.label (d.encode x) k).fst = x (d.time i k) i.index := by
  induction i generalizing x with
  | here => rfl
  | later b i ih => exact ih d.tail (fun t j => x t (j+1))

def Covers (leg : Fin 3) (P : Policy Nat bs) (w : History bs) :=
  ∀ t f, ideal P w [] t = some f → ∀ r, f.reads leg r →
    ∃ (a : Reader K N) (i : Cursor a l) (k : Fin a.m), i.index = r ∧ d.time i k = t

def encoded (P : Policy Nat bs) (w : History bs) : Word l :=
  d.encode fun t r => decide (r ∈ (execute P w)[t]?.getD [])

theorem encoded_branches (leg : Fin 3) (P : Policy Nat bs) (w : History bs)
    (cover : d.Covers leg P w) :
    Branches leg (d.bits (d.encoded P w)) P w 0 := by
  apply (branches_iff _ _ _ _ [] 0).mpr
  intro t f he r hr
  obtain ⟨a,i,k,rfl,rfl⟩ := cover t f he r hr
  rw [Nat.zero_add,d.bit,encoded,d.encoding,decide_eq_true_eq]

/-- A pair of a held integer tuple and a label tuple uniquely names
the ranked history, even if the policy adapts after each batch. -/
theorem unique (hb : 4 ≤ B) (p : PackedHistory.Columns) (leg : Fin 3)
    (P : Policy Nat bs) (w v : History bs)
    (cover : d.Covers leg P w) (cover' : d.Covers leg P v)
    (same : numbers B p w leg = numbers B p v leg) (eq : d.encoded P w = d.encoded P v) :
    w = v := by
  have h := d.encoded_branches leg P w cover
  rw [eq] at h
  exact packed_unique hb p leg _ _ _ _ h (d.encoded_branches leg P v cover') same

end Layout

namespace Setup
variable (s : Setup l)

def Valid (q : Word l) (w : History s.batches) :=
  Matches s.leg s.held (s.layout.bits q) s.policy w 0

theorem valid_packed (hb : 4 ≤ B) (p : PackedHistory.Columns) (q : Word l)
    (w : History s.batches) (hold : s.held = ReaderPolicy.decode B (numbers B p w s.leg))
    (branches : Branches s.leg (s.layout.bits q) s.policy w 0) : s.Valid q w := by
  unfold Valid
  rw [hold]
  exact matches_packed hb p _ _ _ _ _ branches

theorem valid_encoded (hb : 4 ≤ B) (p : PackedHistory.Columns) (w : History s.batches)
    (hold : s.held = ReaderPolicy.decode B (numbers B p w s.leg))
    (cover : s.layout.Covers s.leg s.policy w) :
    s.Valid (s.layout.encoded s.policy w) w :=
  s.valid_packed hb p _ _ hold (s.layout.encoded_branches _ _ _ cover)

theorem exact_frame (q : Word l) (w : History s.batches) (e : s.Valid q w) (t : Nat) :
    s.frame q t = ideal s.policy w [] t := inspect_exact _ _ _ _ _ _ _ _ e

theorem exact_source (i : Cursor a l) (k : Fin a.m) (q : Word l)
    (w : History s.batches) (e : s.Valid q w) (f : Frame Nat) :
    s.source i k q = some f ↔
      ideal s.policy w [] (s.layout.time i k) = some f ∧ f.reads s.leg i.index := by
  rw [s.source_iff,s.exact_frame q w e]
  rfl

theorem branches_valid (q : Word l) (w : History s.batches) (e : s.Valid q w) :
    Branches s.leg (s.layout.bits q) s.policy w 0 := by
  have h : ∀ {bs : List Batch} (P : Policy Nat bs) (v : History bs) (t : Nat),
      Matches s.leg s.held (s.layout.bits q) P v t →
      Branches s.leg (s.layout.bits q) P v t := by
    intro bs
    induction bs with
    | nil => intros; trivial
    | cons b bs ih =>
      rintro ⟨A,P⟩ ⟨r,v⟩ t ⟨_,read,next⟩
      exact ⟨read,ih _ _ _ next⟩
  exact h _ _ _ e

theorem exact_class (i : Cursor a l) (k : Fin a.m) (q : Word l)
    (w : History s.batches) (e : s.Valid q w) (f : Frame Nat)
    (h : s.source i k q = some f) :
    (i.label q k).fst = true ↔
      i.index ∈ (execute s.policy w)[s.layout.time i k]?.getD [] := by
  obtain ⟨frame,read⟩ := (s.exact_source i k q w e f).mp h
  have c := (branches_iff _ _ _ _ [] 0).mp (s.branches_valid q w e) _ _ frame _ read
  rw [Nat.zero_add,s.layout.bit] at c
  exact c

theorem exact_pick (i : Cursor a l) (k : Fin a.m) (q : Word l)
    (w : History s.batches) (e : s.Valid q w) (f : Frame Nat)
    (frame : ideal s.policy w [] (s.layout.time i k) = some f)
    (read : f.reads s.leg i.index)
    (room : s.Room i k f (s.current i q k.val)) :
    let c := s.safe i k f (s.current i q k.val) room
    let z := decide (i.index ∈ (execute s.policy w)[s.layout.time i k]?.getD [])
    s.pick i k q = some c ∧ s.current i q (k.val+1) = c.child z := by
  have h := (s.exact_source i k q w e f).mpr ⟨frame,read⟩
  have live := s.live i k q f h room
  refine ⟨live,?_⟩
  have eq : (i.label q k).fst =
      decide (i.index ∈ (execute s.policy w)[s.layout.time i k]?.getD []) := by
    rw [Bool.eq_iff_iff,decide_eq_true_eq]
    exact s.exact_class i k q w e f h
  rw [s.advance,live,eq]
  rfl

theorem exact_skip (i : Cursor a l) (k : Fin a.m) (q : Word l)
    (w : History s.batches) (e : s.Valid q w)
    (skip : ∀ f, ideal s.policy w [] (s.layout.time i k) = some f →
      ¬f.reads s.leg i.index) :
    s.pick i k q = none ∧ s.current i q (k.val+1) = s.current i q k.val := by
  have h : s.source i k q = none := by
    cases h : s.source i k q with
    | none => rfl
    | some f =>
      obtain ⟨frame,read⟩ := (s.exact_source i k q w e f).mp h
      exact (skip f frame read).elim
  have idle : s.pick i k q = none := by simp [pick,test,h]
  exact ⟨idle,by rw [s.advance,idle]; rfl⟩

end Setup
end ThinMatmul.ReaderPolicy
