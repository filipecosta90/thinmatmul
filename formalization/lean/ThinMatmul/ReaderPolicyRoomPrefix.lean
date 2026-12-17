import ThinMatmul.ReaderPolicyRoomWindow

/-!
# Every reached split has a ranked continuation

Only the previous batches must have passed the tests. We choose
arbitrary ranks for the current and remaining batches. Replaying
the resulting history preserves every earlier active class and
the current frame. A size check proved on ranked histories
therefore also protects words that fail a test.
-/
namespace ThinMatmul.ReaderPolicy
open PackedHistory
variable {R : Type} {bs : List Batch}

def defaultHistory : (bs : List Batch) → History bs
  | [] => ()
  | b::bs => (⟨0,bin_pos b.fit⟩,defaultHistory bs)

/-- A failure at batch j cannot change the active list for that batch. -/
theorem extend_prefix (a : Fin 3) (h : Held) (x : Bits R)
    (P : Policy R bs) (u : List (List R)) (t j : Nat) (f : Frame R)
    (live : inspect a h x P u t j = some f) :
    ∃ w : History bs,
      (∀ m, m ≤ j → inspect a h x P u t m = ideal P w u m) ∧
      (∀ m, m < j → ∀ g, inspect a h x P u t m = some g →
        ∀ r, g.reads a r → (x (t+m) r = true ↔ r ∈ (execute P w)[m]?.getD [])) := by
  induction bs generalizing u t j with
  | nil => contradiction
  | cons b bs ih =>
    obtain ⟨A,P⟩ := P
    cases j with
    | zero =>
      refine ⟨defaultHistory _,?_,fun _ no => (Nat.not_lt_zero _ no).elim⟩
      intro m le
      rw [Nat.eq_zero_of_le_zero le]
      rfl
    | succ j =>
      rw [inspect] at live
      obtain ⟨v,c,live⟩ := Option.bind_eq_some_iff.mp live
      obtain ⟨r,rfl,_,read⟩ := choose_sound a h x bs A t v c
      obtain ⟨w,prior,bit⟩ := ih (P (A.exchange r)) (u ++ [A.exchange r]) (t+1) j live
      refine ⟨(r,w),?_,?_⟩
      · intro m le
        cases m with
        | zero => rfl
        | succ m =>
          rw [inspect,c,Option.bind_some]
          exact prior m (Nat.le_of_succ_le_succ le)
      · intro m lt g e z hz
        cases m with
        | zero =>
          obtain rfl := Option.some.inj e
          exact read hz.1 z hz.2
        | succ m =>
          rw [inspect,c,Option.bind_some] at e
          rw [show t+(m+1) = t+1+m by omega]
          exact bit m (Nat.lt_of_succ_lt_succ lt) g e z hz

namespace Setup
open Lean.Grind BlockVariance BlockVariance.Reader
universe u
variable {K : Type u} [CommRing K] {N : Nat}
    {l : List (Reader K N)} {a : Reader K N}

variable (s : Setup l) (i : Cursor a l)

def replay (w : History s.batches) : Setup l :=
  {s with held := ReaderPolicy.decode 4 (numbers 4 empty w s.leg)}

def word (w : History s.batches) := s.layout.encoded s.policy w

theorem replay_valid (w : History s.batches) (cover : s.layout.Covers s.leg s.policy w) :
    (s.replay w).Valid (s.word w) w :=
  (s.replay w).valid_encoded (B := 4) (by decide) empty w rfl cover

theorem replay_prior (q : Word l) (k : Fin a.m) (f : Frame Nat)
    (live : s.source i k q = some f)
    (cover : ∀ w, s.layout.Covers s.leg s.policy w) :
    ∃ w : History s.batches,
      (∀ j, j ≤ k → s.source i j q = (s.replay w).source i j (s.word w)) ∧
      (∀ j, j < k → ∀ g, s.source i j q = some g →
        (i.label q j).fst = (i.label (s.word w) j).fst) := by
  obtain ⟨w,frames,classes⟩ := extend_prefix s.leg s.held (s.layout.bits q)
    s.policy [] 0 (s.layout.time i k) f ((s.source_iff i k q f).mp live).1
  have valid := s.replay_valid w (cover w)
  refine ⟨w,?_,?_⟩
  · intro j le
    have time : s.layout.time i j ≤ s.layout.time i k := by
      rcases Nat.lt_or_eq_of_le le with lt|e
      · exact Nat.le_of_lt (s.layout.ordered i j k lt)
      · have eq : j = k := Fin.ext e
        rw [eq]; exact Nat.le_refl _
    rw [source,source,(s.replay w).exact_frame (s.word w) w valid]
    exact congrArg (Option.filter (fun g : Frame Nat => decide (g.reads s.leg i.index)))
      (frames (s.layout.time i j) time)
  · intro j lt g e
    obtain ⟨frame,reads⟩ := Option.filter_eq_some_iff.mp e
    have h := classes _ (s.layout.ordered i j k lt) g frame _ (of_decide_eq_true reads)
    rw [Nat.zero_add,s.layout.bit] at h
    rw [word,Layout.encoded,s.layout.encoding,Bool.eq_iff_iff,decide_eq_true_eq]
    exact h

theorem replay_current (q : Word l) (k : Fin a.m) (w : History s.batches)
    (sources : ∀ j, j ≤ k → s.source i j q = (s.replay w).source i j (s.word w))
    (active : ∀ j, j < k → ∀ g, s.source i j q = some g →
      (i.label q j).fst = (i.label (s.word w) j).fst)
    (t : Nat) (le : t ≤ k.val) :
    s.current i q t = (s.replay w).current i (s.word w) t := by
  induction t with
  | zero => exact s.entry i _ _
  | succ t ih =>
    let j : Fin a.m := ⟨t,by omega⟩
    have lt : j < k := by show t < k.val; omega
    have idx := sources j (Fin.le_of_lt lt)
    have prev := ih (by omega)
    change s.current i q (j.val+1) = (s.replay w).current i (s.word w) (j.val+1)
    rw [s.advance,(s.replay w).advance]
    unfold pick test
    change s.current i q j.val = _ at prev
    rw [← idx,← prev]
    cases e : s.source i j q with
    | none => rfl
    | some g => rw [active j lt g e]; rfl

/-- Every label tuple, including a tuple that will be rejected at the
current or a later batch, inherits the checks proved on ideal runs. -/
theorem room_of_replay (q : Word l) (cover : ∀ w, s.layout.Covers s.leg s.policy w)
    (good : ∀ (w : History s.batches) (j : Fin a.m) (g : Frame Nat),
      (s.replay w).source i j (s.word w) = some g →
      (s.replay w).Room i j g ((s.replay w).current i (s.word w) j.val))
    (k : Fin a.m) (f : Frame Nat) (live : s.source i k q = some f) :
    s.Room i k f (s.current i q k.val) := by
  obtain ⟨w,src,bits⟩ := s.replay_prior i q k f live cover
  rw [s.replay_current i q k w src bits _ (Nat.le_refl _)]
  exact good w k f ((src k (Fin.le_refl _)).symm.trans live)

end Setup
end ThinMatmul.ReaderPolicy
