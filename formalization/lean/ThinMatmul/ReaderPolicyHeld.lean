import ThinMatmul.ReaderPolicy

/-!
# Reading a rank from the held convolution coordinates

Each suffix length is public, so an integer division and a residue
select the required digit without knowing the earlier history. Subtract
one in each column and evaluate in radix B−2. Check the result against
the rank limit and reject malformed digits, even in unused slots.
-/
namespace ThinMatmul.ReaderPolicy
open PackedHistory
variable {R : Type} {B : Nat} {b : Batch} {l : List Batch}

def unroll (d : Nat) (y : Nat → Int) : Nat → Nat
  | 0 => 0
  | n+1 => (y 0 - 1).toNat + d * unroll d (fun j => y (j+1)) n

theorem unroll_exact {n d r : Nat} (hd : 0 < d) (hr : r < d^n) (y : Nat → Int)
    (e : ∀ i < n, y i = (↑(r / d^i % d) : Int) + 1) :
    unroll d y n = r := by
  induction n generalizing y r with
  | zero => simp [unroll]; simp at hr; exact hr.symm
  | succ n ih =>
    rw [unroll,e 0 (by omega),Int.add_sub_cancel,Int.toNat_natCast,
      Nat.pow_zero,Nat.div_one]
    rw [Nat.pow_succ] at hr
    have low : r / d < d^n := (Nat.div_lt_iff_lt_mul hd).mpr hr
    rw [ih low _ (fun i hi => by
      rw [e (i+1) (by omega),Nat.pow_succ',Nat.div_div_eq_div_mul])]
    exact Nat.mod_add_div _ _

def rank (B : Nat) (b : Batch) (y : Nat → Int) : Option (Rank b) :=
  let z := unroll (B-2) y (width B b)
  if bound : z < b.M then
    let r : Rank b := ⟨z,bound⟩
    if (List.range (width B b)).all (fun i => decide (y i = digit B r i)) then some r else none
  else none

theorem rank_iff (hb : 4 ≤ B) (r : Rank b) (y : Nat → Int) :
    rank B b y = some r ↔ ∀ i < width B b, y i = digit B r i := by
  constructor
  · intro h
    unfold rank at h
    dsimp only at h
    split at h
    · split at h
      · rename_i he
        rw [← Option.some.inj h]
        exact fun i hi => of_decide_eq_true
          (List.all_eq_true.mp he i (List.mem_range.mpr hi))
      · contradiction
    · contradiction
  · intro e
    have hx := unroll_exact (show 0 < B-2 by omega)
      (Nat.lt_of_lt_of_le r.isLt (width_spec hb b).2.1) y e
    have eq : (List.range (width B b)).all
        (fun i => decide (y i = digit B r i)) = true :=
      List.all_eq_true.mpr fun i hi => decide_eq_true (e i (List.mem_range.mp hi))
    unfold rank
    dsimp only
    rw [hx,dite_eq_left r.isLt]
    exact ite_eq_left eq

def column (B : Nat) (X : Nat → Int) (b : Batch) (l : List Batch) (i : Nat) : Int :=
  X i / (B : Int)^(lengths B l b.held i) % B

def decode (B : Nat) (X : Nat → Int) : Held :=
  fun b l => rank B b (column B X b l)

theorem invalid_rank (hb : 4 ≤ B) (X : Nat → Int) :
    decode B X b l = none ↔
      ∀ r : Rank b, ∃ i < width B b, column B X b l i ≠ digit B r i := by
  constructor
  · intro h r
    apply Classical.byContradiction
    intro h'
    have e : ∀ i < width B b, column B X b l i = digit B r i := by
      intro i hi
      apply Classical.byContradiction
      intro he
      exact h' ⟨i,hi,he⟩
    have eq : decode B X b l = some r := (rank_iff hb _ _).mpr e
    rw [eq] at h; contradiction
  · intro bad
    cases e : decode B X b l with
    | none => rfl
    | some r =>
      obtain ⟨i,hi,ne⟩ := bad r
      exact (ne ((rank_iff hb r _).mp e i hi)).elim

theorem column_exact (hb : 4 ≤ B) (p : PackedHistory.Columns) (r : Rank b) (w : History l)
    (i : Nat) (hi : i < width B b) :
    column B (numbers B p (l := b::l) (r,w) b.held) b l i = digit B r i := by
  have bounds := stream_bounds hb w b.held i
  have digitOk := allowed hb r i
  unfold PackedDigit.Allowed at digitOk
  have pos : (B : Int)^lengths B l b.held i ≠ 0 := by omega
  simp only [column,numbers,stream,chunk,hi,and_self,↓reduceIte,List.singleton_append,
    value_append,PackedDigit.value,List.length_cons,stream_length,Int.pow_succ']
  rw [← Int.mul_assoc,← Int.add_assoc,← Int.add_mul,
    Int.mul_add_ediv_right _ _ pos,Int.ediv_eq_zero_of_lt bounds.1 bounds.2,Int.add_zero,
    Int.mul_add_emod_self_right,Int.emod_eq_of_lt (by omega) (by omega)]

theorem decode_exact (hb : 4 ≤ B) (p : PackedHistory.Columns) (r : Rank b) (w : History l) :
    decode B (numbers B p (l := b::l) (r,w) b.held) b l = some r :=
  (rank_iff hb _ _).mpr (column_exact hb p r w)

def Branches (a : Fin 3) (x : Bits R) :
    {l : List Batch} → Policy R l → History l → Nat → Prop
  | [], _, _, _ => True
  | b::_, (A,P), (r,w), t =>
    (a ≠ b.held → ∀ z ∈ A.roots, x t z = true ↔ z ∈ A.exchange r) ∧
    Branches a x (P (A.exchange r)) w (t+1)

theorem matches_packed (hb : 4 ≤ B) (p : PackedHistory.Columns) (a : Fin 3) (x : Bits R)
    (P : Policy R l) (w : History l) (t : Nat) (e : Branches a x P w t) :
    Matches a (decode B (numbers B p w a)) x P w t := by
  induction l generalizing p t with
  | nil => trivial
  | cons b l ih =>
    obtain ⟨A,P⟩ := P
    obtain ⟨r,w⟩ := w
    refine ⟨fun h => ?_,e.1,?_⟩
    · subst a; exact decode_exact hb p r w
    · rw [numbers_push]
      exact ih _ _ _ _ e.2

theorem packed_frames (hb : 4 ≤ B) (p : PackedHistory.Columns) (a : Fin 3) (x : Bits R)
    (P : Policy R l) (w : History l) (e : Branches a x P w 0) (t : Nat) :
    inspect a (decode B (numbers B p w a)) x P [] 0 t = ideal P w [] t :=
  inspect_exact _ _ _ _ _ _ _ _ (matches_packed hb p a x P w 0 e)

end ThinMatmul.ReaderPolicy
