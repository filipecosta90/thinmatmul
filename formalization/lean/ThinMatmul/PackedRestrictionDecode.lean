import ThinMatmul.PackedRestrictionGroup

/-!
Recover a leg's history before applying the residues. On a held
batch read the leading remaining digit of each participating
integer. On a reader batch read the binary word on the current
active roots. The recovered rank determines the next active list.
-/
namespace ThinMatmul.PackedRestriction
open PackedHistory
variable {B : Nat} {l : List Batch} {w : Batch} {R : Type} [DecidableEq R]

abbrev Observations := List (List (Fin 4))

def observed (a : Fin 3) : {l : List Batch} → Policy R l → History l → Observations
  | [], _, _ => []
  | w::_, (A,next), (r,x) =>
      let later := observed a (next (A.exchange r)) x
      if a = w.held then later else List.ofFn (A.labels r) :: later

def heads (B : Nat) (l : List Batch) (w : Batch) (v : Row) : List Int :=
  (List.range (width B w)).map (fun i => v i / ts B l w i)

def tail (B : Nat) (l : List Batch) (w : Batch) (a : Fin 3) (v : Row) : Row :=
  fun i => if a = w.held ∧ i < width B w then v i % ts B l w i else v i

theorem next_digit (hb : 4 ≤ B) (r : PackedHistory.Rank w) (x : History l) {i : Nat}
    (hi : i < width B w) :
    let n := numbers B empty (l:=w::l) (r,x) w.held i
    n / ts B l w i = digit B r i ∧ n % ts B l w i = numbers B empty x w.held i := by
  have pos : 0 < ts B l w i := Int.pow_pos (by omega)
  refine (Int.ediv_emod_unique pos).mpr ⟨?_,?_⟩
  · simp only [numbers,empty,List.nil_append,stream,chunk,hi,and_self,↓reduceIte,
      List.singleton_append,PackedDigit.value,ts,stream_length]
    rw [Int.add_comm, Int.mul_comm]
  · simpa only [numbers,empty,List.nil_append,ts] using stream_bounds hb x w.held i

theorem next_tail (hb : 4 ≤ B) (r : PackedHistory.Rank w) (x : History l) (a : Fin 3) :
    tail B l w a (numbers B empty (l:=w::l) (r,x) a) = numbers B empty x a := by
  funext i
  rw [tail]
  split
  · rename_i h
    obtain ⟨rfl,hi⟩ := h
    exact (next_digit hb r x hi).2
  · rename_i h
    simp only [numbers,empty,List.nil_append,stream,chunk,ite_eq_right h]

def signatureOf (B : Nat) (r : PackedHistory.Rank w) :=
  (List.range (width B w)).map (digit B r)

theorem next_heads (hb : 4 ≤ B) (r : PackedHistory.Rank w) (x : History l) :
    heads B l w (numbers B empty (l:=w::l) (r,x) w.held) = signatureOf B r :=
  List.map_congr_left fun _ h => (next_digit hb r x (List.mem_range.mp h)).1

theorem signature_unique (hb : 4 ≤ B) :
    Function.Injective (signatureOf (w:=w) B) := by
  intro i j e
  exact digit_injective hb (fun k hk =>
    List.map_inj_left.mp e k (List.mem_range.mpr hk))

theorem word_unique (A : Active R w) :
    Function.Injective (fun i => List.ofFn (A.labels i)) := by
  intro i j e
  have h : A.labels i = A.labels j := by
    funext k
    have hi : k.val < (List.ofFn (A.labels i)).length := by simp
    have hj : k.val < (List.ofFn (A.labels j)).length := by simp
    have eq := congrArg (fun xs => xs[k.val]?) e
    simp only [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,
      List.getElem_ofFn, Option.some.injEq] at eq
    exact eq
  apply A.labels_order
  intro k
  rw [h]
  exact Nat.le_refl _

def lookup {I : Type} [DecidableEq I] (f : PackedHistory.Rank w → I) (y : I) :=
  (List.finRange w.M).find? (fun i => decide (f i = y))

theorem lookup_spec {I : Type} [DecidableEq I] (f : PackedHistory.Rank w → I)
    (inj : Function.Injective f) (i : PackedHistory.Rank w) :
    lookup f (f i) = some i := by
  unfold lookup
  cases h : (List.finRange w.M).find? (fun j => decide (f j = f i)) with
  | none => exact ((List.find?_eq_none.mp h) i (List.mem_finRange i) (by simp)).elim
  | some j =>
    have hj := List.find?_some h
    exact congrArg some (inj (of_decide_eq_true hj))

def read (B : Nat) (l : List Batch) (a : Fin 3) (A : Active R w)
    (obs : Observations) (v : Row) : Option (PackedHistory.Rank w × Observations) :=
  if a = w.held then
    (lookup (signatureOf B) (heads B l w v)).map (·,obs)
  else
    match obs with
    | [] => none
    | u::obs => (lookup (fun i => List.ofFn (A.labels i)) u).map (·,obs)

def decode (B : Nat) (a : Fin 3) :
    {l : List Batch} → Policy R l → Observations → Row → Option (History l)
  | [], _, _, _ => some ()
  | w::l, (A,next), obs, v =>
    (read B l a A obs v).bind fun t =>
      (decode B a (next (A.exchange t.1)) t.2 (tail B l w a v)).map (t.1,·)

theorem decode_correct (hb : 4 ≤ B) (a : Fin 3) (P : Policy R l) (h : History l) :
    decode B a P (observed a P h) (numbers B empty h a) = some h := by
  induction l with
  | nil => cases h; rfl
  | cons w l ih =>
    obtain ⟨A,next⟩ := P
    obtain ⟨r,x⟩ := h
    have eq : read B l a A (observed a (l:=w::l) (A,next) (r,x))
        (numbers B empty (l:=w::l) (r,x) a) =
        some (r,observed a (next (A.exchange r)) x) := by
      by_cases e : a = w.held
      · rw [e,read.eq_def,ite_eq_left rfl,observed,ite_eq_left rfl,next_heads hb,
          lookup_spec _ (signature_unique hb)]
        rfl
      · simp only [read,observed,ite_eq_right e,lookup_spec _ (word_unique A),Option.map_some]
    rw [decode,eq]
    simp only [Option.bind_some,next_tail hb,ih,Option.map_some]

def locate (B : Nat) (a : Fin 3) (P : Policy R l) (x : History l × Dot) :=
  (observed a P x.1,place B x.1 a x.2)

def recover (B : Nat) (a : Fin 3) (P : Policy R l) (y : Observations × Slot) :=
  (decode B a P y.1 y.2.1).map fun h =>
    (h,y.2.2.1,fun i => y.2.2.2 i - numbers B empty h (a+1) i)

theorem recover_correct (hb : 4 ≤ B) (a : Fin 3) (P : Policy R l) (x : History l × Dot) :
    recover B a P (locate B a P x) = some x := by
  simp only [recover,locate,place,decode_correct hb,Option.map_some,
    show ∀ u v : Int, u + v - u = v from fun u v => by omega]

theorem locate_injective (hb : 4 ≤ B) (a : Fin 3) (P : Policy R l) :
    Function.Injective (locate B a P) := by
  intro i j h
  exact Option.some.inj ((recover_correct hb a P i).symm.trans
    ((congrArg (recover B a P) h).trans (recover_correct hb a P j)))

end ThinMatmul.PackedRestriction
