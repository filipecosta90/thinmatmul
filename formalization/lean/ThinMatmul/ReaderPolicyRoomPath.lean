import ThinMatmul.ReaderPolicyRoomStep

/-!
# From a decreasing list of visits to the concrete digit positions

For every prefix the outgoing length is the one specified by its
last visit. The proof uses the actual word processed by the policy.
-/
namespace ThinMatmul.ReaderPolicy
open Lean.Grind BlockVariance BlockVariance.Reader ReaderResidue
open ThinMatmul.Dyadic (Pair Path)
universe u
variable {K : Type u} [CommRing K] {N : Nat}
    {l : List (Reader K N)} {a : Reader K N}

namespace DyadicBlock

def four (p : Pair) := (pair p).flatMap (List.replicate 2)

theorem length_four (ps : List Pair) : (ps.flatMap four).length = 4*ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.mul_succ]
    change 4 + _ = _
    omega

theorem dual_four (b : Nat) (bands : List Nat) :
    Dual.perRoot b bands = (bands.flatMap (visitsIn b)).flatMap four := by
  rw [Dual.perRoot,perRoot,List.flatMap_assoc]; rfl

theorem digit_at {m : Nat} (D : Digits N m) (k : Fin m) :
    D.moves[k.val]? = some (D.move k) := by
  rw [by_index,List.getElem?_ofFn,dite_eq_left k.isLt]

theorem slot_data {m : Nat} (D : Digits N m) (ps : List Pair) (p : Pair)
    (tail : List Move) (hv : p.Valid)
    (digits : D.moves = ps.flatMap four ++ four p ++ tail)
    (k : Fin m) (lo : 4*ps.length ≤ k.val) (hi : k.val < 4*ps.length+4) :
    D.n k + 1 = p.u ∧ D.second k = decide (4*ps.length+2 ≤ k.val) := by
  have eq := digit_at D k
  rw [digits,List.append_assoc,List.getElem?_append_right (by rw [length_four]; exact lo),
    length_four,List.getElem?_append_left (by change _ < 4; omega)] at eq
  have val : (four p)[k.val-4*ps.length]? =
      some ⟨p.u-2,decide (4*ps.length+2 ≤ k.val)⟩ := by
    have d : k.val-4*ps.length = 0 ∨ k.val-4*ps.length = 1 ∨
        k.val-4*ps.length = 2 ∨ k.val-4*ps.length = 3 := by omega
    rcases d with e|e|e|e <;> rw [e]
    · rw [_root_.decide_eq_false (show ¬4*ps.length+2 ≤ k.val by omega)]; rfl
    · rw [_root_.decide_eq_false (show ¬4*ps.length+2 ≤ k.val by omega)]; rfl
    · rw [decide_eq_true (by omega)]; rfl
    · rw [decide_eq_true (by omega)]; rfl
  rw [val] at eq
  have h : p.u-2 = D.n k-1 := congrArg Move.offset (Option.some.inj eq)
  have := hv.1
  have := D.pos k
  exact ⟨by omega,congrArg Move.second (Option.some.inj eq.symm)⟩

end DyadicBlock

namespace Setup
open DyadicBlock (four length_four slot_data)

variable (s : Setup l) (i : Cursor a l) (q : Word l)

/-- At each visit the two moves obey the skip/exchange rule. The
active slots carry the planned stride. -/
def Follows (ps : List Pair) :=
  ∀ (u : List Pair) (p : Pair) (v : List Pair), ps = u ++ p::v →
    s.Visit i q (4*u.length) ∧ s.Prescribed i q (4*u.length) p

theorem follows_prefix (u v : List Pair) (h : s.Follows i q (u++v)) : s.Follows i q u := by
  intro w p z e
  apply h w p (z++v)
  rw [e,List.append_assoc,List.cons_append]

theorem end_visit (ps : List Pair) (p : Pair) (tail : List Move)
    (digits : a.D.moves = ps.flatMap four ++ four p ++ tail)
    (h : Ready i q p) (start : (s.current i q (4*ps.length)).L = p.before)
    (v : s.Visit i q (4*ps.length)) (shift : s.Prescribed i q (4*ps.length) p) :
    s.Guards i q (4*ps.length) 4 ∧ (s.current i q (4*ps.length+4)).L = p.after := by
  have data := slot_data a.D ps p tail h.valid digits
  refine s.visit_step i q h ?_ ?_ start v
  · intro k lo hi
    have d := data k lo (by omega)
    exact ⟨d.1,d.2.trans (decide_eq_false (by omega)),shift k lo (by omega)⟩
  · intro k lo hi
    have d := data k (by omega) hi
    exact ⟨d.1,d.2.trans (decide_eq_true lo),shift k (by omega) hi⟩

theorem along_path {ps : List Pair} {L M : Nat} (path : Path ps L M)
    (tail : List Move) (digits : a.D.moves = ps.reverse.flatMap four ++ tail)
    (v : s.Follows i q ps.reverse) (hn : 4 ≤ N)
    (initial : cap (a.shape (i.label q)) ≤ N^92)
    (start : (a.shape (i.label q)).L = M)
    (div : ∀ p ∈ ps, (a.shape (i.label q)).d ∣ p.h)
    (ratio : M ≤ (2*N)*L) :
    s.Guards i q 0 (4*ps.reverse.length) ∧ (s.current i q (4*ps.reverse.length)).L = L := by
  induction path generalizing tail with
  | nil =>
    constructor
    · intro k _ lt; simp at lt
    · exact start
  | @cons p ps M hp _ ih =>
    rw [List.reverse_cons] at v digits ⊢
    rw [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil] at digits
    have frac : M ≤ (2*N)*p.before := by
      have le : p.after ≤ p.before := by have := (Dyadic.Pair.moves hp).1; omega
      exact Nat.le_trans ratio (Nat.mul_le_mul_left _ le)
    have prev := ih (four p ++ tail) (by rw [digits,List.append_assoc])
      (s.follows_prefix i q _ _ v) start (fun r hr => div r (List.mem_cons_of_mem _ hr)) frac
    have ready : Ready i q p :=
      ⟨hp,hn,initial,div p (List.mem_cons_self),by rw [start]; exact frac⟩
    obtain ⟨act,shift⟩ := v ps.reverse p [] rfl
    have step := s.end_visit i q ps.reverse p tail digits ready prev.2 act shift
    rw [List.length_append,List.length_singleton,Nat.mul_succ]
    have both := s.guard_append i q prev.1 (by rw [Nat.zero_add]; exact step.1)
      (r := 4)
    exact ⟨both,step.2⟩

end Setup
end ThinMatmul.ReaderPolicy
