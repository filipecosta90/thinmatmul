import ThinMatmul.PackedBranchPool

/-!
# Joining blocks of ranked histories

A first disagreement before the cut is settled in the first tree.
If all ranks agree through the cut, the second tree sees the same
intermediate tensor. The next tree may depend on the entire prefix.
-/
namespace ThinMatmul.PackedBranch
open Lean.Grind ThinMatmul.MultiTensor
open ThinMatmul.PackedHistory (Batch History Policy)
open ThinMatmul.PackedRestriction (Tree Compatible continued)
universe u
variable {K : Type u} [CommRing K] {T D C : Tensor K} {l r : List Batch}

def cut (r : List Batch) : (l : List Batch) → History (l++r) → History l × History r
  | [],x => ((),x)
  | _::l,(i,x) => let y := cut r l x; ((i,y.1),y.2)

theorem cut_compatible (x y z : History (l++r))
    (head : Compatible (cut r l x).1 (cut r l y).1 (cut r l z).1)
    (tail : (cut r l x).1 = (cut r l y).1 → (cut r l y).1 = (cut r l z).1 →
      Compatible (cut r l x).2 (cut r l y).2 (cut r l z).2) : Compatible x y z := by
  induction l with
  | nil => exact tail rfl rfl
  | cons b l ih =>
    obtain ⟨i,x⟩ := x
    obtain ⟨j,y⟩ := y
    obtain ⟨k,z⟩ := z
    refine ⟨head.1,fun a c => ih x y z (head.2 a c) ?_⟩
    intro e f
    exact tail (Prod.ext a e) (Prod.ext c f)

def append (P : Tree l T D) (Q : History l → Tree r D C) : Tree (l++r) T C where
  run x := (P.run (cut r l x).1).thenDo ((Q (cut r l x).1).run (cut r l x).2)
  blocked x y z bad a ha b hb c hc := by
    by_cases ok : Compatible (cut r l x).1 (cut r l y).1 (cut r l z).1
    · have miss :
          ¬ ((cut r l x).1 = (cut r l y).1 → (cut r l y).1 = (cut r l z).1 →
            Compatible (cut r l x).2 (cut r l y).2 (cut r l z).2) :=
        fun tail => bad (cut_compatible x y z ok tail)
      by_cases i : (cut r l x).1 = (cut r l y).1
      · by_cases j : (cut r l y).1 = (cut r l z).1
        · rw [i,j]
          exact (Maps.apply (P.run _).valid _ _ _).trans ((Q _).blocked _ _ _
            (fun h => miss (fun _ _ => h)) a ha b hb c hc)
        · exact (miss (fun _ e => (j e).elim)).elim
      · exact (miss (fun e _ => (i e).elim)).elim
    · exact continued _ _ _ _ _ _ (P.blocked _ _ _ ok) a b c

def extend {R : Type} (Q : Policy R r) : {l : List Batch} → Policy R l → Policy R (l++r)
  | [],_ => Q
  | _::_,(a,f) => (a,fun v => extend Q (f v))

end ThinMatmul.PackedBranch
