import ThinMatmul.LayerReaderMaps

/-!
# Two tensor passes for one reader

All unoccupied split columns are ignored on the second pass. The
first pass evaluates or interpolates each occupied column at all
points. Its output is the input layout of the square split basis.
-/
namespace ThinMatmul.Layer.Reader
open Lean.Grind ThinMatmul.Panel ThinMatmul.Interpolate ThinMatmul.PackedDigit
open ThinMatmul.BatchRestriction ThinMatmul.DisjointRecovery
universe u
variable {K : Type u} [Field K] {s d m n p L I V : Nat} {w : Labels s}
variable (A : Splitter K p L) (C : Convolution K d m n)
    (hp : 0 < p) (S : Selection w d m)
    (hm : 0 < m) (hg : 0 < copyCount I d m n) (hz : 0 < dotCount V p s)
    (hn : 0 < n)

abbrev Tag (d m n : Nat) := Fin (T d m n)
abbrev Group (I V s d m n p : Nat) := G I d m n × Z V p s × Tag d m n

def groupList (I V s d m n p : Nat) : Schedule (Group I V s d m n p) :=
  (Schedule.fin _).pair ((Schedule.fin _).pair (Schedule.fin _))

def base : Group I V s d m n p := (⟨0,hg⟩,⟨0,hz⟩,⟨0,(T_bounds ..).1⟩)

def dummy (d : Nat) : Child s d m p :=
  (fun _ => ⟨0,hm⟩,fun _ => ⟨0,hp⟩,fun _ => 0)

def atColumn (u : Digits s A.width) :=
  ((A.scatter hp S).find u).getD (dummy (s := s) hp hm d)

abbrev Middle (a I V s d m n p : Nat) :=
  Group I V s d m n p × Digits d (m+n-1) × Digits s a

def convolution : Pass K (ChildY s p I V d m n) (Middle A.width I V s d m n p) where
  T := Group I V s d m n p × Digits s A.width
  enumeration := (groupList ..).pair (Power.alphabet _ _)
  base := (base hg hz,fun _ => ⟨0,A.width_pos⟩)
  d := d
  p := m+n-1
  m := n
  M := C.M
  place z := C.place (atColumn A hp S hm z.2).1
  inj z := C.inj (atColumn A hp S hm z.2).1
  keep z := C.allow (Held.tag z.1.2.2) (atColumn A hp S hm z.2).1
  source z := point z.1.1 z.1.2.1 (atColumn A hp S hm z.2)
  pick j := ((j.1,j.2.2),j.2.1)

theorem convolution_eval (v : ChildY s p I V d m n → K)
    (t : Group I V s d m n p) (k : Digits d (m+n-1)) (u : Digits s A.width) :
    (convolution A C hp S hm hg hz).eval v (t,k,u) =
      inner C v t.1 t.2.1 (Held.tag t.2.2,k) (atColumn A hp S hm u) := by
  apply total_congr
  intro y _
  exact C.entry (Held.tag t.2.2,k) (atColumn A hp S hm u).1 y (v (point t.1 t.2.1 (atColumn A hp S hm u) y))

def split : Pass K (Middle A.width I V s d m n p) (RawY s p L I V d m n) where
  T := Group I V s d m n p × Digits d (m+n-1)
  enumeration := (groupList ..).pair (Power.alphabet _ _)
  base := (base hg hz,fun _ => ⟨0,by omega⟩)
  d := s
  p := A.width
  m := A.width
  M := A.M
  place _ := id
  inj _ := fun _ _ e => e
  keep _ u := ((A.scatter hp S).find u).isSome
  source z u := (z.1,z.2,u)
  pick i := (((i.1.1,i.2.1,Held.key d m n i.1.2.1),i.1.2.2),A.row ∘ i.2.2)

def chain : Chain K (ChildY s p I V d m n) (RawY s p L I V d m n) :=
  .next (.next .start (convolution A C hp S hm hg hz)) (split A hp S hm hg hz hn)

theorem run (v : ChildY s p I V d m n → K) (i : RawY s p L I V d m n)
    (hi : i ∈ rawY s p L I V d m n) :
    (chain A C hp S hm hg hz hn).eval v i =
      total (childY I V d m n hp w A.bound) (fun x => coefficient A C S x i * v x) := by
  have ht : i.1.2.1 ∈ Held.tags d m n :=
    (mem_cross.mp (mem_cross.mp (mem_cross.mp hi).1).2).1
  let t : Group I V s d m n p := (i.1.1,i.2.1,Held.key d m n i.1.2.1)
  let col := A.scatter hp S
  let alpha := Power.alphabet A.width s
  let coef := fun u : Digits s A.width => prod (fun j => A.M.mat (A.row (i.2.2 j)) (u j))
  let value := inner C v i.1.1 i.2.1 i.1.2
  let f := (convolution A C hp S hm hg hz).eval v
  change total alpha.entries (fun u => coef u *
    (if (col.find u).isSome then f (t,i.1.2.2,u) else 0)) = _
  have one (u : Digits s A.width) : f (t,i.1.2.2,u) =
      value ((col.find u).getD (dummy hp hm d)) := by
    unfold f
    rw [convolution_eval]
    simp only [t,Held.tag_key ht]
    rfl
  simp only [one]
  have nd : alpha.entries.Nodup := indices_nodup _ (List.nodup_finRange _) _
  rw [col.sum alpha nd value (dummy hp hm d) coef,reorder]
  apply total_congr
  intro x hx
  exact congrArg (· * value x) (A.coeff hp S x hx i.2.2)

theorem unpadded (d m n s V I p Q : Nat) :
    (groupList I V s d m n p).size * (m+n-1)^d * ((p+1)*Q)^s ≤ I*V*Q^s := by
  have copies : copyCount I d m n * (T d m n * (m+n-1)^d) ≤ I := Nat.div_mul_le_self ..
  have dots : dotCount V p s * (p+1)^s ≤ V := Nat.div_mul_le_self ..
  simp only [groupList,Schedule.size_pair,Schedule.size_fin,Nat.mul_pow]
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul copies dots))
  exact Nat.le_of_eq (by ac_rfl)

theorem space :
    let a := convolution A C hp S hm hg hz
    let b := split A hp S hm hg hz hn
    a.enumeration.size * a.p^a.d ≤ I*V*(A.b+A.r)^s ∧
    b.enumeration.size * b.p^b.d ≤ I*V*(A.b+A.r)^s := by
  have len (x y : Nat) : (Power.alphabet x y).size = x^y := by
    change (indices (Schedule.fin x) y).length = _
    rw [indices_size,Schedule.size_fin]
  simp only [convolution,split,Schedule.size_pair,len]
  rw [Nat.mul_right_comm _ (A.width^s)]
  exact ⟨unpadded ..,unpadded ..⟩

end ThinMatmul.Layer.Reader
