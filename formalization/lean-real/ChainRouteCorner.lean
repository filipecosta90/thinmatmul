import ChainRouteMatrix
import ThinMatmul.PackedBranchClass

/-! Equality of entries of the routed tensor restriction and of the
single-site map, including the forbidden and off-diagonal corners. -/
namespace ThinMatmul.ReaderResidue.Site
open Lean.Grind ReaderSwap
open PackedBranch.Parallel
open Copies (combine major minor)
universe u
variable {K : Type u} [CommRing K] {N m d h n v w a b c : Nat} {D : Digits N m}
    {k : Fin m} {P : Shape N} {s q : Bool} {hd : 0 < d} {t : Fin d}

def castLocal {q t : Bool} (e : q=t) (x : Local s q n) : Local s t n := by
  cases e; exact x

theorem other {b q : Bool} (ne : b ≠ q) : b = !q := by
  cases b <;> cases q <;> simp_all

def corner (K : Type u) [CommRing K] (s q b : Bool) (hn : 0 < n)
    (dv : d ∣ h) (r : Fine hd h t) (x : Local s q n) (z : Local s b n) : K :=
  if e : q = b then diagEntry K s b hn dv r (castLocal e x) z else
  if u : q = s then if v : b = !s then off hn s
    (MultiTensor.delta (castLocal u x)) (castLocal v z) else 0 else 0

theorem corner_eq (a : Site D k P) (l : D.Labels)
    (i : Fin P.w) (j : Fin P.v) (r : a.Residue) (q b : Bool)
    (x : Row D k q) (z : Row D k b) :
    a.action (Layer.delta (K:=K) (a.cell l i j r q x)) (a.cell l i j r b z) =
      corner K (D.second k) q b (D.pos k) a.div r x z := by
  by_cases eq : q = b
  · subst q
    rw [a.grid,corner,dite_eq_left rfl]
    rfl
  by_cases hq : q = D.second k
  · have hb : b = !(D.second k) := other (hq ▸ Ne.symm eq)
    subst q b
    rw [a.off_diagonal]
    simp [corner,castLocal]
  have e : q = !(D.second k) := other hq
  have hb : b = D.second k := by rw [other (Ne.symm eq),e,Bool.not_not]
  subst q b
  rw [a.absent]
  simp [corner]

def firstChild (hn : 0 < n) (size : c+a = a1 false n*h)
    (ready : Ready false n v) (j : Fin v) (r : Fin h)
    (q : Bool) (x : Local false q n) :
    Fin (if q then c+a else n*h) × Mark false q n v := by
  cases q with
  | false => exact returnedAt hn ready false j x.2 (major hn x.1) (atDegree r (minor hn x.1))
  | true => exact returnedAt hn ready true j x.2 (0 : Fin 1) (Fin.cast size.symm (atDegree r.rev x.1))

def secondChild (hn : 0 < n) (size : b+a = n*h)
    (ready : Ready true n v) (j : Fin v) (r : Fin h)
    (q : Bool) (x : Local true q n) :
    Fin (if q then a1 true n*h else b+a) × Mark true q n v := by
  cases q with
  | false => exact returnedAt hn ready false j x.2 (major hn x.1) (Fin.cast size.symm (atDegree r (minor hn x.1)))
  | true => exact returnedAt hn ready true j x.2 (0 : Fin 1) (atDegree r.rev x.1)

theorem first_corner (hn : 0 < n) (hh : 0 < h) (size : c+a = a1 false n*h)
    (ready : Ready false n v) (crop : v ≤ w) (j : Fin v) (dv : d ∣ h) (r : Fine hd h t)
    (q e : Bool) (x : Local false q n) (z : Local false e n) :
    (((firstMove K hn hh size).wired hn ready crop).step q).maps.right
      (firstChild hn size ready j r.val q x)
      (here (Nat.succ_mul n h).symm r.val z.2,
       unrouted hn ready crop (coordinate hn ⟨e,z.1⟩,j)) =
    corner K false q e hn dv r x z := by
  cases q <;> cases e
  · have E := first_ordinary (K:=K) hn hh size ready crop j (ord hn r x) (ord hn r z) rfl
    change (((firstMove K hn hh size).wired hn ready crop).step false).maps.right
      (firstChild hn size ready j r.val false x)
      (here (Nat.succ_mul n h).symm r.val z.2,
       unrouted hn ready crop (ordinary hn (combine (major hn z.1) (minor hn z.1)),j)) =
      corner K false false false hn dv r x z at E
    rw (config := {transparency := .default}) [Copies.join_split hn z.1] at E
    exact E
  · exact lower_spill (K:=K) hn hh size ready crop j r.val x z
  · refine (first_at (K:=K) hn hh size ready crop true j x.2 (0 : Fin 1)
      (Fin.cast size.symm (atDegree r.val.rev x.1)) _ _).trans ?_
    apply Classical.byContradiction
    intro nz
    have bad := first_class (K:=K) hn hh size true _ _ ⟨false,z.1⟩ nz
    simp [allowed] at bad
  · have E := first_exchange (K:=K) hn hh size ready crop j dv (ex dv r x) (ex dv r z) rfl
    have rv : (ex dv r z).1.val.rev = r.val := Fin.rev_rev _
    rw [rv] at E
    exact E

theorem second_corner (hn : 0 < n) (hh : 0 < h) (size : b+a = n*h)
    (ready : Ready true n v) (crop : v ≤ w) (j : Fin v) (dv : d ∣ h) (r : Fine hd h t)
    (q e : Bool) (x : Local true q n) (z : Local true e n) :
    let len : b+h+a = (n+1)*h := by rw [Nat.succ_mul,← size]; omega
    (((secondMove K hn hh size).wired hn ready crop).step q).maps.out
      (secondChild hn size ready j r.val q x)
      (here len r.val z.2,unrouted hn ready crop (coordinate hn ⟨e,z.1⟩,j)) =
    corner K true q e hn dv r x z := by
  intro len
  cases q <;> cases e
  · have E := second_ordinary (K:=K) hn hh size ready crop j (ord hn r x) (ord hn r z) rfl
    change (((secondMove K hn hh size).wired hn ready crop).step false).maps.out
      (secondChild hn size ready j r.val false x)
      (here len r.val z.2,
       unrouted hn ready crop (ordinary hn (combine (major hn z.1) (minor hn z.1)),j)) =
      corner K true false false hn dv r x z at E
    rw (config := {transparency := .default}) [Copies.join_split hn z.1] at E
    exact E
  · refine (second_at (K:=K) hn hh size ready crop false j x.2 (major hn x.1)
      (Fin.cast size.symm (atDegree r.val (minor hn x.1))) _ _).trans ?_
    apply Classical.byContradiction
    intro nz
    have bad := second_class (K:=K) hn hh size false _ _ ⟨true,z.1⟩ nz
    simp [allowed] at bad
  · exact upper_spill (K:=K) hn hh size ready crop j r.val x z
  · have E := second_exchange (K:=K) hn hh size ready crop j dv (ex dv r x) (ex dv r z) rfl
    have rv : (ex dv r z).1.val.rev = r.val := Fin.rev_rev _
    rw [rv] at E
    exact E

end ThinMatmul.ReaderResidue.Site
