import TiltFactoryCall

/-! A runtime that also totals record preparation. Rejected calls pay
for the record as soon as the lower scale test passes. Tail pages are
loaded only after checking dimensions. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000
set_option cleanup.letToHave false
namespace ThinMatmul.Cascade.Compile.Guarded.First.StationSeed
open BudgetTransfer ShortListScale
variable {n u v L t q N D M d m B : ℕ}

def top (g : Stations n u v t L) (j : Flat.Aspect n t)
    (M : ℕ) (hm : M^2 ≤ n) (q : ℕ) (hq : Φ n ≤ q)
    (deg : CoversSeeds L D) (guard : 2^(n*q) ≤ 8*N) :
    {z : Tilting n q M L (Grid.point n j.val) (Flat.Tilt.cost L) × ℕ //
      z.1 = g.firstTable j M hm q hq ∧ z.2 ≤ Flat.Tilt.ledgerLimit L D N} := by
  by_cases zero : M = 0
  · subst M
    let r := plain g.large j g.base q hq deg guard
    let c (a : Realized n q L (Grid.point n j.val) (catalogCost L (Flat.scaleCost L))) : Tilting n q 0 L (Grid.point n j.val) (Flat.Tilt.cost L) :=
      ⟨a.F,a.valid.relax (Flat.Tilt.ordinary L),
        fun u v e => ⟨(a.batch u v e).val,((a.relax (Flat.Tilt.ordinary L)).batch u v e).property⟩⟩
    exact ⟨(c r.val.1,r.val.2),congrArg c r.property.1,r.property.2⟩
  · simp only [Stations.firstTable,dite_eq_right zero]
    exact wide g.large j g.top (Nat.pos_of_ne_zero zero) hm q hq deg guard

abbrev Run (d : ℕ) := (a b : ℕ) → List Entry → Option (Output a b d) × ℕ

def leaf : Run 0 := fun a b xs => (empty a b xs,0)

def flat (deg : CoversSeeds L D) (N : ℕ)
    (g : Flat.Paid n t L) (hl : 184921 ≤ L) (j : Flat.Aspect n t) (tail : Run d) : Run (d+1) :=
  fun a b xs => match xs with
  | [] => (none,0)
  | (q,u,v,h,w)::rest =>
    if ch : cheap n (8*N) q then
      if large : Φ n ≤ q then
        let z := (plain hl j g q large deg (cheap_iff.mp ch)).val
        let r := z.1
        if good : q ≤ u*v ∧ 0<u ∧ 0<v ∧ 0<h ∧ 0<w ∧ a ≤ h*r.F.x*u ∧ b ≤ w*r.F.y*v then
          let y := tail h w rest
          (y.1.map (fun p => addFlat j p r a b u v good),z.2+y.2)
        else (none,z.2)
      else (none,0)
    else (none,0)

def root (deg : CoversSeeds L D) (N : ℕ) (g : Stations n u v t L)
    (j : Flat.Aspect n t) (M : ℕ) (hm : M^2 ≤ n) (tail : Run d) : Run (d+1) :=
  fun a b xs => match xs with
  | [] => (none,0)
  | (q,u,v,h,w)::rest =>
    if ch : cheap n (8*N) q then
      if large : Φ n ≤ q then
        let z := (top g j M hm q large deg (cheap_iff.mp ch)).val
        let r := z.1
        if good : q ≤ u*v ∧ 0<u ∧ 0<v ∧ 0<h ∧ 0<w ∧ a ≤ h*r.F.x*u ∧ b ≤ w*r.F.y*v then
          let y := tail h w rest
          (y.1.map (fun p => addOuter j p r a b u v good),z.2+y.2)
        else (none,z.2)
      else (none,0)
    else (none,0)

def Counts (p : Run d) (f : Runtime d) (ns : List ℕ) (m B : ℕ) : Prop :=
  ∀ a b xs, xs ∈ trials ns m → (p a b xs).1 = f a b xs ∧ (p a b xs).2 ≤ B

theorem leaf_counts : Counts leaf empty [] m 0 := fun _ _ _ _ => ⟨rfl,le_rfl⟩

variable {ns : List ℕ} {tail : Run d} {rest : Runtime d}

theorem flat_counts (deg : CoversSeeds L D) (g : Flat.Paid n t L) (hl : 184921 ≤ L)
    (j : Flat.Aspect n t) (budget : 2^(ns.length+1)*m ≤ 8*N)
    (ih : Counts tail rest ns (2*m) B) :
    Counts (flat deg N g hl j tail) (plainStep j (g.plainReader hl j) rest)
      (n::ns) m (Flat.Tilt.ledgerLimit L D N + B) := by
  intro a b xs mem
  obtain ⟨q,u,v,h,w,xs,rfl,ok,_,_,_,_,hx,_⟩ := unroll mem budget
  have ch := cheap_iff.mpr ok
  simp only [flat,plainStep,dite_eq_left ch]
  by_cases hq : Φ n ≤ q
  · have paid := (plain hl j g q hq deg ok).property
    simp only [dite_eq_left hq,paid.1]
    split
    · exact ⟨congrArg (Option.map _) (ih h w xs hx).1,Nat.add_le_add paid.2 (ih h w xs hx).2⟩
    · exact ⟨rfl,paid.2.trans (Nat.le_add_right ..)⟩
  · simp only [dite_eq_right hq,Nat.zero_le,and_self]

theorem root_counts (deg : CoversSeeds L D) (g : Stations n u v t L)
    (j : Flat.Aspect n t) (M : ℕ) (hm : M^2 ≤ n) (budget : 2^(ns.length+1)*m ≤ 8*N)
    (ih : Counts tail rest ns (2*m) B) :
    Counts (root deg N g j M hm tail) (outerStep j (g.firstTable j M hm) rest)
      (n::ns) m (Flat.Tilt.ledgerLimit L D N + B) := by
  intro a b xs mem
  obtain ⟨q,u,v,h,w,xs,rfl,ok,_,_,_,_,hx,_⟩ := unroll mem budget
  have ch := cheap_iff.mpr ok
  simp only [root,outerStep,dite_eq_left ch]
  by_cases hq : Φ n ≤ q
  · have paid := (top g j M hm q hq deg ok).property
    simp only [dite_eq_left hq,paid.1]
    split
    · exact ⟨congrArg (Option.map _) (ih h w xs hx).1,Nat.add_le_add paid.2 (ih h w xs hx).2⟩
    · exact ⟨rfl,paid.2.trans (Nat.le_add_right ..)⟩
  · simp only [dite_eq_right hq,Nat.zero_le,and_self]

end ThinMatmul.Cascade.Compile.Guarded.First.StationSeed
