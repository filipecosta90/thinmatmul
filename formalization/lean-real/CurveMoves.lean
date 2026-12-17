import CurveCorrect

/-! A move as two actual sorted packed jobs. The mark preserves the
monomial stride as well as the split multiplicity and the two labels. -/
set_option autoImplicit false
namespace ThinMatmul.Aspect.Splits
open PackedBranch MultiState RunClock ClockPlan
open ThinMatmul.Dyadic (Pair)
open PackedHistory (Batch)
variable {s m x y z : ℕ} {q : Pair} {c : Counts}

abbrev Tag := Batch × ℕ × ℕ
def receipt (j : Job) : Tag := (j.batch,j.p+1,j.r)
def tags (q : Pair) (i : Leg) (c : Counts) := (split q i c).map fun b => (b,q.u-1,2*q.h)

theorem apply_full (r : Rule) (c : Counts) (i q : Bool)
    (fy : r.heldY = if i then 1 else 2)
    (fz : r.heldZ = if q then 0 else if i then 2 else 1)
    {x y z m h : Nat} (hm : 1 ≤ m) (e : m*h = x+y+z+2) :
    ∃ jobs, Play jobs (roots c (x+h) y z (view i q)) (roots (r.step c) x y z (view i q)) ∧
      jobs.map receipt = [(r.Y c,m,h),(r.Z c,m,h)] := by
  let f := view i q
  let X := f (rootX y z)
  let Y := f (rootY x z)
  let Z := f (rootZ x y)
  let Y₀ := f (rootY (x+h) z)
  let Z₀ := f (rootZ (x+h) y)
  let U := copies c.x X
  let W := copies (c.y-r.number c.y) Y ++ copies (r.number c.y) X
  let V := copies (c.z-r.number c.z) Z ++ copies (r.number c.z) X
  have em := Nat.sub_add_cancel hm
  have sy : (m-1+1)*h = (x+1)+(y+1)+z := by rw [em,e]; omega
  have sz : (m-1+1)*h = (x+1)+(z+1)+y := by rw [em,e]; omega
  let j : Job := ⟨r.Y c,xor i q,m-1,z,x+1,y+1,h,sy⟩
  let k : Job := ⟨r.Z c,!(xor i q),m-1,y,x+1,z+1,h,sz⟩
  have ey (a : Shape) : face (r.Y c) (xor i q) a = f a.turn := by
    rcases a with ⟨_,_,_,l⟩
    cases i <;> cases q <;> cases l <;>
      simp [face,Rule.Y,fy,f,view,Shape.turn,Shape.reflect]
  have ez (a : Shape) : face (r.Z c) (!(xor i q)) a = f a.reflect.turn.turn := by
    rcases a with ⟨_,_,_,l⟩
    cases i <;> cases q <;> cases l <;>
      simp [face,Rule.Z,fz,f,view,Shape.turn,Shape.reflect]
  have a : Act j (copies c.y Y₀ ++ (U ++ copies c.z Z₀)) (W ++ (U ++ copies c.z Z₀)) := by
    intro s
    simpa only [j,copies,W,Y₀,Y,X,ey,rootX,rootY,rootZ,Shape.turn,Nat.add_assoc,
      Nat.add_comm,Nat.add_left_comm] using!
      single (r.Y c) (xor i q) (m-1) z x y h sy (U ++ copies c.z Z₀) (s := s)
  have b : Act k (copies c.z Z₀ ++ (U ++ W)) (V ++ (U ++ W)) := by
    intro s
    simpa only [k,copies,V,Z₀,Z,X,ez,rootX,rootY,rootZ,Shape.turn,Shape.reflect,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using!
      single (r.Z c) (!(xor i q)) (m-1) y x z h sz (U ++ W) (s := s)
  refine ⟨[j,k],.step (a.reorder ?_ (List.Perm.refl _))
    (.step (b.reorder ?_ (List.Perm.refl _)) (.nil ?_)),by simp [receipt,j,k,em]⟩
  · change (U ++ copies c.y Y₀ ++ copies c.z Z₀).Perm _
    rw [← List.append_assoc]
    exact List.perm_append_comm.append_right _
  · apply List.perm_iff_count.mpr; intro u
    simp only [List.count_append]; omega
  · apply List.perm_iff_count.mpr; intro u
    simp only [V,U,W,X,Y,Z,roots,Rule.step,copies,combine_replicates,List.count_append,f]
    omega


def inc (i : Leg) (h x y z : ℕ) : ℕ × ℕ × ℕ :=
  match i with
  | .x => (x+h,y,z)
  | .y => (x,y+h,z)
  | .z => (x,y,z+h)

theorem one (i : Leg) (c : Counts) (hq : q.Valid) (sz : x+y+z+2 = 2*q.after) :
    let a := inc i (2*q.h) x y z
    ∃ jobs, Play jobs (roots c a.1 a.2.1 a.2.2) (roots (move q i c) x y z) ∧
      jobs.map receipt = tags q i c := by
  have pos := hq.1
  have p : 1 ≤ q.u-1 := by omega
  have e : (q.u-1)*(2*q.h) = x+y+z+2 := by rw [sz,Pair.after]; ring
  cases i with
  | x => exact apply_full (action q .x) c false false rfl rfl p e
  | y =>
    obtain ⟨jobs,h,f⟩ := apply_full (action q .y) c.turn false true rfl rfl
      (x:=y) (y:=x) (z:=z) (h:=2*q.h) p (by omega)
    exact ⟨jobs,h.reorder (swap c false x (y+2*q.h) z).symm
      (swap ((action q .y).step c.turn).turn false x y z).symm,f⟩
  | z =>
    let d := c.side true
    obtain ⟨jobs,h,f⟩ := apply_full (action q .z) d.turn true true rfl rfl
      (x:=z) (y:=x) (z:=y) (h:=2*q.h) p (by omega)
    let a := ((action q .z).step d.turn).turn
    exact ⟨jobs,h.reorder
      ((swap d true x (z+2*q.h) y).trans (offset c true x (z+2*q.h) y)).symm
      ((swap a true x z y).trans (offset (a.side true) true x z y)).symm,f⟩

def script (w : Choice) (s : ℕ) : List Pair → List Tag
  | [] => []
  | q::ps => script w s ps ++ tags q (w q) (counts w s ps)

theorem run (w : Choice) {l r : ℕ} {ps : List Pair} (path : Dyadic.Path ps l r)
    (sz : x+y+z+2 = 2*l) :
    ∃ X Y Z, X+Y+Z+2 = 2*r ∧ ∀ s, ∃ jobs, Play jobs (List.replicate s (rootX Y Z))
      (roots (counts w s ps) x y z) ∧ jobs.map receipt = script w s ps := by
  induction path generalizing x y z with
  | nil =>
    exact ⟨x,y,z,sz,fun s => ⟨[],.nil (by simp [roots,counts,copies]),rfl⟩⟩
  | @cons q ps _ hq path ih =>
    let a := inc (w q) (2*q.h) x y z
    have e : a.1+a.2.1+a.2.2+2 = 2*q.before := by
      have := (Dyadic.Pair.moves hq).1
      unfold a inc
      cases w q <;> simp only <;> omega
    obtain ⟨X,Y,Z,b,first⟩ := ih e
    refine ⟨X,Y,Z,b,fun s => ?_⟩
    obtain ⟨jobs,h,f⟩ := first s
    obtain ⟨last,g,k⟩ := one (w q) (counts w s ps) hq sz
    exact ⟨jobs++last,h.append g,by rw [List.map_append,f,k,script]⟩

end ThinMatmul.Aspect.Splits
