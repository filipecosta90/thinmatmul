import ThinMatmul.ClockJob
import ThinMatmul.RunClockGroups

/-! A pair of dyadic moves as four packed jobs. Each move has a local
frame in which X is decreased. At the second move interchange the
first two axes, and choose the global names of Y and Z once per pair. -/
namespace ThinMatmul.ClockPlan
open PackedBranch MultiState RunClock
open ThinMatmul.Dyadic (Pair)
open PackedHistory (Batch)
variable {s x y z m : Nat} {p : Pair} {c : Counts}

def view (i q : Bool) (u : Shape) :=
  let v := if q then u.reflect.turn.turn else u
  if i then v.reflect else v

def copies (n : Nat) (a : Shape) := List.replicate n a

def roots (c : Counts) (x y z : Nat) (f : Shape → Shape := id) :=
  copies c.x (f (rootX y z)) ++ copies c.y (f (rootY x z)) ++ copies c.z (f (rootZ x y))

def cert (j : Job) := (j.batch,j.p+1)

theorem apply_move (r : Rule) (c : Counts) (i q : Bool)
    (fy : r.heldY = if i then 1 else 2)
    (fz : r.heldZ = if q then 0 else if i then 2 else 1)
    {x y z m h : Nat} (hm : 1 ≤ m) (e : m*h = x+y+z+2) :
    ∃ jobs, Play jobs (roots c (x+h) y z (view i q)) (roots (r.step c) x y z (view i q)) ∧
      jobs.map cert = [(r.Y c,m),(r.Z c,m)] := by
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
    (.step (b.reorder ?_ (List.Perm.refl _)) (.nil ?_)),by simp [cert,j,k,em]⟩
  · change (U ++ copies c.y Y₀ ++ copies c.z Z₀).Perm _
    rw [← List.append_assoc]
    exact List.perm_append_comm.append_right _
  · apply List.perm_iff_count.mpr; intro u
    simp only [List.count_append]; omega
  · apply List.perm_iff_count.mpr; intro u
    simp only [V,U,W,X,Y,Z,roots,Rule.step,copies,combine_replicates,List.count_append,f]
    omega


theorem offset (c : Counts) (i : Bool) (x y z : Nat) :
    (roots (c.side i) x y z (view i false)).Perm
      (roots c x (if i then z else y) (if i then y else z)) := by
  cases i
  · exact List.Perm.refl _
  simp only [roots,Counts.side,view,ite_true,Bool.false_eq_true,ite_false,Shape.reflect,
    rootX,rootY,rootZ,id_eq,Nat.add_comm z y,List.append_assoc]
  exact List.perm_append_comm.append_left _

theorem swap (c : Counts) (i : Bool) (x y z : Nat) :
    (roots c.turn y x z (view i true)).Perm (roots c x y z (view i false)) := by
  simp only [roots,Counts.turn,view,ite_true,Bool.false_eq_true,ite_false,
    Shape.reflect,Shape.turn,rootX,rootY,rootZ,Nat.add_comm y x]
  exact List.perm_append_comm.append_right _

def tags (a : Config) (p : Pair) (c : Counts) :=
  let f := a.rule p false
  let g := a.rule p true
  let d := c.side (a.chooseZ p)
  let e := (f.step d).turn
  [(f.Y d,2*p.u-1),(f.Z d,2*p.u-1),(g.Y e,2*p.u-2),(g.Z e,2*p.u-2)]

theorem two (a : Config) (c : Counts) (hp : p.Valid) (hx : x+1 = p.after)
    (hy : y+z+1 = p.after) :
    ∃ jobs, Play jobs
      (roots c (x+p.h) (if a.chooseZ p then z else y+p.h) (if a.chooseZ p then y+p.h else z))
      (roots (a.advance p c) x (if a.chooseZ p then z else y) (if a.chooseZ p then y else z)) ∧
      jobs.map cert = tags a p c := by
  obtain ⟨e,f,g,h,k⟩ := Dyadic.Pair.moves hp
  rw [Nat.add_mul,Nat.one_mul] at f g
  let i := a.chooseZ p
  let d := c.side i
  let w := (a.rule p false).step d
  obtain ⟨l,L,fl⟩ := apply_move (a.rule p false) d i false rfl rfl
    (x := x) (y := y+p.h) (z := z) (m := 2*p.u-1) (h := p.h) (by omega) (by omega)
  obtain ⟨r,R,fr⟩ := apply_move (a.rule p true) w.turn i true rfl rfl
    (x := y) (y := x) (z := z) (m := 2*p.u-2) (h := p.h) (by omega) (by omega)
  have p₁ := offset c i (x+p.h) (y+p.h) z
  have p₂ := offset (a.advance p c) i x y z
  have inv : (a.advance p c).side i = ((a.rule p true).step w.turn).turn := by
    change (Counts.side _ i).side i = _
    cases i <;> rfl
  rw [inv] at p₂
  have last := (swap ((a.rule p true).step w.turn).turn i x y z).trans p₂
  refine ⟨l++r,(L.reorder p₁.symm (swap w i x (y+p.h) z)).append
    (R.reorder (List.Perm.refl _) last.symm),?_⟩
  rw [List.map_append,fl,fr]
  rfl


def script (a : Config) : List Pair → Counts → List (Batch × Nat)
  | [],_ => []
  | p::ps,c => tags a p c ++ script a ps (a.advance p c)

def finish (a : Config) (c : Counts) (ps : List Pair) :=
  ps.foldl (fun d p => a.advance p d) c

theorem scripts (a : Config) (ps r : List Pair) (c : Counts) :
    script a (ps++r) c = script a ps c ++ script a r (finish a c ps) := by
  induction ps generalizing c with
  | nil => rfl
  | cons p ps ih =>
    rw [List.cons_append,script,script,ih,List.append_assoc]
    rfl

theorem follow (a : Config) {ps : List Pair} {lo hi : Nat}
    (path : Dyadic.Path ps lo hi) (x y z : Nat) (hx : x+1 = lo) (hy : y+z+1 = lo) :
    ∃ X Y Z, X+1 = hi ∧ Y+Z+1 = hi ∧
      ∀ c, ∃ jobs, Play jobs (roots c X Y Z) (roots (finish a c ps.reverse) x y z) ∧
        jobs.map cert = script a ps.reverse c := by
  induction path generalizing x y z with
  | nil =>
    exact ⟨x,y,z,hx,hy,fun c => ⟨[],.nil (List.Perm.refl _),rfl⟩⟩
  | @cons p ps _ hp _ ih =>
    have e := (Dyadic.Pair.moves hp).1
    let Y := if a.chooseZ p then y else y+p.h
    let Z := if a.chooseZ p then z+p.h else z
    have sum : Y+Z+1 = p.before := by unfold Y Z; split <;> omega
    obtain ⟨X,Y',Z',u,v,run⟩ := ih (x+p.h) Y Z (by omega) sum
    refine ⟨X,Y',Z',u,v,?_⟩
    intro c
    obtain ⟨l,L,eq⟩ := run c
    let d := finish a c ps.reverse
    have step : ∃ r, Play r (roots d (x+p.h) Y Z) (roots (a.advance p d) x y z) ∧
        r.map cert = tags a p d := by
      cases b : a.chooseZ p
      · simpa [Y,Z,b] using two a d hp hx hy
      · simpa [Y,Z,b] using two a d hp hx (y := z) (z := y) (by omega)
    obtain ⟨r,R,f⟩ := step
    rw [List.reverse_cons]
    refine ⟨l++r,?_,?_⟩
    · simpa [finish,List.foldl_append,d] using L.append R
    · rw [List.map_append,eq,f,scripts,script,script,List.append_nil]

theorem initial (a : Config) {ps : List Pair} {hi : Nat} (path : Dyadic.Path ps 1 hi) :
    ∃ y z, y+z+1 = hi ∧ ∀ s, ∃ jobs B,
      Play jobs (List.replicate s (rootX y z)) B ∧
      (∀ b ∈ B, b.x = 1 ∧ b.y = 1 ∧ b.z = 1) ∧
      jobs.map cert = script a ps.reverse ⟨s,0,0⟩ := by
  obtain ⟨X,Y,Z,_,sz,h⟩ := follow a path 0 0 0 rfl rfl
  refine ⟨Y,Z,sz,fun s => ?_⟩
  obtain ⟨jobs,P,e⟩ := h ⟨s,0,0⟩
  have start : roots ⟨s,0,0⟩ X Y Z = List.replicate s (rootX Y Z) := by
    simp [roots,copies]
  rw [start] at P
  refine ⟨jobs,_,P,?_,e⟩
  intro b hb
  simp only [roots,copies,List.mem_append,List.mem_replicate,id_eq] at hb
  rcases hb with ((⟨_,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩) <;> exact ⟨rfl,rfl,rfl⟩

end ThinMatmul.ClockPlan
