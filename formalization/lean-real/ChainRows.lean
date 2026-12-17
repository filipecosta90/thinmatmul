import GroupLoaders

/-! Execute successive restrictions on the same registers. A position
has an independent reserved copy number and a scheduled coordinate.
Padding outside the active coordinates is never read as input. -/
namespace ThinMatmul.ChainRows
open IntegralAlgebra IntegralLayers WindowPower
open Panel (total through_total total_congr exchange)
open MultiTensor (delta)
noncomputable section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n d C P B H : ℕ} {hm : 0 < m} {S X Y Z : Type} {s : Schedule S}
  {xs : List X} {ys : List Y} {zs : List Z} {matrix : Bool}

abbrev Ports (H : ℕ) (xs : List X) (S : Type) := (Fin H × {x // x ∈ xs}) ↪ S

def place (xs : List X) (s : Schedule S) (nd : s.entries.Nodup)
    (fit : H*xs.length ≤ s.size) : Ports H xs S := by
  classical
  let us : Schedule {x // x ∈ xs} := ⟨xs.attach, fun _ => List.mem_attach ..⟩
  let q := (Schedule.fin H).pair us
  have le : q.size ≤ s.entries.length := by
    rw [Schedule.size_pair,Schedule.size_fin]
    simpa [us,Schedule.size, List.length_attach] using fit
  let p := Layer.Layout.ofSchedule q le
  exact ⟨fun z => s.entries.get (p.put z), fun x y e =>
    Option.some.inj ((p.read _).symm.trans ((congrArg p.get (nd.get_inj_iff.mp e)).trans (p.read _)))⟩

def atPort (p : Ports H xs S) (i : Fin H) (x : X) (h : x ∈ xs) : S := p (i,⟨x,h⟩)

def Acts (fs : StepList hm S P) (p : Ports H xs S) (q : Ports H ys S)
    (f : Y → X → K hm) : Prop :=
  ∀ (v : S → K hm) (a : Fin H → Y → K hm),
    (∀ i y hy, v (atPort q i y hy) = a i y) →
    ∀ i x hx, Layer.run (raw fs) v (atPort p i x hx) =
      total ys (fun y => a i y * f y x)

def multiply (ys : List Y) (f : Y → X → K hm) (g : Z → Y → K hm) :=
  fun z x => total ys (fun y => g z y * f y x)

theorem Acts.seq {p : Ports H xs S} {q : Ports H ys S} {r : Ports H zs S}
    {f : Y → X → K hm} {g : Z → Y → K hm} {fs gs : StepList hm S P}
    (h : Acts fs p q f) (j : Acts gs q r g) :
    Acts (gs ++ fs) p r (multiply ys f g) := by
  intro v a ha i x hx
  rw [show raw (gs ++ fs) = raw gs ++ raw fs from List.map_append,Layer.run_append]
  rw [h _ (fun u y => total zs (fun z => a u z * g z y)) (j v a ha) i x hx]
  unfold multiply
  refine Eq.trans ?_ ((exchange ys zs (fun y z => a i z * (g z y * f y x))).trans ?_)
  · apply total_congr
    intro y _
    rw [through_total _ _ (· * f y x) (fun u w => Lean.Grind.Semiring.right_distrib u w _)]
    exact total_congr _ (fun _ _ => Lean.Grind.Semiring.mul_assoc ..)
  · apply total_congr
    intro z _
    exact (through_total _ _ (a i z * ·) (Lean.Grind.Semiring.left_distrib _)).symm

structure Limit where
  steps : ℕ
  grade : ℕ
  power : ℕ

instance : Add Limit := ⟨fun a b => ⟨a.steps+b.steps,a.grade+b.grade,a.power+b.power⟩⟩

def wiring : Limit := ⟨1,1,0⟩

structure Program (hm : 0 < m) (n d C P B : ℕ) (s : Schedule S) (matrix : Bool)
    (w : Limit) where
  fs : StepList hm S P
  depth : fs.length ≤ w.steps
  power : exponent fs ≤ w.power
  bits : ∀ f ∈ cleared fs, EdgeBits m B f
  grade : matrix = true → ∃ g : Graded hm n d C P s, g.fs = fs ∧ budget g.bs ≤ w.grade

variable {u w : Limit}

def Program.seq (f : Program hm n d C P B s matrix u) (g : Program hm n d C P B s matrix w) :
    Program hm n d C P B s matrix (u+w) where
  fs := g.fs ++ f.fs
  depth := by
    rw [List.length_append,Nat.add_comm]
    exact Nat.add_le_add f.depth g.depth
  power := by
    rw [show exponent (g.fs ++ f.fs) = exponent g.fs + exponent f.fs by simp [exponent],
      Nat.add_comm]
    exact Nat.add_le_add f.power g.power
  bits := by
    intro a ha
    rw [show cleared (g.fs ++ f.fs) = cleared g.fs ++ cleared f.fs from List.map_append] at ha
    exact (List.mem_append.mp ha).elim (g.bits _) (f.bits _)
  grade := by
    intro yes
    obtain ⟨a,ha,sa⟩ := f.grade yes
    obtain ⟨b,hb,sb⟩ := g.grade yes
    exact ⟨b.append a,congrArg₂ List.append hb ha,by rw [Graded.cost,Nat.add_comm]; exact Nat.add_le_add sa sb⟩

def Program.wire (hm : 0 < m) (n d C P B : ℕ) (s : Schedule S) (matrix : Bool)
    (l : S → Option S) : Program hm n d C P B s matrix wiring :=
  let g := Graded.wire hm n d C P s l
  ⟨g.fs,le_rfl,le_rfl,Graded.wire_small _,fun _ => ⟨g,rfl,le_rfl⟩⟩

def Realizes (n d C P B : ℕ) (s : Schedule S) (matrix : Bool) (w : Limit)
    (p : Ports H xs S) (q : Ports H ys S) (f : Y → X → K hm) : Prop :=
  ∃ code : Program hm n d C P B s matrix w, Acts code.fs p q f

theorem Realizes.seq {p : Ports H xs S} {q : Ports H ys S} {r : Ports H zs S}
    {f : Y → X → K hm} {g : Z → Y → K hm}
    (h : Realizes n d C P B s matrix u p q f)
    (j : Realizes n d C P B s matrix w q r g) :
    Realizes n d C P B s matrix (u+w) p r (multiply ys f g) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := j
  exact ⟨a.seq b,ha.seq hb⟩

def locate (p : X ↪ S) (s : S) : Option X := by
  classical
  exact if h : ∃ x, p x = s then some h.choose else none

theorem locate_at (p : X ↪ S) (x : X) : locate p (p x) = some x := by
  classical
  have e : ∃ i, p i = p x := ⟨_,rfl⟩
  rw [locate,dite_eq_left e,p.injective e.choose_spec]

theorem locate_some (p : X ↪ S) (i : S) (x : X) (h : locate p i = some x) :
    p x = i := by
  classical
  unfold locate at h
  split at h
  · rename_i e
    exact (Option.some.inj h) ▸ e.choose_spec
  · contradiction


theorem route [DecidableEq X] (s : Schedule S) (p : Ports H xs S) (q : Ports H ys S)
    (nd : ys.Nodup) (f : Y → X) (inj : Function.Injective f) :
    Realizes n d C P B s matrix wiring p q (fun y x => (delta (f y) x : K hm)) := by
  classical
  let find : X → Option {y // y ∈ ys} := fun x =>
    if e : ∃ y : {z // z ∈ ys}, f y.1 = x then some e.choose else none
  let l := fun z => (locate p z).bind fun u => (find u.2.1).map fun y => q (u.1,y)
  refine ⟨Program.wire hm n d C P B s matrix l,?_⟩
  intro v a hv i x hx
  change Layer.run (raw (Graded.wire hm n d C P s l).fs) v (atPort p i x hx) = _
  rw [Graded.wire_eval]
  simp only [l,atPort,locate_at,Option.bind_some,find]
  split
  · rename_i h
    have e := h.choose_spec
    change v (atPort q i h.choose.1 h.choose.2) = _
    rw [hv]
    refine Eq.trans (MultiTerminal.reverse_pick ys nd h.choose.1 h.choose.2 (a i)).symm ?_
    apply total_congr
    intro y _
    have iff : f y = x ↔ y = h.choose.1 := ⟨fun d => inj (d.trans e.symm),fun d => (congrArg f d).trans e⟩
    simp only [delta,iff]
  · rename_i h
    refine Eq.trans (Panel.total_zero ys).symm ?_
    apply total_congr
    intro y hy
    have miss : f y ≠ x := fun e => h ⟨⟨y,hy⟩,e⟩
    simp only [delta,ite_eq_right miss,Lean.Grind.Semiring.mul_zero]

/-- The input data can be supported on just one reserved copy. -/
theorem Acts.onCopy [DecidableEq Y]
    {p : Ports H xs S} {q : Ports H ys S} {f : Y → X → K hm} {fs : StepList hm S P}
    (h : Acts fs p q f) (nd : ys.Nodup) (v : S → K hm) (j : Fin H) (y : Y) (hy : y ∈ ys)
    (hv : ∀ i z hz, v (atPort q i z hz) = if j = i then delta y z else 0) :
    ∀ i x hx, Layer.run (raw fs) v (atPort p i x hx) = if j = i then f y x else 0 := by
  intro i x hx
  rw [h v (fun i z => if j = i then delta y z else 0) hv i x hx]
  by_cases e : j = i
  · simp only [e,ite_true]
    exact MultiTensor.pick ys nd y hy _
  · simp only [ite_eq_right e,Lean.Grind.Semiring.zero_mul,Panel.total_zero]

theorem Realizes.weaken {p : Ports H xs S} {q : Ports H ys S} {f : Y → X → K hm}
    (h : Realizes n d C P B s matrix u p q f)
    (t : u.steps ≤ w.steps) (g : u.grade ≤ w.grade) (b : u.power ≤ w.power) :
    Realizes n d C P B s matrix w p q f := by
  obtain ⟨a,ha⟩ := h
  refine ⟨⟨a.fs,a.depth.trans t,a.power.trans b,a.bits,?_⟩,ha⟩
  intro e
  obtain ⟨x,hx,hg⟩ := a.grade e
  exact ⟨x,hx,hg.trans g⟩

theorem Realizes.relax {p : Ports H xs S} {q : Ports H ys S} {f : Y → X → K hm}
    (h : Realizes n d C P B s true w p q f) :
    Realizes n d C P B s matrix w p q f := by
  obtain ⟨code,run⟩ := h
  exact ⟨⟨code.fs,code.depth,code.power,code.bits,fun _ => code.grade rfl⟩,run⟩

/-- The same register schedule is reused at every boundary. -/
structure Arrays (K : Type) where
  X : Type
  Y : Type
  Z : Type
  sx : Schedule X
  sy : Schedule Y
  sz : Schedule Z
  dx : sx.entries.Nodup
  dy : sy.entries.Nodup
  dz : sz.entries.Nodup
  h : ℕ
  track : Bool := true

namespace Arrays
open MultiTensor (Tensor Restriction)
variable {A D E : Tensor (K hm)} (r : Arrays (K hm))

structure Placed (A : Tensor (K hm)) where
  x : Ports r.h A.xs r.X
  y : Ports r.h A.ys r.Y
  z : Ports r.h A.zs r.Z

def fits (A : Tensor (K hm)) :=
  r.h * A.xs.length ≤ r.sx.size ∧ r.h * A.ys.length ≤ r.sy.size ∧ r.h * A.zs.length ≤ r.sz.size

def positions (A : Tensor (K hm)) (fit : r.fits A) : r.Placed A :=
  ⟨place A.xs _ r.dx fit.1,place A.ys _ r.dy fit.2.1,place A.zs _ r.dz fit.2.2⟩

variable {r} {Q : ℕ} {a : r.Placed A} {b : r.Placed D} {c : r.Placed E}

structure Computes (n d C P Q B : ℕ) (w : Limit) (a : r.Placed A) (b : r.Placed D)
    (f : Restriction A D) : Prop where
  x : Realizes n d C P B r.sx r.track w a.x b.x f.maps.left
  y : Realizes n d C Q B r.sy false w a.y b.y f.maps.right
  z : Realizes n d C Q B r.sz false w a.z b.z f.maps.out

theorem Computes.seq {f : Restriction A D} {g : Restriction D E}
    (x : Computes n d C P Q B u a b f) (y : Computes n d C P Q B w b c g) :
    Computes n d C P Q B (u+w) a c (f.thenDo g) :=
  ⟨x.x.seq y.x,x.y.seq y.y,x.z.seq y.z⟩

theorem Computes.weaken {f : Restriction A D}
    (h : Computes n d C P Q B u a b f) (t : u.steps ≤ w.steps) (g : u.grade ≤ w.grade)
    (bnd : u.power ≤ w.power) : Computes n d C P Q B w a b f :=
  ⟨h.x.weaken t g bnd,h.y.weaken t g bnd,h.z.weaken t g bnd⟩

theorem identity [DecidableEq A.X] [DecidableEq A.Y] [DecidableEq A.Z]
    (nd : A.Distinct) (i j : r.Placed A) :
    Computes n d C P Q B wiring i j (Restriction.pass nd) :=
  ⟨route _ _ _ nd.1 id Function.injective_id,route _ _ _ nd.2.1 id Function.injective_id,
    route _ _ _ nd.2.2 id Function.injective_id⟩

end Arrays
end
end ThinMatmul.ChainRows

