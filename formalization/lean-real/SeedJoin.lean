import SeedAct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
namespace ThinMatmul.ChainRows
open IntegralAlgebra (K Graded)
open MultiTensor (Tensor Restriction delta mem_pair member)
open PackedDigit (cross cross_length)
open Panel (total total_congr)
open IntegralLayers (raw)
variable {m H n d C P Q B hX : ℕ} {hm : 0 < m} {S X Y U Z : Type}
  {xs : List X} {ys : List Y} {us : List U} {zs : List Z} {s : Schedule S}
  {matrix : Bool} {w u : Limit}
def put [DecidableEq X] (xs : List X) (s : Schedule S) (nd : s.entries.Nodup)
    (fit : H*xs.length ≤ s.size) : Ports H xs S := by
  let us : Schedule {x // x ∈ xs} := ⟨xs.attach, fun _ => List.mem_attach ..⟩
  let q := (Schedule.fin H).pair us
  have le : q.size ≤ s.entries.length := by
    rw [Schedule.size_pair,Schedule.size_fin]
    simpa [us,Schedule.size, List.length_attach] using fit
  let p := Layer.Layout.ofSchedule q le
  exact ⟨fun z => s.entries.get (p.put z), fun x y e =>
    Option.some.inj ((p.read _).symm.trans ((congrArg p.get (nd.get_inj_iff.mp e)).trans (p.read _)))⟩

def send [DecidableEq S] [DecidableEq X] (s : Schedule S) (p : Ports H xs S) (q : Ports H ys S)
    (nd : ys.Nodup) (f : Y → X) (inj : Function.Injective f) :
    Executes n d C P B s matrix wiring p q (fun y x => (delta (f y) x : K hm)) := by
  let ks : Schedule (Fin H × {x // x ∈ xs}) :=
    (Schedule.fin H).pair ⟨xs.attach,fun _ => List.mem_attach ..⟩
  let js : Schedule {y // y ∈ ys} := ⟨ys.attach,fun _ => List.mem_attach ..⟩
  let e : {y // y ∈ ys} ↪ X := ⟨fun y => f y.1,fun _ _ h => Subtype.ext (inj h)⟩
  let l := fun z => (Ribbon.find ks p z).bind fun u => (Ribbon.find js e u.2.1).map fun y => q (u.1,y)
  refine ⟨Ribbon.wire hm P l,Ribbon.wire_rated _,?_⟩
  intro v a hv i x hx
  change Layer.run (raw (Graded.wire hm n d C P s l).fs) v (atPort p i x hx) = _
  rw [Graded.wire_eval]
  simp only [l,atPort,Ribbon.find_eq,locate_at,Option.bind_some]
  classical
  unfold locate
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

def repeatOn [DecidableEq U] (nd : us.Nodup)
    {p : Ports H (cross xs us) S} {q : Ports H (cross ys us) S} {f : Y → X → K hm}
    (h : Executes n d C P B s matrix w (expand nd p) (expand nd q) f) :
    Executes n d C P B s matrix w p q
      (fun y x => f y.1 x.1 * delta y.2 x.2) := by
  obtain ⟨g,pr,ok⟩ := h
  refine ⟨g,pr,?_⟩
  intro v a hv i x hx
  let b := fun j : Fin (H*us.length) =>
    let z : Fin H × Fin us.length := finProdFinEquiv.symm j
    fun y => a z.1 (y,us.get z.2)
  have hb : ∀ j y hy, v (atPort (expand nd q) j y hy) = b j y := by
    intro j y hy
    obtain ⟨⟨k,t⟩,rfl⟩ := finProdFinEquiv.surjective j
    rw [expand_at,hv]
    simp only [b,Equiv.symm_apply_apply]
  obtain ⟨x,u⟩ := x
  obtain ⟨hx,hu⟩ := member hx
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hu
  rw [← expand_at nd p i j x hx,ok _ b hb]
  simp only [b,Equiv.symm_apply_apply]
  refine Eq.trans ?_ (MultiTensor.pair_sum _ _ _).symm
  apply total_congr
  intro y _
  refine (MultiTerminal.reverse_pick us nd _ (List.get_mem _ j)
    (fun u => a i (y,u) * f y x)).symm.trans ?_
  exact total_congr _ (fun _ _ => Lean.Grind.Semiring.mul_assoc ..)


namespace Arrays
variable {r : Arrays (K hm)} {A D T : Tensor (K hm)} {a : r.Placed A} {b : r.Placed D}
  {c : r.Placed T}

def allocate (r : Arrays (K hm)) (A : Tensor (K hm)) [DecidableEq A.X] [DecidableEq A.Y]
    [DecidableEq A.Z] (fit : r.fits A) : r.Placed A :=
  ⟨put A.xs _ r.dx fit.1,put A.ys _ r.dy fit.2.1,put A.zs _ r.dz fit.2.2⟩

structure Triple (r : Arrays (K hm)) (P Q : ℕ) where
  x : Ribbon hm r.X P
  y : Ribbon hm r.Y Q
  z : Ribbon hm r.Z Q

def Triple.seq (x y : Triple r P Q) : Triple r P Q :=
  ⟨x.x.seq y.x,x.y.seq y.y,x.z.seq y.z⟩

structure Runs (t : Triple r P Q) (n d C B : ℕ) (w : Limit) (a : r.Placed A)
    (b : r.Placed D) (f : Restriction A D) : Prop where
  x : t.x.Rated n d C B r.sx r.track w ∧ Acts t.x.fs a.x b.x f.maps.left
  y : t.y.Rated n d C B r.sy false w ∧ Acts t.y.fs a.y b.y f.maps.right
  z : t.z.Rated n d C B r.sz false w ∧ Acts t.z.fs a.z b.z f.maps.out

theorem Runs.seq {f : Restriction A D} {g : Restriction D T} {x y : Triple r P Q}
    (a1 : Runs x n d C B u a b f) (a2 : Runs y n d C B w b c g) :
    Runs (x.seq y) n d C B (u+w) a c (f.thenDo g) :=
  ⟨⟨a1.x.1.seq a2.x.1,a1.x.2.seq a2.x.2⟩,
    ⟨a1.y.1.seq a2.y.1,a1.y.2.seq a2.y.2⟩,
    ⟨a1.z.1.seq a2.z.1,a1.z.2.seq a2.z.2⟩⟩

end Arrays
end ThinMatmul.ChainRows
