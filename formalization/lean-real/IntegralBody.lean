import ThinMatmul.PackedFourierReserve
import ThinMatmul.MultiRepeat

/-!
# The entries of a packed group

For an allocated copy and a returned row, exactly one history survives.
Its contribution is the product of the branch map, the residue mask
and the three column transforms. The reservation may exceed the order
of the transforms. Extra evaluation wires give zero.
-/
namespace ThinMatmul.IntegralAlgebra.Body
open Lean.Grind MultiTensor PackedRestriction PackedFourier
open PackedHistory (History Batch Policy all mem_all all_nd empty)
open PackedDigit (cross cross_nodup)
open PackedReserve (Within embed wires_all)
open ScanCircuit (sumOn)
open MultiTerminal (reverse_pick)

universe u
variable {K : Type u} [CommRing K] {d B : Nat} {l : List Batch}
  {T C : Tensor K} {R : Type} [DecidableEq R] {A L P U : Dimensions}
noncomputable section
open Classical

private theorem embedded (cap : Within d P U) (t : Wire P d) (f : Wire P d → K) :
    sumOn (wires P d) (fun v => f v * delta (embed cap v) (embed cap t)) = f t := by
  simp only [PackedReserve.embed_delta]
  exact reverse_pick _ (wires_nd ..) t (wires_all ..) f

theorem columnX (q : Table K P d) (room : Within d (plus A L) P) (cap : Within d P U)
    (t : Wire P d) (v : Slot) :
    (gridOn A L q room cap).formula.maps.left v (embed cap t) = q.atX v t :=
  embedded cap t (q.atX v)

theorem columnY (q : Table K P d) (room : Within d (plus A L) P) (cap : Within d P U)
    (t : Wire P d) (v : Slot) :
    (gridOn A L q room cap).formula.maps.right v (embed cap t) = q.atY v t :=
  embedded cap t (q.atY v)

theorem columnZ (q : Table K P d) (room : Within d (plus A L) P) (cap : Within d P U)
    (t : Wire P d) (v : Slot) :
    (gridOn A L q room cap).formula.maps.out v (embed cap t) = q.atZ v t :=
  embedded cap t (q.atZ v)

def mask (B : Nat) (a : Fin 3) (h : History l) (u : Dot) (j : Tag l) : K :=
  mark B a (place B h a u) empty h j

private theorem splitRow {I : Type} [DecidableEq I] (xs : List I) (nd : xs.Nodup)
    (hb : 4 ≤ B) (enough : Wide B l d) (a : Fin 3) (u : Dot) (hu : u ∈ returning d L a)
    (h : History l) (f : History l → I → K)
    (x : I) (hx : x ∈ xs) (j : Tag l) (hj : j ∈ tags B l)
    (t : Wire U d) (g : Slot → Wire U d → K) :
    sumOn (cross xs (cross (tags B l) (positions d (sizes B l) L a))) (fun p =>
      (sumOn (all l) fun i => delta h i * (f i p.1 * insertRow B a i u p.2)) *
      (delta p.1 x * sumOn (cross (tags B l) (wires U d))
        (fun v => (delta p.2.1 v.1 * g p.2.2 v.2) * delta v (j,t)))) =
      f h x * mask B a h u j * g (place B h a u) t := by
  let y := place B h a u
  have hy := place_mem hb enough h a u hu
  refine Eq.trans ?_ (reverse_pick xs nd x hx
    (fun z => f h z * mask B a h u j * g y t))
  rw [pair_sum]
  apply congr_sum
  intro z _
  refine Eq.trans ?_ (reverse_pick (tags B l) (tags_nd ..) j hj
    (fun k => f h z * mask B a h u k * g y t * delta z x))
  rw [pair_sum]
  apply congr_sum
  intro k _
  refine Eq.trans ?_ (pick _ (positions_nd ..) y hy
    (fun v => f h z * mask B a h u k * g v t * delta z x * delta k j))
  apply congr_sum
  intro v _
  rw [pick _ (all_nd l) h (mem_all h) (fun i => f i z * insertRow B a i u (k,v)),
    reverse_pick _ (cross_nodup (tags_nd ..) (wires_nd ..)) (j,t)
      (mem_pair hj (wires_all ..)) (fun w => delta k w.1 * g v w.2)]
  unfold mask insertRow y
  grind


section Tree
variable (G : Tree l T C) (policy : Policy R l) (hb : 4 ≤ B)
  (enough : Wide B l d) (small : ∀ b ∈ l, b.s ≤ B) (nd : T.Distinct)
  (q : Table K P d) (room : Within d (plus (sizes B l) L) P) (cap : Within d P U)
include hb enough small nd

theorem rowX (h : History l) (c : C.X) (u : Dot) (hu : u ∈ returning d L 0)
    (x : T.X) (hx : x ∈ T.xs) (j : Tag l) (hj : j ∈ tags B l) (t : Wire U d) :
    (G.byRank policy hb enough small L nd (auxOn B l L q room cap)).maps.left
      (h,c,u) (x,j,t) =
    (G.run h).maps.left c x * mask B 0 h u j *
      (gridOn (sizes B l) L q room cap).formula.maps.left (place B h 0 u) t :=
  splitRow _ nd.1 hb enough 0 u hu h (fun i => (G.run i).maps.left c)
    x hx j hj t (gridOn (sizes B l) L q room cap).formula.maps.left

theorem rowY (h : History l) (c : C.Y) (u : Dot) (hu : u ∈ returning d L 1)
    (x : T.Y) (hx : x ∈ T.ys) (j : Tag l) (hj : j ∈ tags B l) (t : Wire U d) :
    (G.byRank policy hb enough small L nd (auxOn B l L q room cap)).maps.right
      (h,c,u) (x,j,t) =
    (G.run h).maps.right c x * mask B 1 h u j *
      (gridOn (sizes B l) L q room cap).formula.maps.right (place B h 1 u) t :=
  splitRow _ nd.2.1 hb enough 1 u hu h (fun i => (G.run i).maps.right c)
    x hx j hj t (gridOn (sizes B l) L q room cap).formula.maps.right

theorem rowZ (h : History l) (c : C.Z) (u : Dot) (hu : u ∈ returning d L 2)
    (x : T.Z) (hx : x ∈ T.zs) (j : Tag l) (hj : j ∈ tags B l) (t : Wire U d) :
    (G.byRank policy hb enough small L nd (auxOn B l L q room cap)).maps.out
      (h,c,u) (x,j,t) =
    (G.run h).maps.out c x * mask B 2 h u j *
      (gridOn (sizes B l) L q room cap).formula.maps.out (place B h 2 u) t :=
  splitRow _ nd.2.2 hb enough 2 u hu h (fun i => (G.run i).maps.out c)
    x hx j hj t (gridOn (sizes B l) L q room cap).formula.maps.out

end Tree

open PackedBranch (config Job Group Shapes Dots times volume batches finalDots
    allocate label_eq unpack_mem returned_nd returnedTensor)
open MultiState (schedule schedule_nd Coord Config Shape)
variable {I s H : Nat} {bs : List (List Job)} {V : Dots} {F G : Shapes s}

theorem allocated {J : Type} [DecidableEq J] {a b : Nat}
    {D : DecidableEq (Coord I a b s)}
    (l : List J) (nd : l.Nodup) (f : Fin s → Nat)
    (x : Coord (I/l.length) a b s) (hx : x ∈ schedule _ _ _ f)
    (t : J) (ht : t ∈ l)
    (w : Coord (I/l.length) a b s × J → K) :
    sumOn (cross (schedule (I/l.length) a b f) l)
      (fun v => w v * @delta _ K _ D (allocate I l v) (allocate I l (x,t))) = w (x,t) := by
  refine Eq.trans ?_ (reverse_pick _ (cross_nodup (schedule_nd ..) nd)
    (x,t) (mem_pair hx ht) w)
  apply congr_sum
  intro v hv
  have e : allocate I l v = allocate I l (x,t) ↔ v = (x,t) := by
    simp only [allocate,Prod.ext_iff,label_eq _ _ _ _ _ _ (member hv).2 ht]
    grind
  simp only [delta,e]

section Group
variable (g : Group s H bs V F G) (pos : 0 < H) (hb : 4 ≤ B)
  (enough : Wide B (batches bs) d) (small : ∀ b ∈ batches bs, b.s ≤ B)
  (r : MultiTensor.Rank (auxiliary K B d (batches bs) L)) (reader : Group.Reader K)

theorem routeX
    (c : (config (I/r.terms*(all (batches bs)).length)
      (times (finalDots H bs V) (volume d L)) G).X)
    (hc : c ∈ schedule _ _ _ (Shape.x ∘ G))
    (x : (config (I/r.terms) V F).X) (hx : x ∈ schedule _ _ _ (Shape.x ∘ F))
    (t : r.Wire) (ht : t ∈ r.wires) :
    letI := r.eq
    (g.byRank I pos hb enough small r reader).maps.left c (allocate I r.wires (x,t)) =
      ((g.read K reader (I/r.terms) pos).byRank g.policy hb enough small L
        (Config.distinct _) r).maps.left
        (PackedBranch.unpack (batches bs) (box (L 2) d) (box (L 1) d) c) (x,t) := by
  letI := r.eq
  let m := (g.read K reader (I/r.terms) pos).byRank g.policy hb enough small L
    (Config.distinct _) r
  let y := PackedBranch.unpack (batches bs) (box (L 2) d) (box (L 1) d) c
  let w := (PackedBranch.reserveCopies K I V F r.wires).thenDo m
  refine Eq.trans (pick _ (returned_nd K (batches bs) (I/r.terms) (finalDots H bs V)
    G d L).1 y (unpack_mem _ _ _ _ c hc)
    (fun z => w.maps.left z (allocate I r.wires (x,t)))) ?_
  exact allocated (I:=I) (D:=fun a b => Classical.propDecidable (a = b))
    r.wires r.distinct _ x hx t ht (m.maps.left y)

theorem routeY
    (c : (config (I/r.terms*(all (batches bs)).length)
      (times (finalDots H bs V) (volume d L)) G).Y)
    (hc : c ∈ schedule _ _ _ (Shape.y ∘ G))
    (x : (config (I/r.terms) V F).Y) (hx : x ∈ schedule _ _ _ (Shape.y ∘ F))
    (t : r.Wire) (ht : t ∈ r.wires) :
    letI := r.eq
    (g.byRank I pos hb enough small r reader).maps.right c (allocate I r.wires (x,t)) =
      ((g.read K reader (I/r.terms) pos).byRank g.policy hb enough small L
        (Config.distinct _) r).maps.right
        (PackedBranch.unpack (batches bs) (box (L 0) d) (box (L 2) d) c) (x,t) := by
  letI := r.eq
  let m := (g.read K reader (I/r.terms) pos).byRank g.policy hb enough small L
    (Config.distinct _) r
  let y := PackedBranch.unpack (batches bs) (box (L 0) d) (box (L 2) d) c
  let w := (PackedBranch.reserveCopies K I V F r.wires).thenDo m
  refine Eq.trans (pick _ (returned_nd K (batches bs) (I/r.terms) (finalDots H bs V)
    G d L).2.1 y (unpack_mem _ _ _ _ c hc)
    (fun z => w.maps.right z (allocate I r.wires (x,t)))) ?_
  exact allocated (I:=I) (D:=fun a b => Classical.propDecidable (a = b))
    r.wires r.distinct _ x hx t ht (m.maps.right y)

theorem routeZ
    (c : (config (I/r.terms*(all (batches bs)).length)
      (times (finalDots H bs V) (volume d L)) G).Z)
    (hc : c ∈ schedule _ _ _ (Shape.z ∘ G))
    (x : (config (I/r.terms) V F).Z) (hx : x ∈ schedule _ _ _ (Shape.z ∘ F))
    (t : r.Wire) (ht : t ∈ r.wires) :
    letI := r.eq
    (g.byRank I pos hb enough small r reader).maps.out c (allocate I r.wires (x,t)) =
      ((g.read K reader (I/r.terms) pos).byRank g.policy hb enough small L
        (Config.distinct _) r).maps.out
        (PackedBranch.unpack (batches bs) (box (L 1) d) (box (L 0) d) c) (x,t) := by
  letI := r.eq
  let m := (g.read K reader (I/r.terms) pos).byRank g.policy hb enough small L
    (Config.distinct _) r
  let y := PackedBranch.unpack (batches bs) (box (L 1) d) (box (L 0) d) c
  let w := (PackedBranch.reserveCopies K I V F r.wires).thenDo m
  refine Eq.trans (pick _ (returned_nd K (batches bs) (I/r.terms) (finalDots H bs V)
    G d L).2.2 y (unpack_mem _ _ _ _ c hc)
    (fun z => w.maps.out z (allocate I r.wires (x,t)))) ?_
  exact allocated (I:=I) (D:=fun a b => Classical.propDecidable (a = b))
    r.wires r.distinct _ x hx t ht (m.maps.out y)

variable (q : Table K P d) (room : Within d (plus (sizes B (batches bs)) L) P)
  (cap : Within d P U)

def wiresOf (B : Nat) (l : List Batch) (U : Dimensions) (d : Nat) :=
  cross (tags B l) (wires U d)

theorem physicalX
    (c : (config (I/(wiresOf B (batches bs) U d).length*(all (batches bs)).length)
      (times (finalDots H bs V) (volume d L)) G).X)
    (hc : c ∈ schedule _ _ _ (Shape.x ∘ G))
    (x : (config (I/(wiresOf B (batches bs) U d).length) V F).X)
    (hx : x ∈ schedule _ _ _ (Shape.x ∘ F))
    (j : Tag (batches bs)) (hj : j ∈ tags B (batches bs)) (t : Wire P d) :
    let y := PackedBranch.unpack (batches bs) (box (L 2) d) (box (L 1) d) c
    let I' := I/(wiresOf B (batches bs) U d).length
    (g.byRank I pos hb enough small (auxOn B (batches bs) L q room cap) reader).maps.left
      c (allocate I (wiresOf B (batches bs) U d) (x,j,embed cap t)) =
      ((g.read K reader I' pos).run y.1).maps.left y.2.1 x *
        mask B 0 y.1 y.2.2 j * q.atX (place B y.1 0 y.2.2) t := by
  let y := PackedBranch.unpack (batches bs) (box (L 2) d) (box (L 1) d) c
  have hy : y.2.2 ∈ returning d L 0 := (member (member (unpack_mem _ _ _ _ c hc)).2).2
  refine Eq.trans (routeX (I:=I) g pos hb enough small (auxOn B (batches bs) L q room cap)
    reader c hc x hx (j,embed cap t) (mem_pair hj (wires_all ..))) ?_
  refine Eq.trans (rowX
    (g.read K reader (I/(wiresOf B (batches bs) U d).length) pos)
    g.policy hb enough small (Config.distinct _) q room cap
    y.1 y.2.1 y.2.2 hy x hx j hj (embed cap t)) ?_
  exact congrArg (_ * ·) (columnX q room cap t _)

theorem physicalY
    (c : (config (I/(wiresOf B (batches bs) U d).length*(all (batches bs)).length)
      (times (finalDots H bs V) (volume d L)) G).Y)
    (hc : c ∈ schedule _ _ _ (Shape.y ∘ G))
    (x : (config (I/(wiresOf B (batches bs) U d).length) V F).Y)
    (hx : x ∈ schedule _ _ _ (Shape.y ∘ F))
    (j : Tag (batches bs)) (hj : j ∈ tags B (batches bs)) (t : Wire P d) :
    let y := PackedBranch.unpack (batches bs) (box (L 0) d) (box (L 2) d) c
    let I' := I/(wiresOf B (batches bs) U d).length
    (g.byRank I pos hb enough small (auxOn B (batches bs) L q room cap) reader).maps.right
      c (allocate I (wiresOf B (batches bs) U d) (x,j,embed cap t)) =
      ((g.read K reader I' pos).run y.1).maps.right y.2.1 x *
        mask B 1 y.1 y.2.2 j * q.atY (place B y.1 1 y.2.2) t := by
  let y := PackedBranch.unpack (batches bs) (box (L 0) d) (box (L 2) d) c
  have hy : y.2.2 ∈ returning d L 1 := (member (member (unpack_mem _ _ _ _ c hc)).2).2
  refine Eq.trans (routeY (I:=I) g pos hb enough small (auxOn B (batches bs) L q room cap)
    reader c hc x hx (j,embed cap t) (mem_pair hj (wires_all ..))) ?_
  refine Eq.trans (rowY
    (g.read K reader (I/(wiresOf B (batches bs) U d).length) pos)
    g.policy hb enough small (Config.distinct _) q room cap
    y.1 y.2.1 y.2.2 hy x hx j hj (embed cap t)) ?_
  exact congrArg (_ * ·) (columnY q room cap t _)

theorem physicalZ
    (c : (config (I/(wiresOf B (batches bs) U d).length*(all (batches bs)).length)
      (times (finalDots H bs V) (volume d L)) G).Z)
    (hc : c ∈ schedule _ _ _ (Shape.z ∘ G))
    (x : (config (I/(wiresOf B (batches bs) U d).length) V F).Z)
    (hx : x ∈ schedule _ _ _ (Shape.z ∘ F))
    (j : Tag (batches bs)) (hj : j ∈ tags B (batches bs)) (t : Wire P d) :
    let y := PackedBranch.unpack (batches bs) (box (L 1) d) (box (L 0) d) c
    let I' := I/(wiresOf B (batches bs) U d).length
    (g.byRank I pos hb enough small (auxOn B (batches bs) L q room cap) reader).maps.out
      c (allocate I (wiresOf B (batches bs) U d) (x,j,embed cap t)) =
      ((g.read K reader I' pos).run y.1).maps.out y.2.1 x *
        mask B 2 y.1 y.2.2 j * q.atZ (place B y.1 2 y.2.2) t := by
  let y := PackedBranch.unpack (batches bs) (box (L 1) d) (box (L 0) d) c
  have hy : y.2.2 ∈ returning d L 2 := (member (member (unpack_mem _ _ _ _ c hc)).2).2
  refine Eq.trans (routeZ (I:=I) g pos hb enough small (auxOn B (batches bs) L q room cap)
    reader c hc x hx (j,embed cap t) (mem_pair hj (wires_all ..))) ?_
  refine Eq.trans (rowZ
    (g.read K reader (I/(wiresOf B (batches bs) U d).length) pos)
    g.policy hb enough small (Config.distinct _) q room cap
    y.1 y.2.1 y.2.2 hy x hx j hj (embed cap t)) ?_
  exact congrArg (_ * ·) (columnZ q room cap t _)

theorem outsideX
    (c : (config (I/(wiresOf B (batches bs) U d).length*(all (batches bs)).length)
      (times (finalDots H bs V) (volume d L)) G).X)
    (hc : c ∈ schedule _ _ _ (Shape.x ∘ G))
    (x : (config I V F).X)
    (outside : ∀ y ∈ schedule (I/(wiresOf B (batches bs) U d).length) (V 2) (V 1) (Shape.x ∘ F),
      ∀ j ∈ tags B (batches bs), ∀ t : Wire P d,
        allocate I (wiresOf B (batches bs) U d) (y,j,embed cap t) ≠ x) :
    (g.byRank I pos hb enough small (auxOn B (batches bs) L q room cap) reader).maps.left c x = 0 := by
  let rs := wiresOf B (batches bs) U d
  let ys := schedule (I/rs.length) (V 2) (V 1) (Shape.x ∘ F)
  by_cases inactive : ∀ p ∈ cross ys rs, allocate I rs p ≠ x
  · apply vanish
    intro _ _
    refine (congrArg (_ * ·) ?_).trans (Semiring.mul_zero _)
    apply vanish
    intro p hp
    exact (congrArg (_ * ·) (ite_eq_right (inactive p hp))).trans (Semiring.mul_zero _)
  obtain ⟨⟨x',j,z⟩,hp,e⟩ := not_forall.mp inactive |>.imp fun p h =>
    show p ∈ cross ys rs ∧ allocate I rs p = x from
      ⟨Classical.byContradiction fun ne => h fun hp => (ne hp).elim,
        Classical.byContradiction fun ne => h fun _ => ne⟩
  subst x
  let x := x'
  have hx := (member hp).1
  have hj := (member (member hp).2).1
  have hz : ∀ t, embed cap t ≠ z := by
    intro t e
    exact outside x hx j hj t (by rw [e])
  let y := PackedBranch.unpack (batches bs) (box (L 2) d) (box (L 1) d) c
  have hy : y.2.2 ∈ returning d L 0 := (member (member (unpack_mem _ _ _ _ c hc)).2).2
  refine Eq.trans (routeX (I:=I) g pos hb enough small (auxOn B (batches bs) L q room cap)
    reader c hc x hx (j,z) (mem_pair hj (wires_all ..))) ?_
  refine Eq.trans (rowX
    (g.read K reader (I/(wiresOf B (batches bs) U d).length) pos)
    g.policy hb enough small (Config.distinct _) q room cap
    y.1 y.2.1 y.2.2 hy x hx j hj z) ?_
  exact (congrArg (_ * ·) ((PackedFourier.unused _ _ q room cap z hz).1 _)).trans
    (Semiring.mul_zero _)

theorem outsideY
    (c : (config (I/(wiresOf B (batches bs) U d).length*(all (batches bs)).length)
      (times (finalDots H bs V) (volume d L)) G).Y)
    (hc : c ∈ schedule _ _ _ (Shape.y ∘ G))
    (x : (config I V F).Y)
    (outside : ∀ y ∈ schedule (I/(wiresOf B (batches bs) U d).length) (V 0) (V 2) (Shape.y ∘ F),
      ∀ j ∈ tags B (batches bs), ∀ t : Wire P d,
        allocate I (wiresOf B (batches bs) U d) (y,j,embed cap t) ≠ x) :
    (g.byRank I pos hb enough small (auxOn B (batches bs) L q room cap) reader).maps.right c x = 0 := by
  let rs := wiresOf B (batches bs) U d
  let ys := schedule (I/rs.length) (V 0) (V 2) (Shape.y ∘ F)
  by_cases inactive : ∀ p ∈ cross ys rs, allocate I rs p ≠ x
  · apply vanish
    intro _ _
    refine (congrArg (_ * ·) ?_).trans (Semiring.mul_zero _)
    apply vanish
    intro p hp
    exact (congrArg (_ * ·) (ite_eq_right (inactive p hp))).trans (Semiring.mul_zero _)
  obtain ⟨⟨x',j,z⟩,hp,e⟩ := not_forall.mp inactive |>.imp fun p h =>
    show p ∈ cross ys rs ∧ allocate I rs p = x from
      ⟨Classical.byContradiction fun ne => h fun hp => (ne hp).elim,
        Classical.byContradiction fun ne => h fun _ => ne⟩
  subst x
  let x := x'
  have hx := (member hp).1
  have hj := (member (member hp).2).1
  have hz : ∀ t, embed cap t ≠ z := by
    intro t e
    exact outside x hx j hj t (by rw [e])
  let y := PackedBranch.unpack (batches bs) (box (L 0) d) (box (L 2) d) c
  have hy : y.2.2 ∈ returning d L 1 := (member (member (unpack_mem _ _ _ _ c hc)).2).2
  refine Eq.trans (routeY (I:=I) g pos hb enough small (auxOn B (batches bs) L q room cap)
    reader c hc x hx (j,z) (mem_pair hj (wires_all ..))) ?_
  refine Eq.trans (rowY
    (g.read K reader (I/(wiresOf B (batches bs) U d).length) pos)
    g.policy hb enough small (Config.distinct _) q room cap
    y.1 y.2.1 y.2.2 hy x hx j hj z) ?_
  exact (congrArg (_ * ·) ((PackedFourier.unused _ _ q room cap z hz).2.1 _)).trans
    (Semiring.mul_zero _)

theorem outsideZ
    (c : (config (I/(wiresOf B (batches bs) U d).length*(all (batches bs)).length)
      (times (finalDots H bs V) (volume d L)) G).Z)
    (hc : c ∈ schedule _ _ _ (Shape.z ∘ G))
    (x : (config I V F).Z)
    (outside : ∀ y ∈ schedule (I/(wiresOf B (batches bs) U d).length) (V 1) (V 0) (Shape.z ∘ F),
      ∀ j ∈ tags B (batches bs), ∀ t : Wire P d,
        allocate I (wiresOf B (batches bs) U d) (y,j,embed cap t) ≠ x) :
    (g.byRank I pos hb enough small (auxOn B (batches bs) L q room cap) reader).maps.out c x = 0 := by
  let rs := wiresOf B (batches bs) U d
  let ys := schedule (I/rs.length) (V 1) (V 0) (Shape.z ∘ F)
  by_cases inactive : ∀ p ∈ cross ys rs, allocate I rs p ≠ x
  · apply vanish
    intro _ _
    refine (congrArg (_ * ·) ?_).trans (Semiring.mul_zero _)
    apply vanish
    intro p hp
    exact (congrArg (_ * ·) (ite_eq_right (inactive p hp))).trans (Semiring.mul_zero _)
  obtain ⟨⟨x',j,z⟩,hp,e⟩ := not_forall.mp inactive |>.imp fun p h =>
    show p ∈ cross ys rs ∧ allocate I rs p = x from
      ⟨Classical.byContradiction fun ne => h fun hp => (ne hp).elim,
        Classical.byContradiction fun ne => h fun _ => ne⟩
  subst x
  let x := x'
  have hx := (member hp).1
  have hj := (member (member hp).2).1
  have hz : ∀ t, embed cap t ≠ z := by
    intro t e
    exact outside x hx j hj t (by rw [e])
  let y := PackedBranch.unpack (batches bs) (box (L 1) d) (box (L 0) d) c
  have hy : y.2.2 ∈ returning d L 2 := (member (member (unpack_mem _ _ _ _ c hc)).2).2
  refine Eq.trans (routeZ (I:=I) g pos hb enough small (auxOn B (batches bs) L q room cap)
    reader c hc x hx (j,z) (mem_pair hj (wires_all ..))) ?_
  refine Eq.trans (rowZ
    (g.read K reader (I/(wiresOf B (batches bs) U d).length) pos)
    g.policy hb enough small (Config.distinct _) q room cap
    y.1 y.2.1 y.2.2 hy x hx j hj z) ?_
  exact (congrArg (_ * ·) ((PackedFourier.unused _ _ q room cap z hz).2.2 _)).trans
    (Semiring.mul_zero _)

end Group

/-- Undo the final reindexing and the branch operations while each
column address remains fixed. -/
def staged {I J : Type} (B : Nat) (a : Fin 3) (j : Tag l)
    (cs : List I) (take : I → History l × J × Dot)
    (branch : History l → J → K) (data : I → K) (v : Slot) : K :=
  sumOn cs fun c =>
    let y := take c
    branch y.1 y.2.1 * (insertRow B a y.1 y.2.2 (j,v) * data c)

private theorem commute {I J : Type} (hb : 4 ≤ B) (enough : Wide B l d)
    (a : Fin 3) (j : Tag l) (cs : List I) (take : I → History l × J × Dot)
    (ht : ∀ c ∈ cs, (take c).2.2 ∈ returning d L a) (branch : History l → J → K)
    (fft : Slot → K) (entry : I → K)
    (he : ∀ c ∈ cs, let y := take c
      entry c = branch y.1 y.2.1 * mask B a y.1 y.2.2 j * fft (place B y.1 a y.2.2))
    (data : I → K) :
    sumOn cs (fun c => entry c * data c) =
      sumOn (positions d (sizes B l) L a) (fun v => fft v * staged B a j cs take branch data v) := by
  refine Eq.trans ?_ (through cs _
    (fun c v => branch (take c).1 (take c).2.1 *
      (insertRow B a (take c).1 (take c).2.2 (j,v) * data c)) fft)
  apply congr_sum
  intro c hc
  rw [he c hc]
  refine Eq.trans (pick _ (positions_nd ..) _ (place_mem hb enough _ _ _ (ht c hc))
    (fun v => branch (take c).1 (take c).2.1 * mask B a (take c).1 (take c).2.2 j *
      fft v * data c)).symm ?_
  apply congr_sum
  intro v _
  unfold insertRow mask
  grind

section Pipeline
variable (g : Group s H bs V F G) (pos : 0 < H) (hb : 4 ≤ B)
  (enough : Wide B (batches bs) d) (small : ∀ b ∈ batches bs, b.s ≤ B)
  (reader : Group.Reader K)
  (q : Table K P d) (room : Within d (plus (sizes B (batches bs)) L) P)
  (cap : Within d P U)

theorem loadX
    (x : (config (I/(wiresOf B (batches bs) U d).length) V F).X)
    (hx : x ∈ schedule _ _ _ (Shape.x ∘ F))
    (j : Tag (batches bs)) (hj : j ∈ tags B (batches bs)) (t : Wire P d)
    (data : (config (I/(wiresOf B (batches bs) U d).length*(all (batches bs)).length)
      (times (finalDots H bs V) (volume d L)) G).X → K) :
    let I' := I/(wiresOf B (batches bs) U d).length
    let cs := ((config (I'*(all (batches bs)).length)
      (times (finalDots H bs V) (volume d L)) G).tensor K).xs
    let f := g.byRank I pos hb enough small (auxOn B (batches bs) L q room cap) reader
    let p := allocate I (wiresOf B (batches bs) U d) (x,j,embed cap t)
    sumOn cs (fun c => f.maps.left c p * data c) =
      sumOn (positions d (sizes B (batches bs)) L 0) (fun v => q.atX v t *
        staged B 0 j cs (PackedBranch.unpack (batches bs) (box (L 2) d) (box (L 1) d))
          (fun h c => ((g.read K reader I' pos).run h).maps.left c x) data v) := by
  refine commute hb enough 0 j _ _ ?_ _ (fun v => q.atX v t) _ ?_ data
  · exact fun c hc => (member (member (unpack_mem _ _ _ _ c hc)).2).2
  · exact fun c hc => physicalX (I:=I) g pos hb enough small reader q room cap c hc x hx j hj t

theorem loadY
    (x : (config (I/(wiresOf B (batches bs) U d).length) V F).Y)
    (hx : x ∈ schedule _ _ _ (Shape.y ∘ F))
    (j : Tag (batches bs)) (hj : j ∈ tags B (batches bs)) (t : Wire P d)
    (data : (config (I/(wiresOf B (batches bs) U d).length*(all (batches bs)).length)
      (times (finalDots H bs V) (volume d L)) G).Y → K) :
    let I' := I/(wiresOf B (batches bs) U d).length
    let cs := ((config (I'*(all (batches bs)).length)
      (times (finalDots H bs V) (volume d L)) G).tensor K).ys
    let f := g.byRank I pos hb enough small (auxOn B (batches bs) L q room cap) reader
    let p := allocate I (wiresOf B (batches bs) U d) (x,j,embed cap t)
    sumOn cs (fun c => f.maps.right c p * data c) =
      sumOn (positions d (sizes B (batches bs)) L 1) (fun v => q.atY v t *
        staged B 1 j cs (PackedBranch.unpack (batches bs) (box (L 0) d) (box (L 2) d))
          (fun h c => ((g.read K reader I' pos).run h).maps.right c x) data v) := by
  refine commute hb enough 1 j _ _ ?_ _ (fun v => q.atY v t) _ ?_ data
  · exact fun c hc => (member (member (unpack_mem _ _ _ _ c hc)).2).2
  · exact fun c hc => physicalY (I:=I) g pos hb enough small reader q room cap c hc x hx j hj t

theorem loadZ
    (x : (config (I/(wiresOf B (batches bs) U d).length) V F).Z)
    (hx : x ∈ schedule _ _ _ (Shape.z ∘ F))
    (j : Tag (batches bs)) (hj : j ∈ tags B (batches bs)) (t : Wire P d)
    (data : (config (I/(wiresOf B (batches bs) U d).length*(all (batches bs)).length)
      (times (finalDots H bs V) (volume d L)) G).Z → K) :
    let I' := I/(wiresOf B (batches bs) U d).length
    let cs := ((config (I'*(all (batches bs)).length)
      (times (finalDots H bs V) (volume d L)) G).tensor K).zs
    let f := g.byRank I pos hb enough small (auxOn B (batches bs) L q room cap) reader
    let p := allocate I (wiresOf B (batches bs) U d) (x,j,embed cap t)
    sumOn cs (fun c => f.maps.out c p * data c) =
      sumOn (positions d (sizes B (batches bs)) L 2) (fun v => q.atZ v t *
        staged B 2 j cs (PackedBranch.unpack (batches bs) (box (L 1) d) (box (L 0) d))
          (fun h c => ((g.read K reader I' pos).run h).maps.out c x) data v) := by
  refine commute hb enough 2 j _ _ ?_ _ (fun v => q.atZ v t) _ ?_ data
  · exact fun c hc => (member (member (unpack_mem _ _ _ _ c hc)).2).2
  · exact fun c hc => physicalZ (I:=I) g pos hb enough small reader q room cap c hc x hx j hj t

end Pipeline

/-- Number of different convolution addresses per tag. -/
private theorem box_le {F G : Nat → Nat} (h : ∀ i < d, F i ≤ G i) :
    (box F d).length ≤ ((List.range d).map G).prod := by
  rw [box_length]
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    simp only [List.range_succ,List.map_append,List.prod_append,List.map_cons,
      List.map_nil,List.prod_cons,List.prod_nil,Nat.mul_one]
    exact Nat.mul_le_mul (ih (fun i hi => h i (by omega))) (h d (by omega))

theorem addresses (pos : ∀ i k, 0 < A i k ∧ 0 < L i k) (h : Within d (plus A L) P)
    (a : Fin 3) :
    (positions d A L a).length ≤ wireCount P d := by
  rw [positions,PackedDigit.cross_length,PackedDigit.cross_length]
  have x : ∀ i < d, A a i ≤ P a i := by
    intro i hi
    exact Nat.le_trans (show A a i ≤ A a i + L a i - 1 from by
      have := (pos a i).2
      omega) (h a i hi)
  have y : ∀ i < d, L (a+2) i ≤ P (a+2) i := by
    intro i hi
    exact Nat.le_trans (show L (a+2) i ≤ A (a+2) i + L (a+2) i - 1 from by
      have := (pos (a+2) i).1
      omega) (h (a+2) i hi)
  refine Nat.le_trans (Nat.mul_le_mul (box_le x)
    (Nat.mul_le_mul (box_le y) (box_le (h (a+1))))) (Nat.le_of_eq ?_)
  let f := fun j => ((List.range d).map (P j)).prod
  change f a * (f (a+2) * f (a+1)) = f 0 * f 1 * f 2
  have : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  rcases this with rfl | rfl | rfl
  · change f 0 * (f 2 * f 1) = _
    ac_rfl
  · change f 1 * (f 0 * f 2) = _
    ac_rfl
  · change f 2 * (f 1 * f 0) = _
    ac_rfl

open SingleRun (price columns radix left out)
open PackedReserve (reserve)

/-- All staged branch coordinates with tags and positions, before the
column transforms, fit in the physical input schedule on the same leg.
This applies to any shape and any choice of the two incident dot sizes. -/
theorem slots (n I u v : Nat) (l : List Batch) (a : Fin 3) (f : Fin s → Nat) :
    let d := columns (radix n) l
    let stage := cross (tags (radix n) l) (positions d (left n l) (SingleRun.right n l) a)
    (cross (schedule (I / price n l) u v f) stage).length ≤ (schedule I u v f).length := by
  let d := columns (radix n) l
  let z := reserve n (out n l)
  have h : Within d (plus (left n l) (SingleRun.right n l)) z := fun _ _ _ => Nat.le_add_right _ _
  have room := addresses (SingleRun.positive n l) h a
  have bound : (cross (tags (radix n) l) (positions d (left n l) (SingleRun.right n l) a)).length ≤
      price n l := by
    rw [PackedDigit.cross_length,tags_length]
    exact Nat.mul_le_mul_left _ room
  dsimp only
  rw [PackedDigit.cross_length,schedule,schedule,PackedDigit.cross_length,
    PackedDigit.cross_length (List.finRange I),List.length_finRange,List.length_finRange,
    Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.mul_le_mul_left _ bound)
    (Nat.div_mul_le_self _ _))

end
end ThinMatmul.IntegralAlgebra.Body
