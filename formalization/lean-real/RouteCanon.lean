import RouteAccess
namespace ThinMatmul.PackedBranch.Parallel
open Lean.Grind ThinMatmul.MultiTensor
open ReaderSwap (p Digit rounded)
open PackedHistory (Batch Active Rank)
universe u
variable {K : Type u} [CommRing K] {l n a b c r : Nat} {s : Bool}

open scoped Classical
namespace Stack
private theorem delta_same {I : Type} {d e : DecidableEq I} (i j : I) :
    @delta I K _ d i j = @delta I K _ e i j := by rw [Subsingleton.elim d e]

private theorem choose_unique {I J : Type} {d e : DecidableEq I} {f : I → J}
    (hf : Function.Injective f) (x : I) (h : ∃ i, f i = f x) :
    @delta I K _ d h.choose = @delta I K _ e x := by
  rw [hf h.choose_spec,Subsingleton.elim d e]

private theorem back_pick {I J : Type} [DecidableEq J] (l : List I) (nd : l.Nodup)
    (x : I) (hx : x ∈ l) (f : I → J) (hf : Function.Injective f) (g : I → K) :
    ScanCircuit.sumOn l (fun t => g t * delta (f t) (f x)) = g x := by
  refine Eq.trans ?_ (pick _ nd _ hx g)
  apply congr_sum
  intro t _
  have eq : f t = f x ↔ x = t := ⟨fun h => (hf h).symm,fun e => congrArg f e.symm⟩
  simp only [delta,eq]
  exact CommSemiring.mul_comm ..

private theorem cast_inj {I s D V : Nat} (h : D ≤ V) :
    Function.Injective (castDot (I:=I) (s:=s) h) := by
  intro x y hxy
  simp only [castDot,Prod.mk.injEq,cast_eq] at hxy
  exact Prod.ext hxy.1 (Prod.ext hxy.2.1 hxy.2.2)


theorem injY {T : Tensor K} {v I Q : Nat} {b : MultiState.Block l}
    {g : Stack T v b.active} (hg : g.closed) :
    Function.Injective (g.sendY (I:=I) (Q:=Q)) := by
  intro x y h
  simp only [sendY,Prod.mk.injEq,combine_same] at h
  exact Prod.ext (hg.2.1 h.2.1.2 h.2.2) (Prod.ext h.1 h.2.1.1)

theorem flatten_right {T : Tensor K} {v I Q : Nat} {b : MultiState.Block l}
    {g : Stack T v b.active} (hg : g.closed) (x : T.Y × Fin I × Fin Q) :
    (g.flatten I Q).maps.right (g.sendY x) = delta (K:=K) x := by
  have h : g.sendY x ∈ (base K I (Q*v) b).ys :=
    MultiState.reader_mem.mpr (g.y.bound x.1)
  simp only [flatten]
  rw (config := {transparency := .default}) [dite_eq_left h]
  exact choose_unique (K:=K) (injY (Q:=Q) (I:=I) hg) x _

theorem pass_right {T U : Tensor K} {v w I Q V : Nat} {b d : MultiState.Block l}
    {g : Stack T v b.active} {h : Stack U w d.active} (hg : g.closed) (hh : h.closed)
    (f : Restriction T U) (room : Q*v ≤ V)
    (x : U.Y × Fin I × Fin Q) (y : T.Y × Fin I × Fin Q) :
    (((g.take I room).thenDo (f.keep (C:=PackedBranch.reserve K I Q)
      (PackedBranch.reserve_nd I Q))).thenDo (h.flatten I Q)).maps.right
      (h.sendY x) (castDot room (g.sendY y)) =
    f.maps.right x.1 y.1 * delta x.2 y.2 := by
  have px : x ∈ (U.prod (PackedBranch.reserve K I Q)).ys :=
    mem_pair (h.y.cover _) (mem_pair (List.mem_finRange _) (List.mem_finRange _))
  have py : y ∈ (T.prod (PackedBranch.reserve K I Q)).ys :=
    mem_pair (g.y.cover _) (mem_pair (List.mem_finRange _) (List.mem_finRange _))
  unfold Restriction.thenDo Maps.comp
  dsimp only
  rw [flatten_right hh]
  refine (pick (I:=U.Y × Fin I × Fin Q) _ (h.distinct.prod (PackedBranch.reserve_nd I Q)).2.1
    x px (fun t => ((g.take I room).thenDo (f.keep (C:=PackedBranch.reserve K I Q)
      (PackedBranch.reserve_nd I Q))).maps.right t (castDot room (g.sendY y)))).trans ?_
  refine (back_pick (J:=(base K I V b).Y) _ (g.distinct.prod (PackedBranch.reserve_nd I Q)).2.1 y py
    (fun t => castDot room (g.sendY t)) (fun _ _ e => injY hg (cast_inj _ e))
    (fun t => (f.keep (C:=PackedBranch.reserve K I Q) (PackedBranch.reserve_nd I Q)).maps.right x t)).trans ?_
  exact congrArg (f.maps.right x.1 y.1 * ·) (delta_same _ _)


theorem injZ {T : Tensor K} {v I Q : Nat} {b : MultiState.Block l}
    {g : Stack T v b.active} (hg : g.closed) :
    Function.Injective (g.sendZ (I:=I) (Q:=Q)) := by
  intro x y h
  simp only [sendZ,Prod.mk.injEq,combine_same] at h
  exact Prod.ext (hg.2.2 h.2.1.2 h.2.2) (Prod.ext h.1 h.2.1.1)

theorem flatten_out {T : Tensor K} {v I Q : Nat} {b : MultiState.Block l}
    {g : Stack T v b.active} (hg : g.closed) (x : T.Z × Fin I × Fin Q) :
    (g.flatten I Q).maps.out (g.sendZ x) = delta (K:=K) x := by
  have h : g.sendZ x ∈ (base K I (Q*v) b).zs :=
    MultiState.reader_mem.mpr (g.z.bound x.1)
  simp only [flatten]
  rw (config := {transparency := .default}) [dite_eq_left h]
  exact choose_unique (K:=K) (injZ (Q:=Q) (I:=I) hg) x _

theorem pass_out {T U : Tensor K} {v w I Q V : Nat} {b d : MultiState.Block l}
    {g : Stack T v b.active} {h : Stack U w d.active} (hg : g.closed) (hh : h.closed)
    (f : Restriction T U) (room : Q*v ≤ V)
    (x : U.Z × Fin I × Fin Q) (y : T.Z × Fin I × Fin Q) :
    (((g.take I room).thenDo (f.keep (C:=PackedBranch.reserve K I Q)
      (PackedBranch.reserve_nd I Q))).thenDo (h.flatten I Q)).maps.out
      (h.sendZ x) (castDot room (g.sendZ y)) =
    f.maps.out x.1 y.1 * delta x.2 y.2 := by
  have px : x ∈ (U.prod (PackedBranch.reserve K I Q)).zs :=
    mem_pair (h.z.cover _) (mem_pair (List.mem_finRange _) (List.mem_finRange _))
  have py : y ∈ (T.prod (PackedBranch.reserve K I Q)).zs :=
    mem_pair (g.z.cover _) (mem_pair (List.mem_finRange _) (List.mem_finRange _))
  unfold Restriction.thenDo Maps.comp
  dsimp only
  rw [flatten_out hh]
  refine (pick (I:=U.Z × Fin I × Fin Q) _ (h.distinct.prod (PackedBranch.reserve_nd I Q)).2.2
    x px (fun t => ((g.take I room).thenDo (f.keep (C:=PackedBranch.reserve K I Q)
      (PackedBranch.reserve_nd I Q))).maps.out t (castDot room (g.sendZ y)))).trans ?_
  refine (back_pick (J:=(base K I V b).Z) _ (g.distinct.prod (PackedBranch.reserve_nd I Q)).2.2 y py
    (fun t => castDot room (g.sendZ t)) (fun _ _ e => injZ hg (cast_inj _ e))
    (fun t => (f.keep (C:=PackedBranch.reserve K I Q) (PackedBranch.reserve_nd I Q)).maps.out x t)).trans ?_
  exact congrArg (f.maps.out x.1 y.1 * ·) (delta_same _ _)


theorem injX {T : Tensor K} {v I : Nat} {b : MultiState.Block l}
    {g : Stack T v b.active} (hg : g.closed) :
    Function.Injective (g.sendX (I:=I)) := by
  intro x y h
  simp only [sendX,Prod.mk.injEq] at h
  exact Prod.ext (hg.1 (Fin.ext (by omega)) h.2) h.1

theorem flatten_left {T : Tensor K} {v I Q : Nat} {b : MultiState.Block l}
    {g : Stack T v b.active} (hg : g.closed) (x : T.X × Fin I) :
    (g.flatten I Q).maps.left (g.sendX x) = delta (K:=K) x := by
  have h : g.sendX x ∈ (base K I (Q*v) b).xs :=
    MultiState.held_mem.mpr (g.x.bound x.1)
  simp only [flatten]
  rw (config := {transparency := .default}) [dite_eq_left h]
  exact choose_unique (K:=K) (injX (I:=I) hg) x _

theorem pass_left {T U : Tensor K} {v w I Q V : Nat} {b d : MultiState.Block l}
    {g : Stack T v b.active} {h : Stack U w d.active} (hg : g.closed) (hh : h.closed)
    (f : Restriction T U) (room : Q*v ≤ V)
    (x : U.X × Fin I) (y : T.X × Fin I) :
    (((g.take I room).thenDo (f.keep (C:=PackedBranch.reserve K I Q)
      (PackedBranch.reserve_nd I Q))).thenDo (h.flatten I Q)).maps.left
      (h.sendX x) (g.sendX y) =
    f.maps.left x.1 y.1 * delta x.2 y.2 := by
  have px : x ∈ (U.prod (PackedBranch.reserve K I Q)).xs :=
    mem_pair (h.x.cover _) (List.mem_finRange _)
  have py : y ∈ (T.prod (PackedBranch.reserve K I Q)).xs :=
    mem_pair (g.x.cover _) (List.mem_finRange _)
  unfold Restriction.thenDo Maps.comp
  dsimp only
  rw [flatten_left hh]
  refine (pick (I:=U.X × Fin I) _ (h.distinct.prod (PackedBranch.reserve_nd I Q)).1
    x px (fun t => ((g.take I room).thenDo (f.keep (C:=PackedBranch.reserve K I Q)
      (PackedBranch.reserve_nd I Q))).maps.left t (g.sendX y))).trans ?_
  refine (back_pick (J:=(base K I V b).X) _ (g.distinct.prod (PackedBranch.reserve_nd I Q)).1 y py
    (fun t => g.sendX t) (fun _ _ e => injX hg e)
    (fun t => (f.keep (C:=PackedBranch.reserve K I Q) (PackedBranch.reserve_nd I Q)).maps.left x t)).trans ?_
  exact congrArg (f.maps.left x.1 y.1 * ·) (delta_same _ _)

end Stack

variable {R : Type} [DecidableEq R] {t : Batch} {I V Q : Nat}
  (S : Split K (n+1) (p s n) a b c r) (hn : 0 < n) (A : Active R t)
  (w : Fin t.s → Nat) (room : Q*(List.ofFn (fun i => capacity s n (w i))).prod ≤ V)
  (j : Rank t)

theorem canonical_left
    (x : ∀ i, (offspring K s (Split.bits A j i) n (rounded s n (w i)) a b c).X)
    (y : ∀ i, (parent K s hn (w i) a b r).X)
    (u v : Fin I) :
    ((canonical S hn I Q A w room).step j).maps.left
      ((after K s n a b c w A j).sendX (packX t.s
        (T:=fun i => offspring K s (Split.bits A j i) n (rounded s n (w i)) a b c) x,u))
      ((before (t:=t) K s hn a b r w).sendX (packX t.s
        (T:=fun i => parent K s hn (w i) a b r) y,v)) =
    (List.ofFn (fun i => ((S.routed hn (w i)).step (Split.bits A j i)).maps.left
       (x i) (y i))).prod * delta u v := by
  refine (Stack.pass_left (before_closed (t:=t) K s hn a b r w)
    (after_closed K s n a b c w A j)
    (batch t.s (fun i => S.routed hn (w i)) (Split.bits A j)) room
    (packX t.s (T:=fun i => offspring K s (Split.bits A j i) n (rounded s n (w i)) a b c) x,u)
    (packX t.s (T:=fun i => parent K s hn (w i) a b r) y,v)).trans ?_
  exact congrArg (· * delta u v) (batch_left (fun i => S.routed hn (w i)) (Split.bits A j) x y)

theorem canonical_right
    (x : ∀ i, (offspring K s (Split.bits A j i) n (rounded s n (w i)) a b c).Y)
    (y : ∀ i, (parent K s hn (w i) a b r).Y)
    (u v : Fin I × Fin Q) :
    ((canonical S hn I Q A w room).step j).maps.right
      ((after K s n a b c w A j).sendY (packY t.s
        (T:=fun i => offspring K s (Split.bits A j i) n (rounded s n (w i)) a b c) x,u))
      (Stack.castDot room ((before (t:=t) K s hn a b r w).sendY (packY t.s
        (T:=fun i => parent K s hn (w i) a b r) y,v))) =
    (List.ofFn (fun i => ((S.routed hn (w i)).step (Split.bits A j i)).maps.right
       (x i) (y i))).prod * delta u v := by
  refine (Stack.pass_right (before_closed (t:=t) K s hn a b r w)
    (after_closed K s n a b c w A j)
    (batch t.s (fun i => S.routed hn (w i)) (Split.bits A j)) room
    (packY t.s (T:=fun i => offspring K s (Split.bits A j i) n (rounded s n (w i)) a b c) x,u)
    (packY t.s (T:=fun i => parent K s hn (w i) a b r) y,v)).trans ?_
  exact congrArg (· * delta u v) (batch_right (fun i => S.routed hn (w i)) (Split.bits A j) x y)

theorem canonical_out
    (x : ∀ i, (offspring K s (Split.bits A j i) n (rounded s n (w i)) a b c).Z)
    (y : ∀ i, (parent K s hn (w i) a b r).Z)
    (u v : Fin I × Fin Q) :
    ((canonical S hn I Q A w room).step j).maps.out
      ((after K s n a b c w A j).sendZ (packZ t.s
        (T:=fun i => offspring K s (Split.bits A j i) n (rounded s n (w i)) a b c) x,u))
      (Stack.castDot room ((before (t:=t) K s hn a b r w).sendZ (packZ t.s
        (T:=fun i => parent K s hn (w i) a b r) y,v))) =
    (List.ofFn (fun i => ((S.routed hn (w i)).step (Split.bits A j i)).maps.out
       (x i) (y i))).prod * delta u v := by
  refine (Stack.pass_out (before_closed (t:=t) K s hn a b r w)
    (after_closed K s n a b c w A j)
    (batch t.s (fun i => S.routed hn (w i)) (Split.bits A j)) room
    (packZ t.s (T:=fun i => offspring K s (Split.bits A j i) n (rounded s n (w i)) a b c) x,u)
    (packZ t.s (T:=fun i => parent K s hn (w i) a b r) y,v)).trans ?_
  exact congrArg (· * delta u v) (batch_out (fun i => S.routed hn (w i)) (Split.bits A j) x y)

end ThinMatmul.PackedBranch.Parallel
