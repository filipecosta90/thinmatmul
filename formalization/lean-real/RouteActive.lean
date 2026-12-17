import RouteReindex
namespace ThinMatmul.PackedBranch.Parallel
open Lean.Grind ThinMatmul.MultiTensor ThinMatmul.MultiState
open PackedHistory (Batch Rank Active)
open PackedRestriction (Siblings Node)
open ScanCircuit (sumOn)
universe u
variable {K : Type u} [CommRing K] {X Y Z R : Type} {s t l I Q U V W v a b c r n : Nat}
  {T D A B : Tensor K} {w : Batch} {e : Bool}
noncomputable section
open scoped Classical

namespace Test
open ReaderSwap (p rounded)
open MultiTensor (delta)
variable [DecidableEq R] (S : Parallel.Split K (n+1) (p e n) a b c r)
  (hn : 0 < n) (A : Active R w) (u : Fin w.s → Nat)
  (room : Q*(List.ofFn (fun i => capacity e n (u i))).prod ≤ V)
  (π : MultiState.Split s w.s l) (rest : Fin l → Shape) (q : Rank w)


theorem sheet_right
    (x : ∀ i, (offspring K e (Parallel.Split.bits A q i) n (rounded e n (u i)) a b c).Y)
    (y : ∀ i, (Parallel.parent K e hn (u i) a b r).Y)
    (d f : Fin I × Fin Q)
    (z t : (remaining K U W rest).Y)
    (hz : z ∈ (remaining K U W rest).ys)
    (ht : t ∈ (remaining K U W rest).ys) :
    let src := Stack.castDot room ((before (t:=w) K e hn a b r u).sendY (packY w.s
        (T:=fun i => Parallel.parent K e hn (u i) a b r) y,f))
    let dst := (after K e n a b c u A q).sendY (packY w.s
        (T:=fun i => offspring K e (Parallel.Split.bits A q i) n (rounded e n (u i)) a b c) x,d)
    let lp := π.combineY (src,t)
    let rp := π.combineY (dst,z)
    lp ∈ ((π.config I U V W (MultiState.parent w.s a b r) rest).tensor K).ys ∧
    rp ∈ ((π.config I U (Q*give e n A u q) W (MultiState.child a b c (A.labels q)) rest).tensor K).ys ∧
    (sheet S hn A u I U W room π rest q).right rp lp =
      (List.ofFn (fun i => ((S.routed hn (u i)).step (Parallel.Split.bits A q i)).maps.right
       (x i) (y i))).prod * delta d f * delta z t := by
  intro src dst lp rp
  let g := before (t:=w) K e hn a b r u
  let h := after K e n a b c u A q
  let p := axes (K:=K) π (MultiState.parent w.s a b r) rest I U V W
  let o := axes (K:=K) π (MultiState.child a b c (A.labels q)) rest I U (Q*give e n A u q) W
  have sy := (g.accept (before_closed (t:=w) ..) I room).y.mem
    (packY w.s (T:=fun i => Parallel.parent K e hn (u i) a b r) y,f)
    (mem_pair (g.y.cover _) (mem_pair (List.mem_finRange _) (List.mem_finRange _)))
  have sx := (h.release (after_closed ..) I Q).y.mem
    (packY w.s (T:=fun i => offspring K e (Parallel.Split.bits A q i) n (rounded e n (u i)) a b c) x,d)
    (mem_pair (h.y.cover _) (mem_pair (List.mem_finRange _) (List.mem_finRange _)))
  have si : (src,t) ∈ (separated K I U V W (MultiState.parent w.s a b r) rest).ys :=
    mem_pair sy ht
  have so : (dst,z) ∈ (separated K I U (Q*give e n A u q) W
      (MultiState.child a b c (A.labels q)) rest).ys := mem_pair sx hz
  refine ⟨p.y.mem _ si,o.y.mem _ so,?_⟩
  have lc : (lane S hn A u I room q).right dst src = _ :=
    (congrArg (fun m => m.right dst src) (lane_eq S hn A u room I q)).symm.trans
      (canonical_right S hn A u room q x y d f)
  refine (hit o.y.inj so (fun v => read _ p.y.move lp
      (fun a => (lane S hn A u I room q).right v.1 a.1 * delta v.2 a.2))).trans ?_
  refine (hit p.y.inj si
    (fun a => (lane S hn A u I room q).right dst a.1 * delta z a.2)).trans ?_
  exact congrArg (· * delta z t) lc


theorem sheet_left
    (x : ∀ i, (offspring K e (Parallel.Split.bits A q i) n (rounded e n (u i)) a b c).X)
    (y : ∀ i, (Parallel.parent K e hn (u i) a b r).X)
    (d f : Fin I)
    (z t : (remaining K U W rest).X)
    (hz : z ∈ (remaining K U W rest).xs)
    (ht : t ∈ (remaining K U W rest).xs) :
    let src := (before (t:=w) K e hn a b r u).sendX (packX w.s
        (T:=fun i => Parallel.parent K e hn (u i) a b r) y,f)
    let dst := (after K e n a b c u A q).sendX (packX w.s
        (T:=fun i => offspring K e (Parallel.Split.bits A q i) n (rounded e n (u i)) a b c) x,d)
    let lp := π.combineX (src,t)
    let rp := π.combineX (dst,z)
    lp ∈ ((π.config I U V W (MultiState.parent w.s a b r) rest).tensor K).xs ∧
    rp ∈ ((π.config I U (Q*give e n A u q) W (MultiState.child a b c (A.labels q)) rest).tensor K).xs ∧
    (sheet S hn A u I U W room π rest q).left rp lp =
      (List.ofFn (fun i => ((S.routed hn (u i)).step (Parallel.Split.bits A q i)).maps.left
       (x i) (y i))).prod * delta d f * delta z t := by
  intro src dst lp rp
  let g := before (t:=w) K e hn a b r u
  let h := after K e n a b c u A q
  let p := axes (K:=K) π (MultiState.parent w.s a b r) rest I U V W
  let o := axes (K:=K) π (MultiState.child a b c (A.labels q)) rest I U (Q*give e n A u q) W
  have sy := (g.accept (before_closed (t:=w) ..) I room).x.mem
    (packX w.s (T:=fun i => Parallel.parent K e hn (u i) a b r) y,f)
    (mem_pair (g.x.cover _) (List.mem_finRange _))
  have sx := (h.release (after_closed ..) I Q).x.mem
    (packX w.s (T:=fun i => offspring K e (Parallel.Split.bits A q i) n (rounded e n (u i)) a b c) x,d)
    (mem_pair (h.x.cover _) (List.mem_finRange _))
  have si : (src,t) ∈ (separated K I U V W (MultiState.parent w.s a b r) rest).xs :=
    mem_pair sy ht
  have so : (dst,z) ∈ (separated K I U (Q*give e n A u q) W
      (MultiState.child a b c (A.labels q)) rest).xs := mem_pair sx hz
  refine ⟨p.x.mem _ si,o.x.mem _ so,?_⟩
  have lc : (lane S hn A u I room q).left dst src = _ :=
    (congrArg (fun m => m.left dst src) (lane_eq S hn A u room I q)).symm.trans
      (canonical_left S hn A u room q x y d f)
  refine (hit o.x.inj so (fun v => read _ p.x.move lp
      (fun a => (lane S hn A u I room q).left v.1 a.1 * delta v.2 a.2))).trans ?_
  refine (hit p.x.inj si
    (fun a => (lane S hn A u I room q).left dst a.1 * delta z a.2)).trans ?_
  exact congrArg (· * delta z t) lc


theorem sheet_out
    (x : ∀ i, (offspring K e (Parallel.Split.bits A q i) n (rounded e n (u i)) a b c).Z)
    (y : ∀ i, (Parallel.parent K e hn (u i) a b r).Z)
    (d f : Fin I × Fin Q)
    (z t : (remaining K U W rest).Z)
    (hz : z ∈ (remaining K U W rest).zs)
    (ht : t ∈ (remaining K U W rest).zs) :
    let src := Stack.castDot room ((before (t:=w) K e hn a b r u).sendZ (packZ w.s
        (T:=fun i => Parallel.parent K e hn (u i) a b r) y,f))
    let dst := (after K e n a b c u A q).sendZ (packZ w.s
        (T:=fun i => offspring K e (Parallel.Split.bits A q i) n (rounded e n (u i)) a b c) x,d)
    let lp := π.combineZ (src,t)
    let rp := π.combineZ (dst,z)
    lp ∈ ((π.config I U V W (MultiState.parent w.s a b r) rest).tensor K).zs ∧
    rp ∈ ((π.config I U (Q*give e n A u q) W (MultiState.child a b c (A.labels q)) rest).tensor K).zs ∧
    (sheet S hn A u I U W room π rest q).out rp lp =
      (List.ofFn (fun i => ((S.routed hn (u i)).step (Parallel.Split.bits A q i)).maps.out
       (x i) (y i))).prod * delta d f * delta z t := by
  intro src dst lp rp
  let g := before (t:=w) K e hn a b r u
  let h := after K e n a b c u A q
  let p := axes (K:=K) π (MultiState.parent w.s a b r) rest I U V W
  let o := axes (K:=K) π (MultiState.child a b c (A.labels q)) rest I U (Q*give e n A u q) W
  have sy := (g.accept (before_closed (t:=w) ..) I room).z.mem
    (packZ w.s (T:=fun i => Parallel.parent K e hn (u i) a b r) y,f)
    (mem_pair (g.z.cover _) (mem_pair (List.mem_finRange _) (List.mem_finRange _)))
  have sx := (h.release (after_closed ..) I Q).z.mem
    (packZ w.s (T:=fun i => offspring K e (Parallel.Split.bits A q i) n (rounded e n (u i)) a b c) x,d)
    (mem_pair (h.z.cover _) (mem_pair (List.mem_finRange _) (List.mem_finRange _)))
  have si : (src,t) ∈ (separated K I U V W (MultiState.parent w.s a b r) rest).zs :=
    mem_pair sy ht
  have so : (dst,z) ∈ (separated K I U (Q*give e n A u q) W
      (MultiState.child a b c (A.labels q)) rest).zs := mem_pair sx hz
  refine ⟨p.z.mem _ si,o.z.mem _ so,?_⟩
  have lc : (lane S hn A u I room q).out dst src = _ :=
    (congrArg (fun m => m.out dst src) (lane_eq S hn A u room I q)).symm.trans
      (canonical_out S hn A u room q x y d f)
  refine (hit o.z.inj so (fun v => read _ p.z.move lp
      (fun a => (lane S hn A u I room q).out v.1 a.1 * delta v.2 a.2))).trans ?_
  refine (hit p.z.inj si
    (fun a => (lane S hn A u I room q).out dst a.1 * delta z a.2)).trans ?_
  exact congrArg (· * delta z t) lc

end Test
end
end ThinMatmul.PackedBranch.Parallel
