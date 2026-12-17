import ChainRows

/-! Replicate an active program independently across an arbitrary passive
tensor. The passive coordinate is bundled with the reserved copy at
the two ends of the program, so this change costs no additional steps. -/
namespace ThinMatmul.ChainRows
open IntegralAlgebra (K)
open MultiTensor (Tensor Restriction delta mem_pair member)
open PackedDigit (cross cross_length)
open Panel (total total_congr)
noncomputable section
variable {m H n d C P Q B hX : ℕ} {hm : 0 < m} {S X Y U : Type}
  {xs : List X} {ys : List Y} {us : List U} {s : Schedule S}
  {matrix : Bool} {w : Limit}

theorem Ports.fit (p : Ports H xs S) (nd : xs.Nodup) (s : Schedule S) :
    H * xs.length ≤ s.size := by
  let l := cross (List.finRange H) xs.attach
  have distinct : l.Nodup := PackedDigit.cross_nodup (List.nodup_finRange _) nd.attach
  have h := (distinct.map p.injective).length_le_of_subset (l₂ := s.entries)
    (fun i _ => s.covers i)
  simpa only [Schedule.size,List.length_map,l,cross_length,List.length_finRange,List.length_attach] using h

/-- An arbitrary spectator coordinate becomes an additional passive digit. -/
def expand (nd : us.Nodup) (p : Ports H (cross xs us) S) : Ports (H*us.length) xs S where
  toFun z :=
    let u := finProdFinEquiv.symm z.1
    p (u.1,⟨(z.2.1,us.get u.2),mem_pair z.2.2 (List.get_mem ..)⟩)
  inj' := by
    intro i j e
    have h := p.injective e
    have eq := congrArg Prod.fst h
    have hx := congrArg (fun a => a.2.1.1) h
    have hu := congrArg (fun a => a.2.1.2) h
    exact Prod.ext (finProdFinEquiv.symm.injective (Prod.ext eq (Fin.ext
      (nd.getElem_inj.mp hu)))) (Subtype.ext hx)

theorem expand_at (nd : us.Nodup) (p : Ports H (cross xs us) S)
    (i : Fin H) (j : Fin us.length) (x : X) (hx : x ∈ xs) :
    atPort (expand nd p) (finProdFinEquiv (i,j)) x hx =
      atPort p i (x,us.get j) (mem_pair hx (List.get_mem ..)) := by
  let f := fun z : Fin H × Fin us.length => p (z.1,⟨(x,us.get z.2),mem_pair hx (List.get_mem ..)⟩)
  exact congrArg f (finProdFinEquiv.symm_apply_apply (i,j))

theorem Realizes.passive [DecidableEq U] (nd : us.Nodup)
    {p : Ports H (cross xs us) S} {q : Ports H (cross ys us) S} {f : Y → X → K hm}
    (h : Realizes n d C P B s matrix w (expand nd p) (expand nd q) f) :
    Realizes n d C P B s matrix w p q
      (fun y x => f y.1 x.1 * delta y.2 x.2) := by
  obtain ⟨g,ok⟩ := h
  refine ⟨g,?_⟩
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
variable {A D T : Tensor (K hm)} (r : Arrays (K hm))

/-- The active compiler may use arbitrary ports. A factor u counts
the passive coordinates retained on the given leg. The matrix budget
reserves the extra digit of each shear even at internal boundaries. -/
structure Active (n d C P Q B hX : ℕ) (w : Limit) (f : Restriction A D) : Prop where
  x : ∀ u : ℕ, hX*u*A.xs.length ≤ r.sx.size → D.xs.length ≤ A.xs.length →
    ∀ (p : Ports (r.h*u) A.xs r.X) (q : Ports (r.h*u) D.xs r.X),
      Realizes n d C P B r.sx r.track w p q f.maps.left
  y : ∀ u : ℕ, r.h*u*A.ys.length ≤ r.sy.size → D.ys.length ≤ A.ys.length →
    ∀ (p : Ports (r.h*u) A.ys r.Y) (q : Ports (r.h*u) D.ys r.Y),
      Realizes n d C Q B r.sy false w p q f.maps.right
  z : ∀ u : ℕ, r.h*u*A.zs.length ≤ r.sz.size → D.zs.length ≤ A.zs.length →
    ∀ (p : Ports (r.h*u) A.zs r.Z) (q : Ports (r.h*u) D.zs r.Z),
      Realizes n d C Q B r.sz false w p q f.maps.out

variable {r}

theorem Placed.fits (i : r.Placed A) (nd : A.Distinct) : r.fits A :=
  ⟨Ports.fit i.x nd.1 _,Ports.fit i.y nd.2.1 _,Ports.fit i.z nd.2.2 _⟩

private theorem split_fit {n u v b : ℕ} (h : n * (cross xs us).length ≤ b)
    (e : u = us.length) (c : v = xs.length) : n*u*v ≤ b := by
  rw [e,c,Nat.mul_assoc,Nat.mul_comm us.length,← cross_length]
  exact h

theorem Active.keep [DecidableEq T.X] [DecidableEq T.Y] [DecidableEq T.Z]
    (f : Restriction A D) (nd : T.Distinct) (i : r.Placed (A.prod T)) (j : r.Placed (D.prod T))
    (room : hX * (A.prod T).xs.length ≤ r.sx.size ∧
      r.h * (A.prod T).ys.length ≤ r.sy.size ∧ r.h * (A.prod T).zs.length ≤ r.sz.size)
    (size : D.xs.length ≤ A.xs.length ∧ D.ys.length ≤ A.ys.length ∧ D.zs.length ≤ A.zs.length)
    (h : r.Active n d C P Q B hX w f) :
    Computes n d C P Q B w i j (f.keep nd) :=
  ⟨Realizes.passive nd.1 (h.x _ (split_fit room.1 rfl rfl) size.1 _ _),
   Realizes.passive nd.2.1 (h.y _ (split_fit room.2.1 rfl rfl) size.2.1 _ _),
   Realizes.passive nd.2.2 (h.z _ (split_fit room.2.2 rfl rfl) size.2.2 _ _)⟩

end Arrays
end
end ThinMatmul.ChainRows
