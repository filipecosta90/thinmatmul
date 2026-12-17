import ChainRouteSupport

/-! The active site equals the complete matrix of the routed split.
The second shared axis is an independent passive coordinate. -/
namespace ThinMatmul.ReaderResidue
open Lean.Grind ReaderSwap
open PackedBranch.Parallel
universe u
variable {K : Type u} [CommRing K] {N m n h a b u₀ w : Nat} {D : Digits N m}
    {k : Fin m} {P : D.Labels → Shape N}
    {s t q : Bool}

namespace Site

theorem label_at (hh : 0 < h) (r : Fin h) (x : Nat) :
    label hh (pos r x) = r :=
  (pos_label hh (Nat.dvd_refl h) r x).trans (Fin.ext (Nat.mod_eq_of_lt r.isLt))

theorem first_hit (hn : 0 < n) (hh : 0 < h) (size : u₀+a = a1 false n*h)
    (j j' : Fin (rounded false n w)) (r r' : Fin h) (q e : Bool)
    (x : Local false q n) (z : Local false e n)
    (nz : (((firstMove K hn hh size).routed hn w).step q).maps.right
      (firstChild hn size (ready_rounded false n w) j r q x)
      (here (Nat.succ_mul n h).symm r' z.2,
       unrouted hn (ready_rounded false n w) (round_loss hn false w).1
         (coordinate hn ⟨e,z.1⟩,j')) ≠ 0) :
    j = j' ∧ r = r' := by
  let hv := ready_rounded false n w
  let u := firstChild hn size hv j r q x
  have he := (first_reader (K:=K) hn hh size hh (Nat.dvd_refl h) q u _ _ nz).2
  have hres : (branchLabel h q).run r = label hh u.1.val := by
    cases q
    · exact (label_at hh r _).symm
    · exact (label_at hh r.rev _).symm
  have hp : (PackedBranch.Parallel.posted hv q u).2 = j := by
    cases q
    · exact congrArg Prod.snd (posted_at hn hv false j x.2 (Copies.major hn x.1)
        (atDegree r (Copies.minor hn x.1)))
    · exact congrArg Prod.snd (posted_at hn hv true j x.2 (0 : Fin 1)
        (Fin.cast size.symm (atDegree r.rev x.1)))
  have eq : (branchLabel h q).run (label hh (pos r' z.2.val)) = label hh u.1.val := he
  rw [label_at] at eq
  refine ⟨?_,(branchLabel h q).injective (hres.trans eq.symm)⟩
  apply Classical.byContradiction
  intro ne
  apply nz
  rw [Split.routed,Split.wired_right,column_at]
  rw [show (MultiTensor.delta (K:=K) (PackedBranch.Parallel.posted hv q u).2 j') = 0 by
    rw [hp]; exact ite_eq_right ne,Semiring.mul_zero]

theorem second_hit (hn : 0 < n) (hh : 0 < h) (size : b+a = n*h)
    (j j' : Fin (rounded true n w)) (r r' : Fin h) (q e : Bool)
    (x : Local true q n) (z : Local true e n)
    (len : b+h+a = (n+1)*h)
    (nz : (((secondMove K hn hh size).routed hn w).step q).maps.out
      (secondChild hn size (ready_rounded true n w) j r q x)
      (here len r' z.2,
       unrouted hn (ready_rounded true n w) (round_loss hn true w).1
         (coordinate hn ⟨e,z.1⟩,j')) ≠ 0) :
    j = j' ∧ r = r' := by
  let hv := ready_rounded true n w
  let u := secondChild hn size hv j r q x
  have he := (second_reader (K:=K) hn hh size hh (Nat.dvd_refl h) q u _ _ nz).2
  have hres : (branchLabel h q).run r = label hh u.1.val := by
    cases q
    · exact (label_at hh r _).symm
    · exact (label_at hh r.rev _).symm
  have hp : (PackedBranch.Parallel.posted hv q u).2 = j := by
    cases q
    · exact congrArg Prod.snd (posted_at hn hv false j x.2 (Copies.major hn x.1)
        (Fin.cast size.symm (atDegree r (Copies.minor hn x.1))))
    · exact congrArg Prod.snd (posted_at hn hv true j x.2 (0 : Fin 1) (atDegree r.rev x.1))
  have eq : (branchLabel h q).run (label hh (pos r' z.2.val)) = label hh u.1.val := he
  rw [label_at] at eq
  refine ⟨?_,(branchLabel h q).injective (hres.trans eq.symm)⟩
  apply Classical.byContradiction
  intro ne
  apply nz
  rw [Split.routed,Split.wired_out,column_at]
  rw [show (MultiTensor.delta (K:=K) (PackedBranch.Parallel.posted hv q u).2 j') = 0 by
    rw [hp]; exact ite_eq_right ne,Semiring.mul_zero]

end Site

namespace Safe
variable (f : Rounds D k P) (c : Safe D k) (l : D.Labels)
    (i i' : Fin c.toChoice.active.shape.w) (j j' : Fin c.toChoice.active.shape.v)
    (r r' : c.toChoice.active.site.Residue)


theorem rep_inj (hs : D.second k = s) (h : c.rep j hs = c.rep j' hs) : j = j' :=
  by have e := congrArg Fin.val h; exact Fin.ext e

theorem first_all (hs : D.second k = false)
    (size : u₀+a = a1 false (D.n k)*c.toChoice.active.site.h)
    (q w : Bool) (x : Site.Row D k q) (z : Site.Row D k w)
    (e : f.select l = some c.toChoice) :
    let hn := D.pos k
    let hv := ready_rounded false (D.n k) c.toChoice.activeSize
    let crop := (round_loss hn false c.toChoice.activeSize).1
    let jp := c.rep j hs
    let z' := transport hs z
    (f.split K).map (Layer.delta (c.outgoing f l i j r q x e)) (c.incoming f l i' j' r' w z e) =
      if i = i' then (((firstMove K hn c.toChoice.active.site.positive size).routed hn c.toChoice.activeSize).step q).maps.right
        (Site.firstChild hn size hv jp r.val q (transport hs x))
        (here (Nat.succ_mul _ _).symm r'.val z'.2,unrouted hn hv crop (coordinate hn ⟨w,z'.1⟩,c.rep j' hs)) else 0 := by
  intro hn hv crop jr zr
  by_cases eq : i = i' ∧ j = j' ∧ r = r'
  · obtain ⟨rfl,rfl,rfl⟩ := eq
    rw [ite_eq_left rfl]
    exact c.first_entry f l _ _ _ hs size q w x z e
  have zero : (f.split K).map (Layer.delta (c.outgoing f l i j r q x e)) (c.incoming f l i' j' r' w z e) = 0 :=
    Classical.byContradiction (fun nz => eq (c.support f l i i' j j' r r' q w x z e nz))
  rw [zero]
  split
  · rename_i hi
    symm
    apply Classical.byContradiction
    intro nz
    have hit := Site.first_hit (K:=K) hn c.toChoice.active.site.positive size jr (c.rep j' hs)
      r.val r'.val q w (transport hs x) zr nz
    exact eq ⟨hi,c.rep_inj j j' hs hit.1,Subtype.ext hit.2⟩
  rfl

theorem second_all (hs : D.second k = true)
    (size : b+a = D.n k*c.toChoice.active.site.h)
    (q w : Bool) (x : Site.Row D k q) (z : Site.Row D k w)
    (e : f.select l = some c.toChoice) :
    let hn := D.pos k
    let hv := ready_rounded true (D.n k) c.toChoice.activeSize
    let crop := (round_loss hn true c.toChoice.activeSize).1
    let jp := c.rep j hs
    let z' := transport hs z
    let len : b+c.toChoice.active.site.h+a = (D.n k+1)*c.toChoice.active.site.h := by
      rw [Nat.succ_mul,← size]; omega
    (f.split K).map (Layer.delta (c.outgoing f l i j r q x e)) (c.incoming f l i' j' r' w z e) =
      if i = i' then (((secondMove K hn c.toChoice.active.site.positive size).routed hn c.toChoice.activeSize).step q).maps.out
        (Site.secondChild hn size hv jp r.val q (transport hs x))
        (here len r'.val z'.2,unrouted hn hv crop (coordinate hn ⟨w,z'.1⟩,c.rep j' hs)) else 0 := by
  intro hn hv crop jr zr len
  by_cases eq : i = i' ∧ j = j' ∧ r = r'
  · obtain ⟨rfl,rfl,rfl⟩ := eq
    rw [ite_eq_left rfl]
    exact c.second_entry f l _ _ _ hs size q w x z e
  have zero : (f.split K).map (Layer.delta (c.outgoing f l i j r q x e)) (c.incoming f l i' j' r' w z e) = 0 :=
    Classical.byContradiction (fun nz => eq (c.support f l i i' j j' r r' q w x z e nz))
  rw [zero]
  split
  · rename_i hi
    symm
    apply Classical.byContradiction
    intro nz
    have hit := Site.second_hit (K:=K) hn c.toChoice.active.site.positive size jr (c.rep j' hs)
      r.val r'.val q w (transport hs x) zr len nz
    exact eq ⟨hi,c.rep_inj j j' hs hit.1,Subtype.ext hit.2⟩
  rfl

end Safe
end ThinMatmul.ReaderResidue
