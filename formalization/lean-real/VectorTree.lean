import VectorTables

/-! A typed generator for a vector map. As well as all gates and port
functions it supplies the ordered input and output lists used by bridges. -/
set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxHeartbeats 280000
namespace ThinMatmul.RawPort.Vector
open Transpose GroupedRect
universe w
variable {K : Type w} {I J U V O R : Type} {t s k : ℕ}

structure Program (P : Network K I O) (f : ℕ) where
  code : RawCode P f
  inputs : Written P.inputs f
  outputs : Written P.outputs f

namespace Program
variable {P : Network K I O}

def widen (p : Program P t) (h : t ≤ s) : Program P s :=
  ⟨p.code.widen h,p.inputs.widen h,p.outputs.widen h⟩

def adjoint (p : Program P t) : Program P.transpose (t+16) :=
  ⟨p.code.adjoint,p.outputs.widen (Nat.le_add_right ..),p.inputs.widen (Nat.le_add_right ..)⟩

def rename (p : Program P t) (u : Renaming I U) (v : Renaming O V)
    (sendI : Read u.to k) (sendO : Read v.to k) (recvI : Read u.back k) (recvO : Read v.back k) :
    Program (u.rename v P) (t+k+8) where
  code := {
    gates := p.code.gates
    src i := let x := recvI.run i; let y := p.code.src x.1; (y.1,y.2+x.2+8)
    dst j := let x := recvO.run j; let y := p.code.dst x.1; (y.1,y.2+x.2+8)
    cost := p.code.cost
    exact := p.code.exact
    src_ok i := by simp only [recvI.ok,p.code.src_ok];rfl
    dst_ok i := by simp only [recvO.ok,p.code.dst_ok];rfl
    bound := p.code.bound.trans (Nat.mul_le_mul_left _ (by omega))
    src_fee i := Nat.add_le_add_right (Nat.add_le_add (p.code.src_fee _) (recvI.fee _)) _
    dst_fee i := Nat.add_le_add_right (Nat.add_le_add (p.code.dst_fee _) (recvO.fee _)) _ }
  inputs := p.inputs.send u sendI
  outputs := p.outputs.send v sendO

def swap {I J : Type} {P : Network K (I × U) (J × V)} (p : Program P t) :
    Program ((Renaming.swap I U).rename (Renaming.swap J V) P) (t+4+8) :=
  p.rename (Renaming.swap I U) (Renaming.swap J V)
    (Read.swap ..) (Read.swap ..) (Read.swap ..) (Read.swap ..)

/-- Share the old list. If it is empty no enumeration is required.
Otherwise each copy pays for traversing its passive index. -/
def copies {j : Schedule J} [DecidableEq J] (l : Written j s)
    (nd : j.entries.Nodup) (p : Program P t) :
    Program (repeatNetwork j nd P) (t+s+64) where
  inputs := (l.product p.inputs).widen (by omega)
  outputs := (l.product p.outputs).widen (by omega)
  code := {
    gates := match p.code.gates with
      | [] => []
      | g :: gs => l.out.flatMap fun i => (g :: gs).map (tagged i)
    src i := let x := p.code.src i.2; ((i.1,x.1),x.2+8)
    dst i := let x := p.code.dst i.2; ((i.1,x.1),x.2+8)
    cost := p.code.cost + match p.code.gates with
      | [] => 8
      | g :: gs => l.cost + (l.out.length+1)*(gs.length+2)*12
    exact := by
      simp only [repeatNetwork,repeatGates,p.code.exact,l.ok]
      cases P.gates <;> simp
    src_ok i := congrArg (Prod.mk i.1) (p.code.src_ok _)
    dst_ok j := congrArg (Prod.mk j.1) (p.code.dst_ok _)
    src_fee i := by dsimp only;have := p.code.src_fee i.2;omega
    dst_fee i := by dsimp only;have := p.code.dst_fee i.2;omega
    bound := by
      have old := p.code.bound
      have lp := l.paid
      have h := l.pos
      simp only [p.code.exact,repeatNetwork,repeatGates,List.length_flatMap,List.length_map,
        List.map_const',List.sum_replicate_nat,l.ok]
      cases eg : P.gates with
      | nil =>
        rw [eg] at old
        simp only [List.length_nil,Nat.mul_zero,zero_add,one_mul] at old ⊢
        omega
      | cons g gs =>
        rw [eg] at old
        simp only [Schedule.size,List.length_cons] at old lp h ⊢
        have f := Nat.le_mul_of_pos_left (gs.length+1) h
        have v := Nat.le_mul_of_pos_right j.entries.length (Nat.succ_pos gs.length)
        rw [mul_add _ (t+s) 64,mul_add _ t s,← add_assoc]
        exact Nat.add_le_add (Nat.add_le_add (old.trans (Nat.mul_le_mul_right t
          (Nat.succ_le_succ f))) (lp.trans (Nat.mul_le_mul_right s (Nat.succ_le_succ v))))
          (by nlinarith only [f,v]) }

end Program

/-- A bridge uses the concrete schedule and the fees of the two
queries at that entry. The analytic common limit does not appear
in the emitted data. -/
def directLink {P : Network K I O} {Q : Network K O J}
    (p : RawCode P t) (q : RawCode Q s) (xs : List O) (eq : xs = Q.inputs.entries) :
    RawCode (Link.link P Q) (t+s+64) :=
  let pairs := xs.map fun j => (p.dst j,q.src j)
  { gates := p.gates.map (Link.move Sum.inl) ++
      pairs.map (fun x => Gate.add (Sum.inr x.2.1) (Sum.inl x.1.1)) ++
      q.gates.map (Link.move Sum.inr)
    src i := let x := p.src i; (.inl x.1,x.2+8)
    dst j := let x := q.dst j; (.inr x.1,x.2+8)
    cost := p.cost + q.cost + (pairs.map (fun x => x.1.2+x.2.2)).sum +
      (p.gates.length + xs.length + q.gates.length + 1)*64
    exact := by
      dsimp only [pairs]
      rw [eq,List.map_map]
      exact (p.link q).exact
    src_ok i := congrArg Sum.inl (p.src_ok i)
    dst_ok j := congrArg Sum.inr (q.dst_ok j)
    bound := by
      have h := Cascade.Compile.sum_bounded xs (fun o => (p.dst o).2 + (q.src o).2)
        (fun i _ => Nat.add_le_add (p.dst_fee i) (q.src_fee i))
      dsimp only [pairs]
      rw [List.map_map]
      refine (Nat.add_le_add (Nat.add_le_add le_rfl h) le_rfl).trans ?_
      rw [eq]
      exact (p.link q).bound
    src_fee i := (p.link q).src_fee i
    dst_fee j := (p.link q).dst_fee j }

namespace Program

/-- Include the ordered input schedule in the charge for each bridge. -/
def serial {P : Network K I O} {Q : Network K O J} (p : Program P t) (q : Program Q s) :
    Program (Link.link P Q) (t+s+64+s) :=
  let a := directLink p.code q.code q.inputs.out q.inputs.ok
  { inputs := p.inputs.widen (by omega)
    outputs := q.outputs.widen (by omega)
    code := {
      gates := a.gates
      src := a.src
      dst := a.dst
      cost := a.cost + q.inputs.cost
      exact := a.exact
      src_ok := a.src_ok
      dst_ok := a.dst_ok
      src_fee i := (a.src_fee i).trans (Nat.le_add_right ..)
      dst_fee i := (a.dst_fee i).trans (Nat.le_add_right ..)
      bound := by
        rw [mul_add _ _ s]
        refine Nat.add_le_add a.bound (q.inputs.paid.trans
          (Nat.mul_le_mul_right _ ?_))
        simp only [Schedule.size,Link.link,List.length_append,List.length_map]
        omega } }

end Program
end ThinMatmul.RawPort.Vector
