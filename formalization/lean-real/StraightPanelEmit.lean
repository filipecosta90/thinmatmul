import StraightBuild
import StraightTrayEmit

/-! Route the assigned panel columns by a finite bucket scan. Padding
enters as a zero reference. No search for the composed circuit is needed. -/
namespace ThinMatmul.Straight
open Copies (major minor join_split sum_blocks)
open ScanCircuit (sumOn)
open PacketRecovery (packet_swap)
open PowerFormula
open GroupedRect.Recipe (unpack prepare)
open Panel (number get_number)
variable {A Q : Type} {a b k u v t L R D : Nat}


namespace Batched
variable (F : Batched a b k A Q) [DecidableEq A] [DecidableEq Q]

def dispatch (v t : Nat) : Add (Fin v × Q) (Fin (F.tasks t).length × Grid v t) :=
  ⟨[],fun i =>
    let p := (F.tasks t).get i.1
    let l := Group.bucket F.key F.wires.entries p.1
    if h : p.2*t+i.2.2.val < l.length then some (.inl (i.2.1,l[p.2*t+i.2.2.val])) else none⟩

omit [DecidableEq Q] in
theorem dispatch_eval (Y : Input (Fin v × Q)) (j : Fin (F.tasks t).length × Grid v t) :
    (F.dispatch v t).eval Y j = F.send Y j.1 j.2 := by
  simp only [dispatch,Add.eval,List.foldl_nil,send,Group.pack]
  split <;> rfl

variable (X : Add (Grid u v × Grid a b) (Grid u v × A))
  (Y : Add (Grid b k) Q) (Z : Add Q (Grid a k)) (hu : 0<u) (ht : 0<t) (P : MM u v t)

def build (hu : 0<u) (ht : 0<t) (P : MM u v t) : MM (a*u) (b*v) k :=
  let s := Schedule.fin (F.tasks t).length
  let left := X.route (fun i => (Copies.combine i.2.1 i.1.1,Copies.combine i.2.2 i.1.2)) id
  let first := left.seq ((P.x.par s).route (fun j => (j.2,((F.tasks t).get j.1).1)) id)
  let right := (Y.par (Schedule.fin v)).route (fun i => (Copies.combine i.2.1 i.1,i.2.2)) id
  let second := right.seq ((F.dispatch v t).seq (P.y.par s))
  let target := fun j : Fin u × Q => (F.whereAt ht j.2,j.1,Group.slot F.key F.wires.entries ht j.2)
  let result := (P.z.par s).seq ((Z.par (Schedule.fin u)).route target
    (fun o : Grid (a*u) k => (minor hu o.1,major hu o.1,o.2)))
  Bilinear.package (s.pair P.wires)
    (Dense.distinct_pair _ _ (List.nodup_finRange _) P.nd) first second result

set_option maxHeartbeats 500000 in
theorem build_spec (ok : F.Correct) (eqx : X.eval = F.arrays u v)
    (eqy : Y.eval = F.right) (eqz : Z.eval = F.out) (good : P.Correct) :
    let C := F.build X Y Z hu ht P
    C.Correct ∧ C.products = (F.tasks t).length*P.products ∧
      C.work = (F.tasks t).length * P.work + X.gates.length + v*Y.gates.length + u*Z.gates.length := by
  have valid : ∀ (x : Input (Grid (a*u) (b*v))) (y : Input (Grid (b*v) k)) (o : Grid (a*u) k),
      F.out (fun q => P.calcZ
        (fun i => F.arrays u v (unpack x) (i,((F.tasks t).get (F.whereAt ht q)).1))
        (F.send (fun l : Fin v × Q => F.right (prepare y l.1) l.2) (F.whereAt ht q))
        (minor hu o.1,Group.slot F.key F.wires.entries ht q)) (major hu o.1,o.2) = prodAt x y o := by
    intro x y o
    refine Eq.trans ?_ (F.finish ok (by rw [← eqz]; exact Z.can) hu x y o)
    apply congrArg (fun z => F.out z _)
    funext q
    rw [good]
    apply Panel.total_congr
    intro j _
    rw [sent,task_at]
    rfl
  have aux (y : Input (Grid (b*v) k)) :
      ((Y.par (Schedule.fin v)).route (fun i => (Copies.combine i.2.1 i.1,i.2.2)) id).eval y =
        fun l : Fin v × Q => F.right (prepare y l.1) l.2 := by
    funext i
    simp only [Add.route_eval,Add.par_eval,eqy]
    rfl
  refine ⟨?_,by simp [build,Bilinear.package,Bilinear.products],?_⟩
  · intro x y o
    simp only [build,Bilinear.package_eval,Add.seq_eval,Add.route_eval,Add.par_eval,
      dispatch_eval,Function.comp_apply,id,eqx,aux,eqz]
    exact valid x y o
  · simp only [build,Bilinear.package,Bilinear.work,Bilinear.products,Add.seq_size,
      Add.par_size,Add.route_size,Schedule.size_fin,Schedule.size_pair,dispatch,List.length_nil,
      Nat.left_distrib,Nat.zero_add]
    ac_rfl

end Batched
end ThinMatmul.Straight
