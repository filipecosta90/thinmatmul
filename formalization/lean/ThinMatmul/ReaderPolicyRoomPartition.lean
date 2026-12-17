import ThinMatmul.ReaderPolicyRoomJoint
import ThinMatmul.WindowPartition

/-!
# Decomposing the full monomial axes into local reader parts

A physical position has no residue field. Its monomial coordinate
determines that field uniquely. The bijection operates independently
at each occurrence of a root, leaving outside coordinates fixed.
-/
namespace ThinMatmul.ReaderPolicy
open Lean.Grind WindowPower ReaderResidue BlockVariance BlockVariance.Reader
universe u
variable {K : Type u} [CommRing K] {N : Nat}

namespace Residues
variable {S T X Y : Type} {I : X → Type} {J : Y → Type}

def pair (p : Partition S I) (q : Partition T J) :
    Partition (S × T) (fun z : X × Y => I z.1 × J z.2) where
  put z j := (p.put z.1 j.1,q.put z.2 j.2)
  get s := ⟨((p.get s.1).1,(q.get s.2).1),((p.get s.1).2,(q.get s.2).2)⟩
  left z j := by rw [p.left,q.left]
  right s := Prod.ext (p.right _) (q.right _)

def outside (Z : Type) (p : Partition S I) :
    Partition (Z × S) (fun u : Z × X => I u.2) where
  put z j := (z.1,p.put z.2 j)
  get s := ⟨(s.1,(p.get s.2).1),(p.get s.2).2⟩
  left z j := by rw [p.left]
  right s := Prod.ext rfl (p.right _)

def rename (e : Iso S T) (p : Partition S I) : Partition T I where
  put z j := e.run (p.put z j)
  get s := p.get (e.undo s)
  left z j := by rw [e.left,p.left]
  right s := by rw [p.right,e.right]

def change (p : Shape N) (t : Fin p.d) : Shape N := { p with t := t }

abbrev Place (D : Type) (p : Shape N) := D × Fin p.v × Fin p.w × Fin p.L

def localPart (D : Type) (p : Shape N) :
    Partition (Place D p) (fun t : Fin p.d => Sigma (fun _ : D => (change p t).Point)) where
  put _ j := (j.1,j.2.1,j.2.2.1,j.2.2.2.val)
  get s := ⟨label p.positive s.2.2.2.val,⟨s.1,s.2.1,s.2.2.1,⟨s.2.2.2,rfl⟩⟩⟩
  left t j := by
    change Sigma (fun _ : D => Fin p.v × Fin p.w × {i : Fin p.L // label p.positive i.val = t}) at j
    obtain ⟨x,y,z,i,e⟩ := j
    change label p.positive i.val = t at e
    subst t
    rfl
  right _ := rfl

def Keys : List (Shape N) → Type
  | [] => Unit
  | p::ps => Fin p.d × Keys ps

def all : (ps : List (Shape N)) → Schedule (Keys ps)
  | [] => ⟨[()],fun _ => List.mem_cons_self⟩
  | p::ps => (Schedule.fin p.d).pair (all ps)

theorem distinct (ps : List (Shape N)) : (all ps).entries.Nodup := by
  induction ps with
  | nil => exact .cons (fun _ mem => (List.not_mem_nil mem).elim) .nil
  | cons p ps ih => exact Dense.distinct_pair _ _ (List.nodup_finRange _) ih

def ref : (ps : List (Shape N)) → Keys ps
  | [] => ()
  | p::ps => (p.t,ref ps)

def shapes : (ps : List (Shape N)) → Keys ps → List (Shape N)
  | [],_ => []
  | p::ps,t => change p t.1 :: shapes ps t.2

theorem count (ps : List (Shape N)) (x : Keys ps) : (shapes ps x).length = ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [shapes,List.length_cons,List.length_cons,ih]

def Physical (D : Type) : List (Shape N) → Type
  | [] => Unit
  | p::ps => Place D p × Physical D ps

open DyadicBlock.Dual
variable (K : Type u) [CommRing K]
    (b : Nat) (bands : List Nat) (hn : 2 ≤ N) (hr : 2^b ≤ N)

def split : (ps : List (Shape N)) →
    Partition (Physical (alphabet b bands hr).Labels ps)
      (fun x : Keys ps => Space (make K b bands hn hr (shapes ps x)))
  | [] => ⟨fun _ _ => (),fun _ => ⟨(),()⟩,fun x y => by cases x; cases y; rfl,fun _ => rfl⟩
  | p::ps => pair (localPart (alphabet b bands hr).Labels p) (split ps)

end Residues
end ThinMatmul.ReaderPolicy
