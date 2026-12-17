import RamFlatDeploy

/-! Compile the entire bucket routing to two tables and one list of
shared first inputs. The forward table has one entry per physical
panel lane, including empty lanes. The backward table has one entry
per requested product. -/
namespace ThinMatmul.WordRAM.Flat
open Straight PowerFormula
variable {A Q : Type} [DecidableEq A] [DecidableEq Q]
  {a b k t u v : ℕ} (F : Batched a b k A Q)

namespace Routes

def lane (t : ℕ) (p : A × ℕ) (j : Fin t) : Option Q :=
  let l := Group.bucket F.key F.wires.entries p.1
  if h : p.2*t+j.val < l.length then some l[p.2*t+j.val] else none

def back (ht : 0<t) (q : Q) :=
  (F.whereAt ht q,Group.slot F.key F.wires.entries ht q)

def route (ht : 0<t) : List (A × List (Option Q)) ×
    List (Fin (F.tasks t).length × Fin t) :=
  ((F.tasks t).map fun p => (p.1,List.ofFn (lane F t p)),
   F.wires.entries.map (back F ht))

def left (ht : 0<t) (i : Fin (F.tasks t).length) : A :=
  ((route F ht).1[i.val]'(by simp only [route,List.length_map];exact i.isLt)).1

def forward (ht : 0<t) (i : Fin (F.tasks t).length) (j : Fin t) : Option Q :=
  let p := (route F ht).1[i.val]'(by simp only [route,List.length_map];exact i.isLt)
  p.2[j.val]'(by simp only [p,route,List.getElem_map,List.length_ofFn];exact j.isLt)

def reverse (ht : 0<t) (q : Q) : Fin (F.tasks t).length × Fin t :=
  let i := F.wires.entries.idxOf q
  (route F ht).2[i]'(by
    rw [route,List.length_map];exact List.idxOf_lt_length_iff.mpr (F.wires.covers q))

theorem left_ok (ht : 0<t) : left F ht = fun i => ((F.tasks t).get i).1 := by
  funext i
  simp [left,route]

theorem forward_ok (ht : 0<t) (i : Fin (F.tasks t).length) (j : Fin t) :
    forward F ht i j = lane F t ((F.tasks t).get i) j := by
  simp [forward,route]

theorem reverse_ok (ht : 0<t) : reverse F ht = back F ht := by
  funext q
  have h := List.idxOf_lt_length_iff.mpr (F.wires.covers q)
  simp only [reverse,route,List.getElem_map,List.getElem_idxOf h]

def send (v : ℕ) (ht : 0<t) :
    Straight.Add (Fin v × Q) (Fin (F.tasks t).length × Grid v t) :=
  ⟨[],fun i => (forward F ht i.1 i.2.2).map fun q => Sum.inl (i.2.1,q)⟩

theorem send_ok (v : ℕ) (ht : 0<t) : send F v ht = F.dispatch v t := by
  unfold send Batched.dispatch
  congr 1
  funext p
  rw [forward_ok]
  simp only [lane]
  split <;> rfl

open Copies (minor major)

def build (X : Straight.Add (Grid u v × Grid a b) (Grid u v × A))
    (Y : Straight.Add (Grid b k) Q) (Z : Straight.Add Q (Grid a k))
    (hu : 0<u) (ht : 0<t) (P : MM u v t) : MM (a*u) (b*v) k :=
  let s := Schedule.fin (F.tasks t).length
  let x := X.route (fun i => (Copies.combine i.2.1 i.1.1,Copies.combine i.2.2 i.1.2)) id
  let first := x.seq ((P.x.par s).route (fun j => (j.2,left F ht j.1)) id)
  let y := (Y.par (Schedule.fin v)).route (fun i => (Copies.combine i.2.1 i.1,i.2.2)) id
  let second := y.seq ((send F v ht).seq (P.y.par s))
  let target := fun j : Fin u × Q => ((reverse F ht j.2).1,j.1,(reverse F ht j.2).2)
  let result := (P.z.par s).seq ((Z.par (Schedule.fin u)).route target
    (fun o : Grid (a*u) k => (minor hu o.1,major hu o.1,o.2)))
  Bilinear.package (s.pair P.wires)
    (Dense.distinct_pair _ _ (List.nodup_finRange _) P.nd) first second result

theorem build_ok (X : Straight.Add (Grid u v × Grid a b) (Grid u v × A))
    (Y : Straight.Add (Grid b k) Q) (Z : Straight.Add Q (Grid a k))
    (hu : 0<u) (ht : 0<t) (P : MM u v t) :
    build F X Y Z hu ht P = F.build X Y Z hu ht P := by
  unfold build
  rw [send_ok,left_ok,reverse_ok]
  rfl

end Routes
end ThinMatmul.WordRAM.Flat
