import OuterLift
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4800
set_option cleanup.letToHave false
namespace ThinMatmul.ChainRows.Prefix.Outer
open IntegralAlgebra
open IntegralAlgebra.VectorBranch (On Fixed Selected)
open IntegralAlgebra.Initial.Replay.GradeMeter (Bill)
open PackedHistory (History Batch)
open PackedBranch (Job batches)
open HistoryCost
open SingleRun (ranks)
open Cascade.Compile (Poly)
variable {A X Y Z U S : Type} {N B H I d m r n t R K w v : ℕ}
  {xs : List X} {ys : List Y} {l : List Batch} {bs : List (List Job)}

theorem count_mono {a b c : ℕ} (ha : a ≤ H) (hb : b ≤ R) (hc : c ≤ B) :
    count a b c ≤ count H R B := by
  unfold count
  gcongr

theorem count_poly {a b c : ℕ → ℕ} (ha : Poly a) (hb : Poly b) (hc : Poly c) :
    Poly (fun x => count (a x) (b x) (c x)) := by
  have k := Poly.constant
  exact ((((k 44).mul ha).mul hb).mul ((((k 2).mul ha).add (k 1)).power 2) |>.add
    ((k 10).mul ((hb.add hc).add (k 1)))).add (((k 6).mul hc).add (k 5))

variable {src : Cells d A xs ↪ S}

theorem list_bound (all : Schedule S) (src : Cells d A xs ↪ S)
    (nx : xs.Nodup) (i : Fin d) (a : A) : xs.length ≤ all.size := by
  let p : On xs ↪ S := ⟨fun x => src (i,a,x),fun _ _ h =>
    congrArg (fun z => z.2.2) (src.injective h)⟩
  simpa only [keys,List.length_attach,Schedule.size] using
    serial_room (keys xs) all nx.attach ⟨p⟩

def Built.advance [DecidableEq X] [DecidableEq Y] (b : Built src N)
    (all : Schedule S) (ok : Room l xs ys) (p : A → History l) (nx : xs.Nodup) (ny : ys.Nodup)
    (h : height l ≤ H) (k : ranks l ≤ R) :
    Built (liftRooms ok p src) (N+count H R all.size+4) where
  read z :=
    let a := pick ok nx ny (p z.2.1.1) z.2.1.2 z.2.2
    let q := b.read (z.1,z.2.1.1,a.out)
    ⟨q.out,q.fee+a.fee+4⟩
  ok z := by simp only [b.ok,(pick_eq ok nx ny _ _ _).1]; rfl
  bound z := Nat.add_le_add_right (Nat.add_le_add (b.bound _)
    ((pick_eq ok nx ny _ _ _).2.trans (count_mono h k (list_bound all src nx z.1 z.2.1.1)))) _

open PackedBranch (Shapes Dots Fits config trimX)
open PackedBranch.Parallel (Flow)

def Built.crop {U V : Dots} {F : Shapes t} {hm : 0<m}
    {p : Cells d A (Flow.rows I V F) ↪ S}
    (b : Built p N) (fit : Fits U V) :
    Built ((includeCells (trimX (IntegralAlgebra.K hm) I F fit)).trans p) (N+12) where
  read z :=
    let i := z.2.2.val
    let x : MultiState.Coord I (V 2) (V 1) t :=
      (i.1,Fin.castLE (fit 2) i.2.1,Fin.castLE (fit 1) i.2.2.1,i.2.2.2)
    let q := b.read (z.1,z.2.1,⟨x,(trimX (IntegralAlgebra.K hm) I F fit z.2.2).property⟩)
    ⟨q.out,q.fee+12⟩
  ok _ := b.ok _
  bound _ := Nat.add_le_add_right (b.bound _) _
end ThinMatmul.ChainRows.Prefix.Outer
