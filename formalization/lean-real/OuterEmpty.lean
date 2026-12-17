import OuterGroup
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

open PackedBranch (Group Shapes Dots Fits config trimX)
open PackedBranch.Parallel (Flow)
variable {F G : Shapes t} {V : Dots}

theorem no_keys (s : Schedule S) (source : Ports H (Flow.rows I V F) S)
    (excess : ¬ I ≤ s.size) (x : Fin H × On (Flow.rows I V F)) : False := by
  let j : Fin I ↪ S := {
    toFun i := source (x.1,⟨(i,x.2.val.2),MultiState.scheduled.mpr
      ((MultiState.scheduled (x:=x.2.val)).mp x.2.property)⟩)
    inj' := fun _ _ e => congrArg (fun z => z.2.val.1) (source.injective e) }
  exact excess (by
    simpa only [Schedule.size,Schedule.fin,List.length_finRange] using
      serial_room (Schedule.fin I) s (List.nodup_finRange _) ⟨j⟩)

attribute [local csimp] LiveCap.Computed.Storage.returned_compiled
def emptyFile (hm : 0<m) (pos : 0<w) (I d B : ℕ) :
    {bs : List (List Job)} → {V : Dots} → {F G : Shapes t} →
    (g : Group t w bs V F G) → {A : Type} → (p : A → History (batches bs)) →
    (src : Cells d A (Flow.rows I V F) ↪ S) →
    (∀ _ : Cells d A (Flow.rows I V F), False) → Files hm pos I d B g p src
 | _,_,_,_,.done,_,_,_,_ => ()
 | _,V,F,_,@Group.step _ _ l bs _ _ J _ q _ ok tail,_,p,src,e => by
   let hd := first (l:=l.map Job.batch) (r:=batches bs) p
   let tl := last (l:=l.map Job.batch) (r:=batches bs) p
   let rm := block_room hm q I pos ok
   refine ⟨fun U fit => ?_, emptyFile hm pos I d B tail tl (liftRooms rm hd src) ?_⟩
   · let impossible := fun i => e (includeCells (trimX (IntegralAlgebra.K hm) I F fit) i)
     exact ⟨fun i => False.elim (impossible i),fun i => (impossible i).elim,fun i => (impossible i).elim⟩
   · intro z
     let j := (rm (hd z.2.1.1)).some
     exact e (z.1,z.2.1.1,j ⟨z.2.1.2,z.2.2⟩)
end ThinMatmul.ChainRows.Prefix.Outer
