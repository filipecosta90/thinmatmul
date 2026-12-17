import OuterFirst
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


/-- Per-block addresses in exactly the recursive order of
RunsBlocks.selected and RunsParallel.append. A crop can take any
rectangle supplied by a successful selector. -/
def Files (hm : 0 < m) (pos : 0 < w) (I d B : ℕ) :
    {bs : List (List Job)} → {V : Dots} → {F G : Shapes t} →
    Group t w bs V F G → {A : Type} → (A → History (batches bs)) →
    (Cells d A (Flow.rows I V F) ↪ S) → Type
 | _,_,_,_,.done,_,_,_ => Unit
 | _,V,F,_,@Group.step _ _ l bs _ _ _ _ q _ ok tail,_,p,src =>
   let hd := first (l:=l.map Job.batch) (r:=batches bs) p
   let tl := last (l:=l.map Job.batch) (r:=batches bs) p
   let room := block_room hm q I pos ok
   (∀ U : Dots, ∀ fit : Fits U V,
     Built ((includeCells (trimX (IntegralAlgebra.K hm) I F fit)).trans src) B) ×
     Files hm pos I d B tail tl (liftRooms room hd src)

theorem split_budget (l r : List Batch) (h : height (l++r) ≤ H) (k : ranks (l++r) ≤ R) :
    height l ≤ H ∧ ranks l ≤ R ∧ height r ≤ H ∧ ranks r ≤ R := by
  have a := height_append l r
  have a₁ : 1 ≤ height l := Nat.succ_pos _
  have a₂ : 1 ≤ height r := Nat.succ_pos _
  rw [show ranks (l++r) = ranks l * ranks r by simp [ranks]] at k
  exact ⟨by omega,(Nat.le_mul_of_pos_right _ (ranks_pos r)).trans k,
    by omega,(Nat.le_mul_of_pos_left _ (ranks_pos l)).trans k⟩

attribute [local csimp] LiveCap.Computed.Storage.returned_compiled
def construct (hm : 0<m) (pos : 0<w) (I d B H R : ℕ) (s : Schedule S) :
    {bs : List (List Job)} → {V : Dots} → {F G : Shapes t} →
    (g : Group t w bs V F G) → {A : Type} → (p : A → History (batches bs)) →
    {src : Cells d A (Flow.rows I V F) ↪ S} → {N : ℕ} → Built src N →
    height (batches bs) ≤ H → ranks (batches bs) ≤ R →
    N+bs.length*(count H R s.size+4)+12 ≤ B → Files hm pos I d B g p src
 | _,_,_,_,.done,_,_,_,_,_,_,_,_ => ()
 | _,V,F,_,@Group.step _ _ l bs _ _ J _ q _ ok tail,_,p,src,N,y,h,k,budget => by
   let hd := first (l:=l.map Job.batch) (r:=batches bs) p
   let tl := last (l:=l.map Job.batch) (r:=batches bs) p
   obtain ⟨hl,kl,hr,kr⟩ := split_budget (l.map Job.batch) (batches bs) h k
   rw [List.length_cons,Nat.succ_mul] at budget
   let b := y.advance s (block_room hm q I pos ok) hd
     (MultiState.Config.distinct (K:=IntegralAlgebra.K hm) (config I V F)).1
     (MultiState.Config.distinct (K:=IntegralAlgebra.K hm) (config I _ J)).1 hl kl
   exact ⟨fun _ fit => (y.crop (hm:=hm) fit).widen (by omega),
     construct hm pos I d B H R s tail tl b hr kr (by omega)⟩
end ThinMatmul.ChainRows.Prefix.Outer
