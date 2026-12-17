import Adaptive
import LiveStack
namespace ThinMatmul.LiveCap.Inventory
open Population (ell r)
open ThinMatmul.Dyadic (level Pair)
open PackedBranch (Job Shapes Dots Plan Layout Pooled returned inputs outputs events events_spec)
open PackedBranch.Parallel (Flow Relabel Frame Method)
open IntegralAlgebra (K)
open IntegralAlgebra.VectorBranch
open Adaptive (cfg)
noncomputable section
variable {m n d s : ℕ} {hm : 0 < m} {jobs : List Job} {F G : Shapes s}
  {V W D : Dots} {q : Plan s jobs F G} {z : Adaptive} {j : Job}
open PackedBranch.Parallel (capacity cash Split Mark)
open ReaderSwap (Digit rounded width)
open PackedHistory (Rank)
variable {P : Type} {t b c v : ℕ}
open PackedBranch.Parallel (packX packY packZ parent offspring before after)
variable (a : Layout s j) (u : Method (K hm) j) (w : Fin s → ℕ) (h : Rank j.batch)

abbrev pre (i : Fin j.batch.s) :=
  parent (K hm) u.second u.pos (active a w i) j.a j.b j.r

abbrev post (i : Fin j.batch.s) :=
  offspring (K hm) u.second (Split.bits a.active h i) u.n
    (rounded u.second u.n (active a w i)) j.a j.b j.c

abbrev incoming :=
  before (t:=j.batch) (K hm) u.second u.pos j.a j.b j.r (active a w)

abbrev outgoing :=
  after (K hm) u.second u.n j.a j.b j.c (active a w) a.active h

theorem inputs :
    Tags (T:=pre a u w) (R:=fun i => Glyph u × Fin (active a w i))
      (fun _ => ⟨fun x => x.1.val,fun x => x.1.val,fun x => x.1.val,
        fun x => x.2,fun x => x.2⟩)
      (incoming a u w) (take a u w) := by
  apply assembled_tags
  intro i
  exact ⟨fun _ => rfl,fun _ => ⟨rfl,rfl⟩,fun _ => ⟨rfl,rfl⟩⟩

theorem outputs :
    Tags (T:=post a u w h) (R:=fun i => Mark u.second (Split.bits a.active h i) u.n
      (rounded u.second u.n (active a w i)))
      (fun _ => ⟨fun x => x.1.val,fun x => x.1.val,fun x => x.1.val,
        fun x => x.2,fun x => x.2⟩)
      (outgoing a u w h) (give a u w h) := by
  apply assembled_tags
  intro i
  apply castAtomTags
  · by_cases f : a.active.labels h i = 3 <;> simp [MultiState.child,MultiState.Block.active,
      Interpolate.sourceLength,Interpolate.targetLength,PackedBranch.Parallel.packetShape,Split.bits,f]
  · exact ⟨fun _ => rfl,fun _ => ⟨rfl,rfl⟩,fun _ => ⟨rfl,rfl⟩⟩

theorem beforeX (x : ∀ i, (pre a u w i).X) :
    (incoming a u w).x.degree (packX j.batch.s (T:=pre a u w) x) = (fun i => (x i).1.val) :=
  (inputs a u w).x x

theorem beforeY (x : ∀ i, (pre a u w i).Y) :
    (incoming a u w).y.degree (packY j.batch.s (T:=pre a u w) x) = (fun i => (x i).1.val) ∧
      (incoming a u w).y.tag (packY j.batch.s (T:=pre a u w) x) = take a u w (fun i => (x i).2) :=
  (inputs a u w).y x

theorem beforeZ (x : ∀ i, (pre a u w i).Z) :
    (incoming a u w).z.degree (packZ j.batch.s (T:=pre a u w) x) = (fun i => (x i).1.val) ∧
      (incoming a u w).z.tag (packZ j.batch.s (T:=pre a u w) x) = take a u w (fun i => (x i).2) :=
  (inputs a u w).z x

theorem afterX (x : ∀ i, (post a u w h i).X) :
    (outgoing a u w h).x.degree (packX j.batch.s (T:=post a u w h) x) = (fun i => (x i).1.val) :=
  (outputs a u w h).x x

theorem afterY (x : ∀ i, (post a u w h i).Y) :
    (outgoing a u w h).y.degree (packY j.batch.s (T:=post a u w h) x) = (fun i => (x i).1.val) ∧
      (outgoing a u w h).y.tag (packY j.batch.s (T:=post a u w h) x) = give a u w h (fun i => (x i).2) :=
  (outputs a u w h).y x

theorem afterZ (x : ∀ i, (post a u w h i).Z) :
    (outgoing a u w h).z.degree (packZ j.batch.s (T:=post a u w h) x) = (fun i => (x i).1.val) ∧
      (outgoing a u w h).z.tag (packZ j.batch.s (T:=post a u w h) x) = give a u w h (fun i => (x i).2) :=
  (outputs a u w h).z x

end
end ThinMatmul.LiveCap.Inventory
