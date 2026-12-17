import ThinMatmul.PackedBranchCanonical
import ThinMatmul.PackedBranchGroup
import ThinMatmul.PackedBranchTwoMoves

namespace ThinMatmul.PackedBranch.Parallel
open Lean.Grind
open PackedHistory (Batch Rank Active)
open PackedRestriction (Node Tree)
open ReaderSwap (p width mult rounded chunk)
universe u
variable {K : Type u} [CommRing K] {j : Job} {s n : Nat} {second : Bool}

structure Method (K : Type u) [CommRing K] (j : Job) where
  second : Bool
  n : Nat
  pos : 0 < n
  count : p second n = j.p+1
  split : Split K (n+1) (p second n) j.a j.b j.c j.r

namespace Method

def first (K : Type u) [CommRing K] (hn : 0 < n) (hr : 0 < j.r)
    (count : p false n = j.p+1) (size : j.b = n*j.r) : Method K j where
  second := false
  n := n
  pos := hn
  count := count
  split := by
    have e := j.size
    rw [← count,p,Nat.add_mul,size] at e
    rw [size]
    exact firstMove K hn hr (by omega)

def last (K : Type u) [CommRing K] (hn : 0 < n) (hr : 0 < j.r)
    (count : p true n = j.p+1) (size : j.c = n*j.r) : Method K j where
  second := true
  n := n
  pos := hn
  count := count
  split := by
    have e := j.size
    rw [← count,p,Nat.add_mul,size] at e
    change n*j.r+n*j.r = _ at e
    rw [size]
    exact secondMove K hn hr (by omega)

variable (z : Method K j)

def cost (w : Fin j.batch.s → Nat) :=
  (List.ofFn (fun i => capacity z.second z.n (w i))).prod

def give (a : Layout s j) (w : Fin j.batch.s → Nat) (h : Rank j.batch) :=
  (List.ofFn (fun i => cash z.second (Split.bits a.active h i) z.n (w i))).prod

private theorem orient_at (a : Layout s j) (I : Nat) (V : Dots) (q : Nat)
    (f : MultiState.Block j.batch.s) :
    orient j.batch.held j.sw (a.split.config I (dotU j.batch j.sw V) q
      (dotW j.batch j.sw V) f a.rest) = config I (place j.batch V q) (a.axes f) :=
  placed j.batch j.sw I V q _

noncomputable def node (a : Layout s j) (I : Nat) (V : Dots)
    (Q : Nat) (w : Fin j.batch.s → Nat) (room : Q*z.cost w ≤ V j.batch.held) :
    Node ((config I V a.start).tensor K) (fun h => (config I
      (place j.batch V (Q*z.give a w h)) (a.next h)).tensor K) := by
  let f := configurations z.split z.pos I (dotU j.batch j.sw V) Q (dotW j.batch j.sw V)
    a.active w room a.split a.rest
  have b := orientNode j.sw f
  have pre : place j.batch V (V j.batch.held) = V := by
    funext i
    unfold place
    split <;> simp_all
  simp only [orient_at,pre] at b
  exact b

end Method
end ThinMatmul.PackedBranch.Parallel
