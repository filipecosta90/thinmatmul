import ThinMatmul.LayerPhase

/-!
# Composition of cropped transforms

Intermediate coordinates can change type at each pass. A pure
reindexing changes only the current slot function. Repacking the
copy index therefore does not add a tensor stage.
-/
namespace ThinMatmul.Layer
open Lean.Grind
universe u
variable {K : Type u} [Field K] {I J L : Type} {P N t W : Nat}

inductive Chain (K : Type u) [Field K] (I : Type) : Type → Type (max u 1) where
  | start : Chain K I I
  | route {J L : Type} (a : Chain K I J) (f : L → J) : Chain K I L
  | next {J L : Type} (a : Chain K I J) (b : Pass K J L) : Chain K I L

namespace Chain

def eval : {J : Type} → Chain K I J → (I → K) → J → K
  | _, .start => id
  | _, .route a f => fun v => eval a v ∘ f
  | _, .next a b => b.eval ∘ eval a

def count : {J : Type} → Chain K I J → Nat
  | _, .start => 0
  | _, .route a _ => count a
  | _, .next a _ => count a + 1

def Fits : {J : Type} → Chain K I J → Nat → Nat → Nat → Nat → Prop
  | _, .start, _, _, _, _ => True
  | _, .route a _, t, N, P, W => Fits a t N P W
  | _, .next a b, t, N, P, W => Fits a t N P W ∧ b.Fits t N P W

theorem implement (a : Chain K I J) (ht : 0 < t) (room : a.Fits t N P W)
    (src : Fin t → I → Fin N) :
    ∃ (ops : List (Action K (Fin N) P)) (dst : Fin t → J → Fin N),
      ops.length = a.count ∧
      (∀ z ∈ ops, z.width ≤ W ∧ z.slots ≤ N) ∧
      ∀ v u j, Sequence.apply ops v (dst u j) = a.eval (v ∘ src u) j := by
  induction a with
  | start =>
    exact ⟨[],src,rfl,fun _ h => False.elim (List.not_mem_nil h),fun _ _ _ => rfl⟩
  | route a f ih =>
    obtain ⟨ops,dst,len,size,ok⟩ := ih room
    exact ⟨ops,fun u => dst u ∘ f,len,size,fun v u j => ok v u (f j)⟩
  | next a b ih =>
    rw [Fits] at room
    obtain ⟨ops,mid,len,size,ok⟩ := ih room.1
    obtain ⟨op,dst,width,slots,apply⟩ := b.implement ht room.2 mid
    refine ⟨ops++[op],dst,by simp [count,len],?_,?_⟩
    · intro z hz
      rcases List.mem_append.mp hz with h | h
      · exact size z h
      · rw [List.mem_singleton.mp h]; exact ⟨width,slots⟩
    · intro v u j
      have e : Sequence.apply ops v ∘ mid u = a.eval (v ∘ src u) := funext (ok v u)
      rw [Sequence.apply,List.foldl_append]
      change op.apply (Sequence.apply ops v) (dst u j) = _
      rw [apply,e]
      rfl

end Chain
end ThinMatmul.Layer
