import ThinMatmul.WindowReset

/-!
# Execution and cost across changes of residue classes

The local partitions change between windows. All of the following
identities use the very same padded vector in the global space.
-/
namespace ThinMatmul.WindowPower.Reset
open Lean.Grind Std Layer BlockVariance BlockVariance.Reader
open SpareCopies WindowShear WeightedScan GradedMoments
attribute [local instance] Semiring.natCast
universe u v
variable {K : Type u} [CommRing K] {A : Type v} [Field A] [LE A] [LT A]
    [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] {N r d m : Nat} {S : Type}
    {g : S → A} (z : Reset K N r g) (bias : Bias A) (h : Nat) (hn : 2 ≤ N)

theorem run (v : Vec K (Carrier h r S)) :
    Layer.run (z.tape bias h hn).steps (Carrier.pad h r v) =
    Carrier.pad h r (Carrier.copies h r z.action v) := by
  apply funext
  refine (z.layout (h+1)).all_slots ?_
  intro x i
  have eq := (z.bundle bias h hn).run (Carrier.pad h r v) x
  change Layer.run (z.tape bias h hn).steps _ ∘ (z.layout (h+1)).put x =
    Layer.run (Tape.ofChunk ((z.stage x).compile bias h hn)).steps
      (Carrier.pad h r v ∘ (z.layout (h+1)).put x) at eq
  rw [Tape.chunk_steps,layout,Partition.pad,Stage.one] at eq
  rw [← Function.comp_apply (f := Carrier.pad h r (Carrier.copies h r z.action v)),
    layout,Partition.pad,action,Partition.per_copy]
  exact congrFun eq i

theorem moments (all : Schedule (Carrier (h+1) r S)) (nd : all.entries.Nodup)
    (hd : 0 < d) (few : r ≤ 2*d) (E : Exponential A) (localExp : LocalBounds E) :
    Moments (z.tape bias h hn).inner all (gap A N d) N E := by
  let sx := fun x => slots (h+1) (roots (z.readers x))
  have perm := (z.layout (h+1)).rows_perm sx z.classes all nd
    (fun x => slots_distinct _ (z.readers x)) z.distinct
  exact (z.bundle bias h hn).moments all sx _ perm (fun x =>
    (z.stage x).inner_moments bias h hn hd (by rw [z.count]; exact few) E localExp)

theorem bounded (hd : 0 < d) (many : r ≤ m) :
    Bounded (z.tape bias h hn).inner N (gap A N d) (((N*m+1:Nat):A)*gap A N d) :=
  (z.bundle bias h hn).bounded (fun x =>
    (z.stage x).inner_cap bias h hn hd (by rw [z.count]; exact many))

def sequence : List (Reset K N r g) → Tape K (N^5*N^192) (g ∘ Prod.snd : Carrier (h+1) r S → A)
  | [] => Tape.empty
  | a::l => (a.tape bias h hn).join (sequence l)

def original : List (Reset K N r g) → Op K S
  | [] => id
  | a::l => original l ∘ a.action

variable (ws : List (Reset K N r g))

theorem run_all (v : Vec K (Carrier h r S)) :
    Layer.run (sequence bias h hn ws).steps (Carrier.pad h r v) =
    Carrier.pad h r (Carrier.copies h r (original ws) v) := by
  induction ws generalizing v with
  | nil => rfl
  | cons w ws ih =>
    rw [sequence,Tape.join,Layer.run_append,w.run,ih]
    rfl

theorem tensor (input : Schedule (Carrier h r S)) (t : Nat) :
    power (Layer.run (sequence bias h hn ws).steps) t ∘ liftMap (Carrier.pad h r) t =
    liftMap (Carrier.pad h r) t ∘ power (Carrier.copies h r (original ws)) t := by
  have linear : Linear (Layer.run (sequence bias h hn ws).steps) := by
    rw [← series_eq]; exact series_linear _ _
  exact intertwine input linear (Carrier.linear _ _) (Carrier.inj _ _)
    (run_all bias h hn ws) t

theorem depth :
    (sequence bias h hn ws).steps.length = (6*r+2)*ws.length + (ws.map moves).sum := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    rw [sequence,Tape.join,List.length_append,length,ih,List.length_cons,Nat.mul_succ,
      List.map_cons,List.sum_cons]
    omega

theorem budget_eq : budget (sequence bias h hn ws).inner = 16*ws.length := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    rw [sequence,Tape.sum_join,a.cost,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem times : visits (sequence bias h hn ws).inner = (6*r+10)*ws.length := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    rw [sequence,Tape.join_visits,a.visits_eq,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

end ThinMatmul.WindowPower.Reset
