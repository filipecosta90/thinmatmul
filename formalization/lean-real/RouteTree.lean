import RouteBalance
import ThinMatmul.ClockFork

/-! One branch-routing choice per job. Every active rank and both
kinds of plan have exactly their original tensor dimensions. -/
namespace ThinMatmul.PackedBranch.Parallel
open Lean.Grind
open PackedHistory (Batch Rank)
open PackedRestriction (Node Tree)
universe u
variable {K : Type u} [CommRing K] {j : Job} {s : Nat}
  {jobs : List Job} {F G : Shapes s}

structure Issue (K : Type u) [CommRing K] (j : Job) where
  method : Method K j
  lengths : Fin j.batch.s → Nat
  ready : ∀ i, ReaderSwap.chunk method.second method.n ∣ lengths i
  pos : ∀ i, 0 < lengths i

def Issue.fee (z : Issue K j) := z.method.extra z.lengths

theorem prod_pos {l : List Nat} (h : ∀ x ∈ l, 0 < x) : 0 < l.prod := by
  induction l with
  | nil => exact Nat.one_pos
  | cons a l ih =>
    exact Nat.mul_pos (h a List.mem_cons_self) (ih fun x hx => h _ (List.mem_cons_of_mem _ hx))

theorem Issue.fee_pos (z : Issue K j) : 0 < z.fee := by
  apply prod_pos
  intro v hv
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
  exact Nat.mul_pos (Nat.succ_pos _) (z.pos i)

def Method.unit (z : Method K j) : Issue K j where
  method := z
  lengths _ := ReaderSwap.chunk z.second z.n
  ready _ := Nat.dvd_refl _
  pos _ := Nat.mul_pos (ReaderSwap.width_pos (second:=z.second) (branch:=false) z.pos)
      (ReaderSwap.width_pos (second:=z.second) (branch:=true) z.pos)

abbrev Orders (K : Type u) [CommRing K] := ∀ j, Option (Issue K j)

def fee : Option (Issue K j) → Nat
  | none => 1
  | some z => z.fee

theorem fee_pos (m : Option (Issue K j)) : 0 < fee m := by
  cases m with
  | none => exact Nat.one_pos
  | some z => exact z.fee_pos

noncomputable def execute (a : Layout s j) (I : Nat) (V : Dots) :
    (m : Option (Issue K j)) → fee m ∣ V j.batch.held →
    Node ((config I (times V j.before) a.start).tensor K)
      (fun h => (config I (times V j.after) (a.next h)).tensor K)
  | none,_ => a.node K I V
  | some z,h => z.method.funded a I V z.lengths z.ready h

noncomputable def sortBranch (a : Layout s j) (K : Type u) [CommRing K] (I : Nat)
    (V : Dots) (h : Rank j.batch) :
    MultiTensor.Restriction ((config I V (a.next h)).tensor K) ((config I V a.finish).tensor K) :=
  let e := ClockPlan.root_order (ClockPlan.perm_next a h)
  routeRoots K I (Fits.refl _) e.choose_spec.1 e.choose_spec.2

noncomputable def sorted (a : Layout s j) (I : Nat) (V : Dots)
    (m : Option (Issue K j)) (paid : fee m ∣ V j.batch.held) :
    Node ((config I (times V j.before) a.start).tensor K)
      (fun _ : Rank j.batch => (config I (times V j.after) a.finish).tensor K) where
  step h := ((execute a I V m paid).step h).thenDo (sortBranch a K I _ h)
  zero i j k ne x _ y _ z _ :=
    PackedRestriction.continued _ _ _ _ _ _ ((execute a I V m paid).zero i j k ne) x y z

def Paid (orders : Orders K) (jobs : List Job) (V : Dots) :=
  ∀ j ∈ jobs, fee (orders j) ∣ V j.batch.held

theorem Paid.head {orders : Orders K} {V : Dots} (paid : Paid orders (j::jobs) V) :
    fee (orders j) ∣ times V (inputs jobs) j.batch.held :=
  Nat.dvd_mul_right_of_dvd (paid j List.mem_cons_self) _

theorem Paid.tail {orders : Orders K} {V : Dots} (paid : Paid orders (j::jobs) V) :
    Paid orders jobs (times V j.after) :=
  fun i hi => Nat.dvd_mul_right_of_dvd (paid i (List.mem_cons_of_mem _ hi)) _

noncomputable def tree (orders : Orders K) (I : Nat) :
    {jobs : List Job} → {F G : Shapes s} → Plan s jobs F G →
    (V : Dots) → Paid orders jobs V →
    Tree (jobs.map Job.batch) ((config I (times V (inputs jobs)) F).tensor K)
      ((config I (times V (outputs jobs)) G).tensor K)
  | _,_,_,.done π perm eq,V,_ => Tree.leaf (routeRoots K I (Fits.refl _) perm eq)
  | _,_,_,@Plan.fork _ j l G a tail,V,paid => by
      rw [input_step,output_step]
      apply Tree.branch (execute a I (times V (inputs l)) (orders j) paid.head)
      intro h
      have t := tree orders I (tail h) (times V j.after) paid.tail
      rw [shift_step] at t
      exact t
  | _,_,_,@Plan.sort _ j l G a tail,V,paid => by
      rw [input_step,output_step]
      apply Tree.branch (sorted a I (times V (inputs l)) (orders j) paid.head)
      intro _
      have t := tree orders I tail (times V j.after) paid.tail
      rw [shift_step] at t
      exact t

noncomputable def crop (orders : Orders K) (I : Nat) (P : Plan s jobs F G)
    (V : Dots) (paid : Paid orders jobs V) {A B : Dots}
    (room : Fits (times V (inputs jobs)) A) (fit : Fits B (times V (outputs jobs))) :
    Tree (jobs.map Job.batch) ((config I A F).tensor K) ((config I B G).tensor K) :=
  ((tree orders I P V paid).prepend (trim K I F room)).post (fun _ => trim K I G fit)

end ThinMatmul.PackedBranch.Parallel
