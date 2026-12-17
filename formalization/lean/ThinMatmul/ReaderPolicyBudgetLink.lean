import ThinMatmul.ReaderPolicyPaddingTags
import ThinMatmul.ReaderPolicyBudget
import ThinMatmul.PackedLink

/-!
# Placing the original histories on the padded clock

The split clock has positions for the inactive batches. The input
uses the original group test, original positions and residue tags,
and only the original list of histories. Padding is internal to the
window implementation.
-/
namespace ThinMatmul.ReaderPolicy.Padding
open Lean.Grind PackedHistory
variable {R : Type} {s : Nat} {l l' : List Batch} (p : Padding l l')

theorem all_lift : (all l).map p.lift = all l' := by
  induction p with
  | nil => rfl
  | keep b p ih =>
    rw [all,all,← ih]
    simp only [PackedDigit.cross,List.map_flatMap,List.map_map,Function.comp_def,lift]
  | skip leg p ih =>
    rw [all,← ih]
    have one : List.finRange (vacant leg).M = [only leg] := rfl
    simp only [PackedDigit.cross,one,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.map_map,Function.comp_def]
    rfl

theorem natural (P : Policy (Fin s) l) :
    PackedLink.natural (p.policy P) = p.policy (PackedLink.natural P) := by
  induction p with
  | nil => rfl
  | keep b p ih =>
    obtain ⟨A,P⟩ := P
    rw [policy,PackedLink.natural,PackedLink.natural,policy]
    exact Prod.ext rfl (funext fun u => ih (P _))
  | skip leg p ih =>
    rw [policy,PackedLink.natural,policy]
    exact Prod.ext rfl (funext fun _ => ih P)

theorem branches_iff (a : Fin 3) (x y : Bits R) (P : Policy R l) (w : History l)
    (u v : Nat) (same : ∀ i, x (u + p.time i) = y (v+i)) :
    Branches a x (p.policy P) (p.lift w) u ↔ Branches a y P w v := by
  induction p generalizing u v with
  | nil => exact Iff.rfl
  | keep b p ih =>
    obtain ⟨A,P⟩ := P
    obtain ⟨r,w⟩ := w
    have here : x u = y v := same 0
    have later : ∀ i, x (u+1+p.time i) = y (v+1+i) := by
      intro i
      rw [show u+1+p.time i = u+(p.time i+1) by omega,show v+1+i = v+(i+1) by omega]
      exact same (i+1)
    rw [policy,lift,Branches,Branches,here,ih (P (A.exchange r)) w _ _ later]
  | skip leg p ih =>
    have later : ∀ i, x (u+1+p.time i) = y (v+i) := by
      intro i
      rw [show u+1+p.time i = u+(p.time i+1) by omega]
      exact same i
    rw [policy,lift,Branches,ih _ _ _ _ later]
    exact ⟨fun e => e.2,fun e => ⟨fun _ z hz => (List.not_mem_nil hz).elim,e⟩⟩

end ThinMatmul.ReaderPolicy.Padding

namespace ThinMatmul.ReaderPolicy
open Lean.Grind PackedHistory
open PackedRestriction (Tag Slot Dot Dimensions insertRow returning)
open BlockVariance BlockVariance.Reader WindowShear SpareCopies Panel
open PackedBranch (Group Job Dots Shapes batches)
universe u
variable {K : Type u} [CommRing K] {N s B H : Nat} {l : List (Reader K N)}
    {V : Dots} {blocks : List (List Job)} {F G : Shapes s} {bs : List Batch}

namespace Padding
noncomputable section
open Classical
variable (p : Padding (batches blocks) bs) (s₀ : Setup l) (g : Group s H blocks V F G)
    (a : Fin 3) (t : Tag (batches blocks) × Slot) (n : Nat) (L : Dimensions)
    (data : History (batches blocks) → Dot → Vec K (Space l))

def vector (B : Nat) (w : History (batches blocks)) : Vec K (Space l) := fun z =>
  if PackedLink.groupTest a (s₀.layout.bits (coordLabels (roots l) z) ∘ p.time) g w 0 then
    total (returning n L a) (fun d => insertRow B a w d t * data w d z) else 0

def input (B : Nat) : Vec K (Space l) :=
  fun z => total (all (batches blocks)) (fun w => p.vector s₀ g a t n L data B w z)

theorem vector_eq (B : Nat) (w : History (batches blocks)) :
    p.vector s₀ g a t n L data B w =
      PackedLink.vector B s₀ (p.policy g.policy) a (p.tag t.1,t.2) n L
        (data ∘ p.forget) (p.lift w) := by
  funext z
  unfold vector PackedLink.vector PackedLink.weight
  have e (x : Bits Nat) : Branches a x (p.policy (PackedLink.natural g.policy)) (p.lift w) 0 ↔
      Branches a (x ∘ p.time) (PackedLink.natural g.policy) w 0 :=
    p.branches_iff _ _ _ _ _ _ _ (fun i => by simp)
  simp only [PackedLink.group_iff,PackedRestriction.locate,PackedLink.classes_iff,p.natural,
    e,Function.comp_apply,p.left,p.insert_eq]
  split
  · rfl
  · simp only [Semiring.zero_mul,total_zero]

theorem input_eq (B : Nat) :
    p.input s₀ g a t n L data B =
      PackedLink.together B s₀ (p.policy g.policy) a (p.tag t.1,t.2) n L (data ∘ p.forget) := by
  funext z
  unfold input PackedLink.together
  rw [← p.all_lift,Panel.total_map]
  exact total_congr _ (fun w _ => congrFun (p.vector_eq s₀ g a t n L data B w) z)

theorem selection (hb : 4 ≤ B) (z : Space l) :
    (∀ data, p.input s₀ g a t n L data B z = 0) ∨
      ∃ w, ∃ d ∈ returning n L a, ∀ data, p.input s₀ g a t n L data B z = data w d z := by
  simp only [input_eq]
  rcases PackedLink.selection s₀ (p.policy g.policy) a (p.tag t.1,t.2) n L hb z with
      h | ⟨w,d,mem,h⟩
  · exact .inl fun data => h (data ∘ p.forget)
  · exact .inr ⟨p.forget w,d,mem,fun data => h (data ∘ p.forget)⟩

theorem stage (hb : 4 ≤ B)
    (r : (PackedLink.atSlot s₀ B (p.policy g.policy) a t.2).control.Cuts) :
    let S := PackedLink.atSlot s₀ B (p.policy g.policy) a t.2
    let E := p.input s₀ g a t n L data B
    S.keep E = E ∧ Stage.original r.stages E =
      fun z => total (all (batches blocks)) (fun w =>
        S.branch (p.lift w) (p.vector s₀ g a t n L data B w) z) := by
  dsimp only
  rw [p.input_eq]
  refine ⟨PackedLink.placed_keep hb s₀ (p.policy g.policy) a (p.tag t.1,t.2) n L (data ∘ p.forget),?_⟩
  rw [PackedLink.stage hb s₀ (p.policy g.policy) a (p.tag t.1,t.2) n L (data ∘ p.forget) r]
  funext z
  rw [← p.all_lift,Panel.total_map]
  exact total_congr _ (fun w _ => by rw [p.vector_eq])

end
end Padding
end ThinMatmul.ReaderPolicy

namespace ThinMatmul.ReaderPolicy.DyadicBlock.Budget
open Lean.Grind PackedHistory
universe u
variable {K : Type u} [CommRing K] {N d b k s B : Nat} {l l' : List Batch}
    (w : Budget K N d b k)

/-- All roots of a run use the same four ticks per visit. The adaptive
active lists need only fit the root array and the padded clock. -/
theorem covers_policy (P : Policy (Fin s) l) (leg : Fin 3) (roots : s ≤ 2*d)
    (fits : l.length ≤ w.durations.sum) (v : History l) :
    w.setup.layout.Covers leg (PackedLink.natural P) v := by
  rw [w.timed]
  rw [w.duration_total] at fits
  apply Dual.covers K b w.bands.reverse w.hn w.hr w.ps leg _ _ fits
  intro t f he r hr
  have eq := PackedLink.ideal_nat P v [] t
  change ideal (PackedLink.natural P) v [] t = _ at eq
  rw [eq] at he
  obtain ⟨g,_,rfl⟩ := Option.map_eq_some_iff.mp he
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr.2
  rw [w.len]
  exact Nat.lt_of_lt_of_le i.isLt roots

/-- The one-family clock recovers the original, unpadded history
from its held integers and reader classes, even for adaptive batches. -/
theorem unique_history (hb : 4 ≤ B) (columns : PackedHistory.Columns)
    (p : Padding l l') (P : Policy (Fin s) l) (leg : Fin 3)
    (roots : s ≤ 2*d) (fits : l'.length ≤ w.durations.sum) (v x : History l)
    (held : numbers B columns v leg = numbers B columns x leg)
    (eq : w.setup.layout.encoded (PackedLink.natural (p.policy P)) (p.lift v) =
      w.setup.layout.encoded (PackedLink.natural (p.policy P)) (p.lift x)) :
    v = x := by
  have cover := w.covers_policy (p.policy P) leg roots fits
  apply p.injective
  exact w.setup.layout.unique hb columns leg _ _ _ (cover _) (cover _)
    (by rw [p.numbers_lift,p.numbers_lift]; exact held) eq

end ThinMatmul.ReaderPolicy.DyadicBlock.Budget
