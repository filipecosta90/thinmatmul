import ThinMatmul.LayerLayout
import ThinMatmul.IntegralLayersFourier

/-! Clearing a whole tensor of graded shear steps. The common
denominator on each step is one power of the modulus per copy digit
value, independent of the tensor length. -/
namespace ThinMatmul.PackedFourier.X
open Lean.Grind Layer SpareCopies
open IntegralLayers (Coeff Lift coeffs raw exponent)
universe u v w
variable {R : Type u} {K : Type v} [CommRing R] [CommRing K]
  {S T : Type} {P H : Nat} {f : Copies.Hom R K} {L : R}

def Clears (f : Copies.Hom R K) (L : R) (m : Nat) (x : K) :=
  ∃ r : R, f.map r = f.map L ^ m * x

theorem image (f : Copies.Hom R K) (L : R) (m : Nat) (r : R) :
    Clears f L m (f.map r) :=
  ⟨_,(Coeff.integral f L m r).eq⟩

theorem one (f : Copies.Hom R K) (L : R) (m : Nat) : Clears f L m 1 := by
  simpa only [f.one] using image f L m 1

theorem negative {x : K} (h : Clears f L H x) : Clears f L H (-x) := by
  obtain ⟨r,eq⟩ := h
  have e := f.add (-r) r
  refine ⟨-r,?_⟩
  rw [AddCommGroup.neg_add_cancel,f.zero,eq] at e
  grind

def ClearRow (f : Copies.Hom R K) (L : R) (m : Nat) (r : Row K S P) :=
  Clears f L m r.main.2 ∧ ∀ i ∈ r.extra, Clears f L m i.2

def Available (f : Copies.Hom R K) (L : R) (m : Nat) (l : List (Step K S P)) :=
  ∀ g ∈ l, ∀ s, ClearRow f L m (g s)

theorem map_row (r : Row K S P) (q : S → T) (h : ClearRow f L H r) :
    ClearRow f L H (r.map q) := by
  refine ⟨h.1,?_⟩
  intro i hi
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
  exact h.2 e he

open Classical in
noncomputable def take (f : Copies.Hom R K) (L : R) (m : Nat) (x : K) : Coeff f L m :=
  if h : Clears f L m x then ⟨x,h.choose,h.choose_spec⟩ else Coeff.idle f L m

theorem take_raw {x : K} (ok : Clears f L H x) : (take f L H x).raw = x := by
  rw [take,dite_eq_left ok]

noncomputable def compile (f : Copies.Hom R K) (L : R) (m : Nat) (l : List (Step K S P)) :=
  l.map (fun g => (⟨m,fun s => coeffs (take f L m) (g s)⟩ : IntegralLayers.Factor f L S P))

theorem raw_eq {l : List (Step K S P)} (h : Available f L H l) :
    raw (compile f L H l) = l := by
  rw [compile,raw,List.map_map]
  refine List.map_congr_left (g:=id) ?_ |>.trans (List.map_id _)
  intro g hg
  funext s
  have hs := h g hg s
  change coeffs Coeff.raw (coeffs (take f L H) (g s)) = g s
  simp only [coeffs,take_raw hs.1,List.map_map,Function.comp_def]
  have hx : (g s).extra.map (fun a => (a.1,(take f L H a.2).raw)) = (g s).extra := by
    refine List.map_congr_left (g:=id) ?_ |>.trans (List.map_id _)
    intro e he
    rw [take_raw (hs.2 _ he)]
    rfl
  simp only [hx]

theorem count (f : Copies.Hom R K) (L : R) (m : Nat) (l : List (Step K S P)) :
    exponent (compile f L m l) = l.length*m ∧ (compile f L m l).length = l.length := by
  simp [compile,exponent,Function.comp_def,List.map_const',List.sum_replicate_nat]

section Channel
variable {I : Type} [DecidableEq I] {A : Iso K I}
    (u : Lift f L A) (rows : Schedule I) (fit : rows.size ≤ P) (h p : Nat)
include u

theorem up_clear (s : Slots h I) :
    ClearRow f L h ((up A rows fit h p 1).step s) := by
  simp only [up]
  split
  · rename_i hs
    refine ⟨one ..,?_⟩
    intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    have le : s.1.val + 1 ≤ h := hs.1
    have eq := (u.entry false le s.2 i).eq
    rw [Lift.entry_raw] at eq
    simp only [Bool.false_eq_true,ite_false] at eq
    exact ⟨_,by rw [Semiring.one_mul]; exact eq⟩
  · exact ⟨one ..,fun _ h => False.elim (List.not_mem_nil h)⟩

theorem down_clear (s : Slots h I) :
    ClearRow f L h ((down A rows fit h p 1).step s) := by
  simp only [down]
  split
  · refine ⟨one ..,?_⟩
    intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    have le : s.1.val ≤ h := Nat.le_of_lt_succ s.1.isLt
    have eq := (u.entry true le s.2 i).eq
    rw [Lift.entry_raw] at eq
    simp only [ite_true] at eq
    simp only [Ring.neg_mul,Semiring.one_mul]
    exact negative ⟨_,eq⟩
  · exact ⟨one ..,fun _ h => False.elim (List.not_mem_nil h)⟩
end Channel

variable {A : Type w} [CommRing A] [LE A]
  (bias : Bias A) (h p : Nat) (l : List (SpareCopies.Factor K)) (s : Support l P)

theorem shear_clear (dir : Bool) (lifts : ∀ a ∈ l, Nonempty (Lift f L a.A)) :
    Available f L h (shear bias h p 1 dir l s).steps := by
  induction l with
  | nil => exact fun _ h => (List.not_mem_nil h).elim
  | cons a l ih =>
    letI := s.eq a List.mem_cons_self
    let fit := s.size a List.mem_cons_self
    have tail := ih s.tail (fun b hb => lifts b (List.mem_cons_of_mem _ hb))
    obtain ⟨u⟩ := lifts a List.mem_cons_self
    intro g hg z
    simp only [shear,Full.product] at hg
    rcases List.mem_append.mp hg with hg|hg
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hg
      exact map_row _ _ (tail _ hq z.2)
    · obtain rfl := List.mem_singleton.mp hg
      apply map_row
      cases dir
      · exact down_clear u a.rows fit h p z.1
      · exact up_clear u a.rows fit h p z.1

theorem swap_image (f : Copies.Hom R K) (x : cells (h+1) l) :
    ∃ j r, Wire.swaps h p l x = some (j,f.map r) := by
  induction l with
  | nil => exact ⟨(),1,by rw [f.one];rfl⟩
  | cons a l ih =>
    change Slots h a.idx × cells (h+1) l at x
    obtain ⟨j,r,e⟩ := ih x.2
    have neg : f.map (-1) = -1 := by
      have t := f.add (-1) 1
      rw [AddCommGroup.neg_add_cancel,f.zero,f.one] at t
      grind
    refine ⟨((partner p x.1.1,x.1.2),j),(if SpareCopies.left p x.1.1 then -1 else 1)*r,?_⟩
    change Wire.product (Wire.swapWire p) (Wire.swaps h p l) x = _
    simp only [Wire.product,Wire.swapWire,e,f.mul]
    split <;> simp [neg,f.one] <;> rfl

theorem swap_clear (f : Copies.Hom R K) (L : R) :
    Available f L h (Wire.block (P:=P) bias (Wire.swaps h p l)).steps := by
  intro g hg z
  obtain rfl := List.mem_singleton.mp hg
  refine ⟨?_,fun _ he => (List.not_mem_nil he).elim⟩
  change Clears f L h ((Wire.swaps h p l z).getD (z,(0:K))).2
  obtain ⟨i,u,hu⟩ := swap_image h p l f z
  rw [hu]
  exact image f L h u

theorem blocks_clear (lifts : ∀ a ∈ l, Nonempty (Lift f L a.A)) :
    Available f L h (Program.steps (blocks bias h 1 l s)) := by
  intro g hg z
  obtain ⟨b,hb,hm⟩ := List.mem_flatMap.mp hg
  have m (p : Nat) (hb : b ∈ matchingBlocks bias h 1 l s p) : ClearRow f L h (g z) := by
    simp only [matchingBlocks,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl|rfl|rfl
    · exact swap_clear bias h p l f L g hm z
    · exact shear_clear bias h p l s true lifts g hm z
    · exact shear_clear bias h p l s false lifts g hm z
    · exact shear_clear bias h p l s true lifts g hm z
  exact (List.mem_append.mp hb).elim (m 0) (m 1)

end ThinMatmul.PackedFourier.X
