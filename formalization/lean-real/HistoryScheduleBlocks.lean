import HistorySchedule
import WindowXSelected
/-! Per-block list assembly and prices. Each input lookup is charged
`lookup`; constructing the new dependent pairs and links is charged even
when the same selected ranks occur for several different passive keys.
The scheduled lists are already duplicate free, so normalization by
`collect` can be omitted in an implementing generator. -/
set_option maxHeartbeats 700000
namespace ThinMatmul.ChainRows.Prefix.HistoryCost
open IntegralAlgebra
open IntegralAlgebra.VectorBranch (Fixed Selected)
open Recover (selectedList fixedDec)
open PackedHistory (History Batch all)
open PackedBranch (batches Job)
open SingleRun (ranks)
open LiveCap.Computed.Unrank

variable {A : Type} {l r : List Batch} {bs : List (List Job)}

theorem selected_nd {X : Type} (p : X → Prop) [DecidablePred p] (ys : List X) (h : ys.Nodup) :
    (selectedList p ys).Nodup := by
  have sub : ((selectedList p ys).map Subtype.val).Sublist ys := by
    induction ys with
    | nil => exact List.Sublist.refl _
    | cons y ys ih =>
      have a := ih (List.nodup_cons.mp h).2
      by_cases hy : p y
      · simpa only [selectedList,List.filterMap_cons,dite_eq_left hy,List.map_cons] using
          a.cons_cons y
      · simpa only [selectedList,List.filterMap_cons,dite_eq_right hy] using a.cons y
  exact List.Nodup.of_map _ (h.sublist sub)

theorem choices_nd (x : History l) : (choices x).entries.Nodup :=
  @selected_nd _ _ (fixedDec _ x) _ (PackedHistory.all_nd l)

theorem sigma_nd {X : A → Type} (sa : Schedule A) (t : ∀ i, Schedule (X i))
    (nd : sa.entries.Nodup) (one : ∀ i, (t i).entries.Nodup) :
    (sigmaSchedule sa t).entries.Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · exact fun i _ => (one i).map fun _ _ e => eq_of_heq (Sigma.mk.inj e).2
  · apply List.Pairwise.imp _ nd
    intro a b ne
    apply List.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨k,_,eq⟩ := List.mem_map.mp hy
    exact ne (Sigma.mk.inj eq.symm).1

theorem normalized [DecidableEq A] (s : Schedule A) (nd : s.entries.Nodup) :
    collect s = s := by
  cases s with
  | mk a c =>
    have e : a.dedup = a := List.dedup_eq_self.mpr nd
    simp [collect,e]

theorem more_nd (p : A → History l) (sa : Schedule A) (nd : sa.entries.Nodup) :
    (more p sa).entries.Nodup :=
  sigma_nd sa _ nd (fun i => choices_nd (p i))

theorem sigma_size {X : A → Type} {N : ℕ} (sa : Schedule A) (t : ∀ i, Schedule (X i))
    (small : ∀ i, (t i).size ≤ N) : (sigmaSchedule sa t).size ≤ sa.size * N := by
  change (sa.entries.flatMap _).length ≤ sa.entries.length * N
  induction sa.entries with
  | nil => exact le_of_eq (by simp)
  | cons a xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,
      Nat.succ_mul, Nat.add_comm (xs.length * N)]
    exact Nat.add_le_add (small a) ih

theorem more_size (p : A → History l) (sa : Schedule A) :
    (more p sa).size ≤ sa.size * ranks l :=
  sigma_size _ _ fun i => choices_size (p i)

structure Invoice (X : Type) where
  value : X
  bits : ℕ

/-- Price per rank slot. Includes the single call to the supplied
history getter even when only one rank survives. -/
def rate (h lookup : ℕ) := 44*h*(2*h+1)^2 + lookup + 32

def expandRows (p : A → History l) (lookup : ℕ) : List A → Invoice (List (More p))
  | [] => ⟨[],2⟩
  | a::as =>
    let t := table (p a)
    let r := expandRows p lookup as
    ⟨t.value.map (Sigma.mk a) ++ r.value, r.bits + tariff t + lookup + 10*(t.value.length+1)⟩

theorem expand_eq (p : A → History l) (lookup : ℕ) (xs : List A) :
    (expandRows p lookup xs).value = xs.flatMap (fun i =>
      (choices (p i)).entries.map (Sigma.mk i)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [expandRows,table_eq,ih,List.flatMap_cons]

theorem expand_cost (p : A → History l) (lookup : ℕ) (xs : List A) :
    (expandRows p lookup xs).bits ≤ 2 + xs.length * ranks l * rate (height l) lookup := by
  induction xs with
  | nil => simp [expandRows]
  | cons a xs ih =>
    simp only [expandRows,List.length_cons]
    have h : (table (p a)).value.length ≤ ranks l := by
      rw [table_eq]
      exact choices_size _
    have r := ranks_pos l
    have y := Nat.le_mul_of_pos_left lookup r
    unfold rate at *
    nlinarith only [ih,table_price (p a),h,r,y]

def assemble (p : A → History l) (lookup : ℕ) (sa : Schedule A) :
    Invoice (Schedule (More p)) :=
  let t := expandRows p lookup sa.entries
  ⟨⟨t.value,fun i => by
      dsimp only [t]
      rw [expand_eq]
      exact (more p sa).covers i⟩,t.bits⟩

theorem assemble_more (p : A → History l) (lookup : ℕ) (sa : Schedule A) :
    (assemble p lookup sa).value = more p sa := by
  have ext : ∀ {T : Type} (x y : Schedule T), x.entries = y.entries → x = y :=
    by rintro _ ⟨_,_⟩ ⟨_,_⟩ h; cases h; rfl
  exact ext _ _ (expand_eq ..)

theorem assemble_next [DecidableEq A] (p : A → History l) (lookup : ℕ) (sa : Schedule A)
    (nd : sa.entries.Nodup) :
    (assemble p lookup sa).value = collect (more p sa) :=
  (assemble_more ..).trans (normalized _ (more_nd p sa nd)).symm

theorem assemble_cost (p : A → History l) (lookup : ℕ) (sa : Schedule A) :
    (assemble p lookup sa).bits ≤ 2 + sa.size * ranks l * rate (height l) lookup :=
  expand_cost p lookup sa.entries

end ThinMatmul.ChainRows.Prefix.HistoryCost
