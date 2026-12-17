import ThinMatmul.PackedRestrictionTags

/-!
Finite boxes of convolution indices. Column i has a public length
on each leg. Outside the box the index function is fixed to zero.
-/
namespace ThinMatmul.PackedRestriction
open MultiTensor PackedHistory
open PackedDigit (cross)
variable {d B : Nat} {l : List Batch} {L : Nat → Nat} {u : Row}

def put (i : Nat) (u : Row) (v : Nat) : Row :=
  fun j => if j = i then v else u j

def box (L : Nat → Nat) : Nat → List Row
  | 0 => [fun _ => 0]
  | i+1 => (cross (box L i) (List.range (L i))).map (fun a => put i a.1 a.2)

def InBox (L : Nat → Nat) (d : Nat) (u : Row) :=
  (∀ i < d, 0 ≤ u i ∧ u i < L i) ∧ (∀ i, d ≤ i → u i = 0)

theorem box_spec : u ∈ box L d ↔ InBox L d u := by
  induction d generalizing u with
  | zero =>
    simp only [box, List.mem_singleton, InBox, Nat.not_lt_zero, false_implies,
      implies_true, true_and, Nat.zero_le, forall_const]
    exact ⟨fun e => congrFun e, fun e => funext e⟩
  | succ d ih =>
    rw [box,List.mem_map]
    constructor
    · rintro ⟨⟨v,j⟩,h,rfl⟩
      have hv := ih.mp (member h).1
      have hj : j < L d := List.mem_range.mp (member h).2
      constructor
      · intro i hi
        by_cases e : i = d
        · subst i; simp [put,hj]
        · rw [put,ite_eq_right e]; exact hv.1 i (by omega)
      · intro i hi
        rw [put,ite_eq_right (show i ≠ d by omega)]
        exact hv.2 i (by omega)
    · intro h
      let v := put d u 0
      have hv : InBox L d v := by
        refine ⟨?_,?_⟩
        · intro i hi
          simpa [v,put,show i ≠ d by omega] using h.1 i (by omega)
        · intro i hi
          by_cases e : i = d
          · simp [v,put,e]
          · simp [v,put,e,h.2 i (by omega)]
      have hj := h.1 d (Nat.lt_succ_self _)
      exact ⟨(v,(u d).toNat),mem_pair (ih.mpr hv) (List.mem_range.mpr (by omega)),
        funext fun i => by by_cases e : i = d <;> simp [e,put,v] <;> omega⟩

theorem box_nd (L : Nat → Nat) (d : Nat) : (box L d).Nodup := by
  induction d with
  | zero => simp [box]
  | succ d ih =>
    rw [box,List.Nodup,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (PackedDigit.cross_nodup ih List.nodup_range)
    rintro ⟨u,i⟩ ⟨v,j⟩ hu hv ne e
    have a : InBox L d u := box_spec.mp (member hu).1
    have b : InBox L d v := box_spec.mp (member hv).1
    apply ne
    apply Prod.ext
    · funext k
      by_cases h : k = d
      · exact (a.2 k (by omega)).trans (b.2 k (by omega)).symm
      · simpa [put,h] using congrFun e k
    · have t := congrFun e d; simp [put] at t; exact Int.ofNat_inj.mp t

theorem box_length (L : Nat → Nat) (d : Nat) :
    (box L d).length = ((List.range d).map L).prod := by
  induction d with
  | zero => rfl
  | succ d ih => simp [box,PackedDigit.cross_length,ih,List.range_succ]

abbrev Dimensions := Fin 3 → Nat → Nat

def sizes (B : Nat) (l : List Batch) : Dimensions := fun a i => B ^ lengths B l a i

def plus (X Y : Dimensions) : Dimensions := fun a i => X a i + Y a i - 1

def asInts (L : Dimensions) : Integers := fun a i => L a i

def Wide (B : Nat) (l : List Batch) (d : Nat) := ∀ b ∈ l, width B b ≤ d

theorem no_more (h : Wide B l d) (x : History l) (a : Fin 3) (i : Nat) (hi : d ≤ i) :
    stream B x a i = [] := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have hw : ¬ i < width B b := Nat.not_lt.mpr (Nat.le_trans (h b List.mem_cons_self) hi)
    obtain ⟨r,x⟩ := x
    simp [stream,chunk,hw,ih (fun b' hb => h b' (List.mem_cons_of_mem b hb)) x]

theorem packed_in (hb : 4 ≤ B) (h : Wide B l d) (x : History l) (a : Fin 3) :
    numbers B empty x a ∈ box (sizes B l a) d := by
  rw [box_spec]
  constructor
  · intro i _
    simpa only [numbers,empty,List.nil_append,sizes,Int.natCast_pow] using stream_bounds hb x a i
  · intro i hi
    simp [numbers,empty,no_more h x a i hi,PackedDigit.value]

theorem sum_in {A : Nat → Nat} {v : Row}
    (hu : u ∈ box L d) (hv : v ∈ box A d) :
    (fun i => u i + v i) ∈ box (fun i => L i + A i - 1) d := by
  rw [box_spec] at *
  constructor
  · intro i h
    dsimp only
    have := hu.1 i h; have := hv.1 i h
    omega
  · intro i h
    dsimp only
    rw [hu.2 i h, hv.2 i h]; rfl

end ThinMatmul.PackedRestriction
