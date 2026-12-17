import PlaceWire

/-! Peel the three mixed-radix indices without materializing the
rectangular coordinate schedules. History digits are peeled from
the end. Returned dots append their last coordinate at the right,
so they use the opposite recursion order. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
namespace ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
open LiveCap.Computed.Unrank
open PackedDigit (cross cross_length)
open PackedHistory (Batch History all)
open PackedRestriction (Row box)
variable {I J : Type} {a b c d k : ℕ} {l : List Batch}

theorem split_at {x : I} {y : J} (u : List I) (v : List J) (i : ℕ)
    (e : (cross u v)[i]? = some (x,y)) :
    u[i/v.length]? = some x ∧ v[i%v.length]? = some y := by
  have pos : 0 < v.length := by
    by_contra! bad
    have : v = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [this,cross] at e
  unfold cross at e
  induction u generalizing i with
  | nil => simp at e
  | cons j u ih =>
    rw [List.flatMap_cons] at e
    by_cases lt : i < v.length
    · rw [List.getElem?_append_left (by simpa using lt),List.getElem?_map] at e
      rw [Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt]
      cases hy : v[i]? <;> simp [hy] at e
      simp [e]
    · have le : v.length ≤ i := by omega
      rw [List.getElem?_append_right (by simpa using le),List.length_map] at e
      obtain ⟨p,q⟩ := ih _ e
      rw [← Nat.sub_add_cancel le,Nat.add_div_right _ pos,Nat.add_mod_right,List.getElem?_cons_succ]
      exact ⟨p,q⟩

private theorem fin_at {x : Fin a} (e : (List.finRange a)[k]? = some x) : k = x.val := by
  have b : k < (List.finRange a).length := by
    by_contra! no
    rw [List.getElem?_eq_none no] at e
    contradiction
  rw [List.getElem?_eq_getElem b,List.getElem_finRange] at e
  exact congrArg Fin.val (Option.some.inj e)

theorem choose_at (u : List I) (t : Fin (a*u.length)) :
    t.val/u.length = (PackedBranch.choose u t).1.val ∧
    u[t.val%u.length]? = some (PackedBranch.choose u t).2 := by
  have e : (cross (List.finRange a) u)[t.val]? = some (PackedBranch.choose u t) :=
    List.getElem?_eq_getElem (by rw [cross_length,List.length_finRange];exact t.isLt)
  have h := split_at _ _ _ e
  exact ⟨fin_at h.1,h.2⟩

def divPrice (x y : ℕ) := 12*(x.log2+y.log2+8)^2

def rankDigit (b : Batch) (t : ℕ) : PackedHistory.Rank b :=
  ⟨t%(rise b.s b.k).value, by
    rw [rise_eq]
    exact Nat.mod_lt _ (PackedHistory.bin_pos b.fit)⟩

def histories : (l : List Batch) → ℕ → Invoice (ℕ × History l)
  | [], i => ⟨(i,()),i.log2+4⟩
  | b::l,i =>
    let t := histories l i
    let r := rise b.s b.k
    ⟨(t.value.1/r.value,rankDigit b t.value.1,t.value.2),
      t.bits+2*tariff r+divPrice t.value.1 r.value⟩

def boxRead (L : ℕ → ℕ) : ℕ → ℕ → Invoice (ℕ × Row)
  | 0,i => ⟨(i,fun _ => 0),i.log2+4⟩
  | d+1,i =>
    let t := boxRead L d (i/L d)
    ⟨(t.value.1,PackedRestriction.put d t.value.2 (i%L d)),t.bits+divPrice i (L d)⟩

theorem histories_at (l : List Batch) (q i : ℕ) (v : History l)
    (e : (all l)[i]? = some v) :
    (histories l (i+q*(all l).length)).value = (q,v) := by
  induction l generalizing q i with
  | nil =>
    have h : i = 0 := by cases i <;> simp_all [all]
    subst i
    simp [all,histories]
  | cons b l ih =>
    obtain ⟨x,y⟩ := v
    rw [all] at e ⊢
    obtain ⟨ht,hs⟩ := split_at _ _ _ e
    have hv := fin_at ht
    rw [cross_length,List.length_finRange]
    have cut : i + q * (b.M * (all l).length) =
        i%(all l).length + (x.val + q*b.M) * (all l).length := by
      rw [← hv,Nat.add_mul,← Nat.add_assoc,Nat.mul_comm (i/(all l).length),Nat.mod_add_div,Nat.mul_assoc]
    rw [cut,histories,ih _ _ y hs]
    have h : 0 < b.M := PackedHistory.bin_pos b.fit
    exact Prod.ext (by
      change (x.val+q*b.M)/(rise b.s b.k).value = q
      rw [show (rise b.s b.k).value = b.M from rise_eq ..,
        Nat.add_mul_div_right _ _ h,Nat.div_eq_of_lt x.isLt,Nat.zero_add])
      (Prod.ext (Fin.ext (by
        change (x.val+q*b.M)%(rise b.s b.k).value = x.val
        rw [show (rise b.s b.k).value = b.M from rise_eq ..,
          Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt x.isLt])) rfl)

theorem box_at (L : ℕ → ℕ) (d q i : ℕ) (v : Row)
    (e : (box L d)[i]? = some v) :
    (boxRead L d (i+q*(box L d).length)).value = (q,v) := by
  induction d generalizing i v with
  | zero =>
    cases i <;> simp_all [box,boxRead]
  | succ d ih =>
    rw [box,List.getElem?_map] at e
    cases s : (cross (box L d) (List.range (L d)))[i]? with
    | none => simp [s] at e
    | some t =>
      obtain ⟨x,y⟩ := t
      rw [s,Option.map_some,Option.some.injEq] at e
      subst v
      obtain ⟨first,last⟩ := split_at _ _ _ s
      rw [List.length_range] at first last
      have pos : 0 < L d := by
        by_contra! bad
        simp [show L d = 0 by omega] at last
      rw [List.getElem?_eq_getElem (by simpa using Nat.mod_lt i pos),List.getElem_range,Option.some.injEq] at last
      rw [box,List.length_map,cross_length,List.length_range,boxRead,
        ← Nat.mul_assoc,Nat.add_mul_div_right _ _ pos,ih _ _ first,Nat.add_mul_mod_self_right,last]

theorem decoded {u : List I} (q : Fin (a*u.length))
    (f : ℕ → Invoice (ℕ × I))
    (h : ∀ j i y, u[i]? = some y → (f (i+j*u.length)).value = (j,y)) :
    (f q.val).value = ((PackedBranch.choose u q).1.val,(PackedBranch.choose u q).2) := by
  obtain ⟨e,g⟩ := choose_at u q
  have t := h (q.val/u.length) _ _ g
  rw [Nat.mul_comm (q.val/u.length),Nat.mod_add_div,e] at t
  exact t

end ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
