import StraightTrialBudget
import ThinMatmul.RecursivePacketScans

/-! The erasure mask alone generates the decoder. Inspect checks in
their listed order, repairing the first live one with one missing entry. -/
namespace ThinMatmul.Sampler.Greedy
open PacketPeeling
variable {I C : Type} [DecidableEq I]
variable (G : C → List I) (checks : List C) (lost : C → Bool)

def usableAt (s : List I) (c : C) := !lost c && singleton G s c

theorem first_check {s : List I}
    (more : checks.countP lost < checks.countP (singleton G s)) :
    ∃ c ∈ checks, checks.find? (usableAt G lost s) = some c ∧
      lost c = false ∧ ∃ i, missing s (G c) = [i] := by
  cases h : checks.find? (usableAt G lost s) with
  | none =>
    obtain ⟨c,hc,a,i,b⟩ := usable G checks lost more
    exact False.elim (List.find?_eq_none.mp h c hc (by simp [usableAt,PacketPeeling.singleton,a,b]))
  | some c =>
    have ok := List.find?_some h
    simp [usableAt,PacketPeeling.singleton] at ok
    exact ⟨c,List.mem_of_find?_eq_some h,rfl,ok.1,List.length_eq_one_iff.mp ok.2⟩

def solve (k : Nat) : Nat → List I → List I × List (Repair I C)
  | 0,s => (s,[])
  | n+1,s =>
    if s.length < k then (s,[]) else
    match checks.find? (usableAt G lost s) with
    | none => (s,[])
    | some c =>
      match missing s (G c) with
      | [i] =>
        let next := solve k n (remove s i)
        (next.1,⟨i,c,known s (G c)⟩::next.2)
      | _ => (s,[])

def repair (k : Nat) (s : List I) := solve G checks lost k s.length s

theorem repair_ok {s : List I} {k : Nat} (hk : 0 < k)
    (few : checks.countP lost ≤ 4*k)
    (expansion : ∀ u : List I, u.Sublist s → 0 < u.length →
      4*u.length < checks.countP (singleton G u)) :
    let v := repair G checks lost k s
    v.1.Sublist s ∧ v.1.length < k ∧ Peels G checks lost s v.2 v.1 ∧ v.2.length ≤ s.length := by
  suffices h : ∀ n : Nat, ∀ u : List I, u.Sublist s → u.length ≤ n →
      let v := solve G checks lost k n u
      v.1.Sublist u ∧ v.1.length < k ∧ Peels G checks lost u v.2 v.1 ∧ v.2.length ≤ u.length from
    h s.length s (.refl _) (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro u _ len
    exact ⟨.refl _,by simpa [solve] using (show u.length < k by omega),.stop _,Nat.zero_le _⟩
  | succ n ih =>
    intro u sub fuel
    rw [solve]
    split
    · rename_i small
      exact ⟨.refl _,small,.stop _,Nat.zero_le _⟩
    have big := expansion u sub (by omega)
    obtain ⟨c,hc,atC,alive,i,e⟩ := first_check G checks lost (s:=u) (by omega)
    have lt := remove_lt (mem_missing e)
    have su : (remove u i).Sublist u := List.filter_sublist
    obtain ⟨v,b,h,sz⟩ := ih (remove u i) (su.trans sub) (by omega)
    simp only [atC,e,List.length_cons]
    exact ⟨v.trans su,b,.repair hc alive e h,by omega⟩

theorem repair_y {w : Nat} (layer : Layer G checks (2*w))
    {s : List I} (hn : s.Nodup) (small : 384*(s.length + checks.countP lost) < w) :
    let r := repair G checks lost ((w+767)/768) s
    r.1.Sublist s ∧ 768*r.1.length < w ∧ work r.2 ≤ 32*w ∧
      Peels G checks lost s r.2 r.1 := by
  have exp : ∀ u : List I, u.Sublist s → 0 < u.length →
      4*u.length < checks.countP (singleton G u) := fun u sub pos =>
    layer.expansion u (sub.nodup hn) pos (by have := sub.length_le; omega)
  obtain ⟨sub,small,ok,_⟩ :=
    repair_ok G checks lost (k:=(w+767)/768) (by omega) (by omega) exp
  have bound := Nat.le_trans (work_le G checks lost ok)
    (Nat.le_trans (potential_le G checks s) layer.edges)
  exact ⟨sub,by omega,by omega,ok⟩

theorem repair_x {w : Nat} (layer : Layer G checks w)
    {s : List I} (hn : s.Nodup) (small : 384*s.length < w) :
    let r := repair G checks (fun _ => false) 1 s
    work r.2 ≤ 16*w ∧ Peels G checks (fun _ => false) s r.2 [] := by
  have exp : ∀ u : List I, u.Sublist s → 0 < u.length →
      4*u.length < checks.countP (singleton G u) := fun u sub pos =>
    layer.expansion u (sub.nodup hn) pos (by have := sub.length_le; omega)
  obtain ⟨_,len,ok,_⟩ := repair_ok G checks (fun _ => false) (k:=1) (by decide) (by simp) exp
  have bound := Nat.le_trans (work_le G checks _ ok)
    (Nat.le_trans (potential_le G checks s) layer.edges)
  rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ len))] at ok
  exact ⟨bound,ok⟩

end ThinMatmul.Sampler.Greedy
