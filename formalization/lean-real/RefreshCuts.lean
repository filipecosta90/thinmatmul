import TiltBinomial

/-! Discrete spacings for the refresh argument. There are m
possible cuts between m+1 slots. Begin with a single slot and
extend the first run or insert a new unit run. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5600
namespace ThinMatmul.Border.Refresh
open Real
noncomputable section
variable {m n k a b c i j : ℕ} {p q x y z : ℝ}

def bump : List ℕ → List ℕ
  | [] => []
  | j::l => (j+1)::l

theorem injective : Function.Injective bump := by
  intro x y
  cases x <;> cases y <;> simp [bump]

def parts : ℕ → ℕ → Finset (List ℕ)
  | 0, 0 => {[1]}
  | 0, _+1 => ∅
  | m+1, 0 => (parts m 0).image bump
  | m+1, a+1 => (parts m (a+1)).image bump ∪
      (parts m a).image (1 :: ·)

theorem members {l : List ℕ} (e : l ∈ parts m a) :
    l.length = a+1 ∧ l.sum = m+1 ∧ ∀ v ∈ l, 0 < v := by
  induction m generalizing a l with
  | zero =>
    cases a with
    | zero => simp [parts] at e;subst l;simp
    | succ a => simp [parts] at e
  | succ m ih =>
    have f {a} (h : l ∈ (parts m a).image bump) :
        l.length = a+1 ∧ l.sum = m+2 ∧ ∀ v ∈ l, 0 < v := by
      obtain ⟨w,p,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨u,v,g⟩ := ih p
      cases w with
      | nil => simp at u
      | cons j r =>
        simp [bump] at u v g ⊢
        exact ⟨u,by omega,g.2⟩
    cases a with
    | zero => exact f e
    | succ a =>
      rw [parts,Finset.mem_union] at e
      rcases e with h|h
      · exact f h
      obtain ⟨w,p,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨u,v,g⟩ := ih p
      simp [u,v,Nat.add_comm]
      exact g

theorem count (m a : ℕ) : (parts m a).card = m.choose a := by
  induction m generalizing a with
  | zero => cases a <;> simp [parts]
  | succ m ih =>
    cases a with
    | zero => rw [parts,Finset.card_image_of_injective _ injective,ih];simp
    | succ a =>
      have sep : Disjoint ((parts m (a+1)).image bump) ((parts m a).image (1 :: ·)) := by
        rw [Finset.disjoint_left]
        intro l h g
        obtain ⟨u,q,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨v,_,e⟩ := Finset.mem_image.mp g
        cases u with
        | nil => simp [bump] at e
        | cons j w =>
          have t := (members q).2.2 j (by simp)
          simp [bump] at e
          omega
      rw [parts,Finset.card_union_of_disjoint sep,Finset.card_image_of_injective _ injective,
        Finset.card_image_of_injective _ (show Function.Injective (1 :: · : List ℕ → List ℕ)
          by intro x y; simp),ih,ih,Nat.choose_succ_succ,add_comm]

end
end ThinMatmul.Border.Refresh
