import RefreshRow
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5600
namespace ThinMatmul.Border.Refresh
open Real
noncomputable section
variable {m n k a b c i j : ℕ} {p q x y z : ℝ}
variable {s t w : List (Fin 3)} {l r : List ℕ}

def field (j : Fin 3) : List (Fin 3) → List ℕ → ℕ
  | i::u, b::v => (if i=j then b else 0)+field j u v
  | _,_ => 0

structure Shuffle (s t : List (Fin 3)) (f : List ℕ → List ℕ) : Prop where
  inj : Function.Injective f
  perm : ∀ x, (f x).Perm x
  keep : ∀ x, x.length = s.length → ∀ i, field i t (f x) = field i s x

def tailMap (f : List ℕ → List ℕ) : List ℕ → List ℕ
  | [] => []
  | j::l => j::f l

def toggle : List ℕ → List ℕ
  | x::y::l => y::x::l
  | x => x

theorem rearrange (e : s.Perm t) : ∃ f, Shuffle s t f := by
  induction e with
  | nil => exact ⟨id,Function.injective_id,fun _ => .refl _,fun _ _ _ => rfl⟩
  | cons j h ih =>
    obtain ⟨f,u⟩ := ih
    refine ⟨tailMap f,?_,?_,?_⟩
    · intro x y
      cases x <;> cases y <;> simp [tailMap,u.inj.eq_iff]
    · rintro (_|⟨j,l⟩)
      · exact .nil
      · exact .cons _ (u.perm l)
    · rintro (_|⟨j,l⟩) e i
      · rfl
      · simp only [field,tailMap,List.length_cons] at e ⊢
        rw [u.keep l (Nat.succ.inj e)]
  | swap i j l =>
    refine ⟨toggle,?_,?_,?_⟩
    · have a : Function.LeftInverse toggle toggle := by
        rintro (_|⟨x,_|⟨y,l⟩⟩) <;> rfl
      exact a.injective
    · rintro (_|⟨x,_|⟨y,l⟩⟩)
      · exact .nil
      · exact .refl _
      · exact .swap _ _ _
    · rintro (_|⟨x,_|⟨y,w⟩⟩) e k
      · rfl
      · simp at e
      · simp only [toggle,field]
        omega
  | trans h q ih ij =>
    obtain ⟨f,a⟩ := ih
    obtain ⟨g,b⟩ := ij
    exact ⟨g ∘ f,b.inj.comp a.inj,fun x => (b.perm _).trans (a.perm _),
      fun x e i => (b.keep _ ((a.perm x).length_eq.trans (e.trans h.length_eq)) _).trans (a.keep _ e _)⟩

end
end ThinMatmul.Border.Refresh
