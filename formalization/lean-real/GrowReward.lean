import GrowLaunch
import TossRoot

/-! The best compatible history at a grid point certifies at least
the continuation value averaged over the histories reaching it. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
noncomputable section
namespace ThinMatmul.Border.Grow
open Paired
universe u
open Fine (lg pow size prod pos mono)
open Real
open scoped Classical
variable {K : Type u} [Field K] {ι : Type} {F H B I t n r q d J m p k : ℕ}
    {τ ε α ρ D R : ℝ} {V W : Box}
    {L U : Gains} {a : Tail.Jobs} {g : Chunks}
variable {δ x y b E G Z ν c A : ℝ} {M P : ℕ}
variable {ℓ j s i w : ℕ} {C : ℝ}

open Tail.Toss.Root (Pass occupation)
def tapes (n : ℕ) : Finset (List Bool) :=
  Finset.univ.image (fun w : Fin n → Bool => List.ofFn w)

theorem mem_tapes {b : List Bool} : b ∈ tapes n ↔ b.length = n := by
  rw [tapes,Finset.mem_image]
  constructor
  · rintro ⟨w,_,rfl⟩;simp
  intro eq
  subst n
  exact ⟨b.get,Finset.mem_univ _,List.ofFn_get _⟩

theorem best (n : ℕ) (valid : List Bool → Prop) (f : List Bool → ℝ)
    (bounds : ∀ w, 0 ≤ f w ∧ f w ≤ 1) :
    ∃ v : ℝ, (0 ≤ v ∧ v ≤ 1) ∧
      (∀ b : List Bool, b.length = n → valid b → f b ≤ v) ∧
      (v = 0 ∨ ∃ b : List Bool, b.length = n ∧ valid b ∧ f b = v) := by
  let S := (tapes n).filter valid
  by_cases h : S.Nonempty
  · obtain ⟨w,m,top⟩ := Finset.exists_max_image S f h
    obtain ⟨len,ok⟩ := Finset.mem_filter.mp m
    exact ⟨f w,bounds w,fun b l v => top b (Finset.mem_filter.mpr ⟨mem_tapes.mpr l,v⟩),
      .inr ⟨w,mem_tapes.mp len,ok,rfl⟩⟩
  exact ⟨0,⟨le_rfl,zero_le_one⟩,fun b l v =>
    False.elim (h ⟨b,Finset.mem_filter.mpr ⟨mem_tapes.mpr l,v⟩⟩),.inl rfl⟩

abbrev scores (a : Tail.Jobs) (b : List Bool) := fun i => bits i none (Tail.moves a) b

theorem reward {Y : Law ι} {y : ι → Fin 3} {u : ℝ → ℝ} {σ l : ℝ}
    (ok : ∀ d ∈ a, 0<d.1 ∧ 2*d.1≤1) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ 1)
    (prior : (evolve (Model.begin 0) (Tail.moves a)).Follows F t ε V Y y)
    (likely : α ≤ Tail.run (1/2) (Tail.moves a) (fun b =>
       u (occupation a b)*Tail.hit (Pass n σ c C l a) b)) :
    ∃ r : ι → ℝ, α ≤ Y.test r + t*ε ∧ (∀ i, 0 ≤ r i ∧ r i ≤ 1) ∧
      ∀ i, r i = 0 ∨ ∃ b, b.length = (Tail.moves a).length ∧ Pass n σ c C l a b ∧
          Close F t V (Y.U.dots i) (scores a b) ∧ u (occupation a b) = r i := by
  let win := Pass n σ c C l a
  let price := fun b => u (occupation a b)
  let best' := fun valid => best (Tail.moves a).length valid price (fun _ => hu _)
  choose f hf over seen using fun v : Gains =>
    best' (fun b => win b ∧ scores a b = v)
  choose r hr top done using fun i : ι =>
    best' (fun b => win b ∧ Close F t V (Y.U.dots i) (scores a b))
  refine ⟨r,?_,hr,?_⟩
  · refine le_trans ?_ (prior (fun _ v => f v) (fun _ v => (hf v).2) r
      (fun i => (hr i).2) ?_)
    · refine likely.trans (run_le (probabilities ok) ?_)
      intro b len
      change u (occupation a b) * (if win b then 1 else 0) ≤ f (0 + scores a b)
      rw [zero_add]
      split
      · next yes => rw [mul_one]; exact over _ b len ⟨yes,rfl⟩
      rw [mul_zero]; exact (hf _).1
    intro i hi v close
    rcases seen v with z | ⟨b,len,⟨pass,eq⟩,val⟩
    · rw [z];exact (hr i).1
    rw [←val]
    exact top i b len ⟨pass,eq.symm ▸ close⟩
  intro i
  rcases done i with z | ⟨b,len,⟨pass,close⟩,val⟩
  · exact .inl z
  exact .inr ⟨b,len,pass,close,val⟩

end ThinMatmul.Border.Grow
